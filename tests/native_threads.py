#!/usr/bin/env python3
"""Check Lean-emitted threads/futures against native Cangjie 1.0.5.

Run `lake exe test-threads` first. No racing native programs or timing-based
visibility experiments are used to infer memory-model guarantees.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from native_printer import CJC_VERSION, compile_and_run, toolchain

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, default=ROOT / ".lake/thread-output")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    cases = json.loads((args.source_dir / "manifest.json").read_text())
    if not cases:
        raise RuntimeError("No thread programs were emitted")
    with tempfile.TemporaryDirectory(prefix="cjr-native-threads-") as temporary:
        work = Path(temporary)
        compiler, env = toolchain(work)
        observations = []
        for case in cases:
            name = case["name"]
            if not name.replace("_", "").isalnum() or case["outcome"] not in ("done", "raised"):
                raise RuntimeError(f"Invalid manifest entry: {case!r}")
            emitted = (args.source_dir / f"{name}.cj").read_text()
            expected_exit = 1 if case["outcome"] == "raised" else 0
            if compile_and_run(compiler, env, work, name, emitted, expected_exit, case["failures"]):
                raise RuntimeError(f"{name}: unexpected output from emitted main")
            observation = {"name": name, "outcome": case["outcome"], "run_exit": expected_exit,
                "diagnostics": case["failures"],
                "emitted_source_sha256": hashlib.sha256(emitted.encode()).hexdigest()}
            if case["outcome"] == "done":
                permitted = case.get("permitted", [case.get("expected")])
                if not isinstance(permitted, list) or not permitted or any(type(n) is not int for n in permitted):
                    raise RuntimeError(f"Invalid permitted outcomes: {case!r}")
                prefix, marker, _ = emitted.rpartition("\nmain(): Unit {")
                if not marker:
                    raise RuntimeError(f"No emitted main: {name}")
                observed_source = prefix + "\nmain(): Unit { println(runCase()) }\n"
                output = compile_and_run(compiler, env, work, name + "_result", observed_source, 0, case["failures"])
                if output not in [f"{n}\n" for n in permitted]:
                    raise RuntimeError(f"{name}: got {output!r}, permitted {permitted}")
                observation.update(permitted=permitted, observed=int(output))
            observations.append(observation)
            print(f"PASS {name}: native outcome agrees with Lean", flush=True)
        for name in ("reject_capture", "reject_transitive", "reject_nested"):
            source = (args.source_dir / f"{name}.cj").read_text()
            path = work / f"{name}.cj"
            path.write_text(source)
            compiled = subprocess.run([str(compiler), str(path), "-o", str(work / name)],
                cwd=work, env=env, capture_output=True, text=True, timeout=60)
            if not compiled.returncode or "mutable" not in (compiled.stdout + compiled.stderr).lower():
                raise RuntimeError(f"{name}: expected mutable-capture rejection\n{compiled.stdout}{compiled.stderr}")
            observations.append({"name": name, "outcome": "capture_rejected",
                "compile_exit": compiled.returncode, "source_sha256": hashlib.sha256(source.encode()).hexdigest()})
            print(f"PASS {name}: native compiler also rejects capture", flush=True)
        if args.report:
            version = subprocess.check_output([str(compiler), "--version"], env=env, text=True).strip()
            args.report.write_text(json.dumps({"compiler": version,
                "evidence": "Native outcomes and capture diagnostics; not exhaustive schedules or a normative memory-model proof",
                "cases": observations}, indent=2) + "\n")
    print(f"All {len(cases)} thread programs and three capture rejections agree with Cangjie {CJC_VERSION}.")


if __name__ == "__main__":
    main()
