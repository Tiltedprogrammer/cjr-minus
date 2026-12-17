#!/usr/bin/env python3
"""Probe the stage-1 concurrency/exception contract against native Cangjie 1.0.5.

These fixtures are native evidence, not tests of implemented CJR concurrency.
Uses the existing native harness's compiler and temporary macOS SDK setup.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

# Import the shared harness without leaving bytecode in the source tree.
sys.dont_write_bytecode = True
from native_printer import CJC_VERSION, toolchain

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/conformance/cangjie-1.0.5"
CASES = {
    "catch_matching": {"stdout": "111\n"},
    "catch_rethrow": {"stdout": "111\n"},
    "finally_completion": {"stdout": "true\n"},
    "future_success": {"stdout": "true\n"},
    "future_failure": {"stdout": "2\n", "stderr_contains": "An exception has occurred:", "stderr_count": 1},
    "mutex_unwind": {"stdout": "true\n", "stderr_contains": "An exception has occurred:", "stderr_count": 1},
    "main_exit": {"stdout": "main-exit\n"},
    "uncaught_main": {"stdout": "main-cleanup\n", "stderr_contains": "probe-main-failure",
                      "run_exit": 1},
    "reject_mutable_capture": {"reject": "lambda capturing mutable variables needs to be called directly"},
    "reject_transitive_capture": {"reject": "lambda captured a mutable variable transitively"},
    # This acceptance contradicts the 1.0.5 user guide. Do not silently treat
    # compiler behavior as the normative contract or include Error in CJR.
    "throw_error_acceptance": {"compile_only": True},
}


def probe(compiler, env, work, name, expected):
    source = FIXTURES / f"{name}.cj"
    binary = work / name
    compiled = subprocess.run([str(compiler), str(source), "-o", str(binary)],
                              cwd=work, env=env, capture_output=True, text=True, timeout=60)
    result = {"name": name, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "compile_exit": compiled.returncode}
    if "reject" in expected:
        diagnostic = compiled.stdout + compiled.stderr
        if compiled.returncode == 0 or expected["reject"].lower() not in diagnostic.lower():
            raise RuntimeError(f"{name}: expected rejection containing {expected['reject']!r}\n{diagnostic}")
        result["diagnostic"] = re.sub(r"\x1b\[[0-9;]*m", "", diagnostic).replace(str(ROOT), "<repo>")
        return result
    if compiled.returncode != 0:
        raise RuntimeError(f"{name}: compilation failed\n{compiled.stdout}{compiled.stderr}")
    if expected.get("compile_only"):
        result["observation"] = "Compiler accepts throwing an existing Error; contradicts the 1.0.5 guide"
        return result
    executed = subprocess.run([str(binary)], cwd=work, env=env, capture_output=True,
                              text=True, timeout=10)
    if executed.stdout != expected["stdout"]:
        raise RuntimeError(f"{name}: unexpected output\n{executed.stdout!r}\n{executed.stderr}")
    if "stderr_contains" in expected:
        if expected["stderr_contains"] not in executed.stderr:
            raise RuntimeError(f"{name}: missing diagnostic\n{executed.stderr}")
        if "stderr_count" in expected and executed.stderr.count(expected["stderr_contains"]) != expected["stderr_count"]:
            raise RuntimeError(f"{name}: unexpected diagnostic count\n{executed.stderr}")
    elif executed.stderr:
        raise RuntimeError(f"{name}: unexpected stderr\n{executed.stderr}")
    if executed.returncode != expected.get("run_exit", 0):
        raise RuntimeError(f"{name}: unexpected exit {executed.returncode}\n{executed.stderr}")
    result.update(run_exit=executed.returncode, stdout=executed.stdout,
                  stderr_contains=expected.get("stderr_contains"), stderr_count=expected.get("stderr_count"))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=CASES)
    parser.add_argument("--report", type=Path, help="Save successful observations as JSON")
    args = parser.parse_args()
    selected = CASES if args.only is None else {args.only: CASES[args.only]}
    with tempfile.TemporaryDirectory(prefix="cjr-conformance-") as temporary:
        work = Path(temporary)
        compiler, env = toolchain(work)
        version = subprocess.check_output([str(compiler), "--version"], env=env, text=True).strip()
        results = []
        for name, expected in selected.items():
            results.append(probe(compiler, env, work, name, expected))
            print(f"PASS {name}", flush=True)
        if args.report:
            args.report.write_text(json.dumps({"compiler": version, "platform": platform.platform(),
                "evidence": "Native observations, not normative language guarantees or CJR execution",
                "cases": results}, indent=2) + "\n")
    print(f"All {len(results)} conformance probes passed with Cangjie {CJC_VERSION}.")


if __name__ == "__main__":
    main()
