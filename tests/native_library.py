#!/usr/bin/env python3
"""Compile emitted libraries with hand-written Cangjie and call them from another package.
Run `lake exe test-library` first. Uses the compiler discovery of native_printer.py;
set CJC and CJC_VERSION to test a version other than 1.0.5.
"""
from pathlib import Path
import subprocess
import tempfile

from native_printer import ROOT, toolchain

OUTPUT = ROOT / ".lake/library-output"

# Application code in the same package as two generated files: it owns Report and
# implements the one host function which the generated code may call.
HOST = """package demo.reports

import std.collection.ArrayList

public class Report {
    public let title: String
    public init(title: String) { this.title = title }
}

public var shown = ""

func hostShow(list: ArrayList<Report>, count: Int64): Unit {
    shown = "${list[0].title}/${count}"
}
"""

MAIN = r"""package demo

import demo.reports.*
import demo.cells.*
import demo.labels.*
import std.collection.ArrayList

func title(r: Option<Report>): String {
    match (r) {
        case Some(report) => report.title
        case None => "none"
    }
}

main(): Int64 {
    let held = Some(Report("held"))
    let fresh = Some(Report("fresh"))
    let list = ArrayList<Report>()
    list.add(Report("first"))
    let abc = cons(1, cons(2, cons(3, empty())))
    let ok = title(latestReport(4, 4, held, fresh)) == "fresh" &&
        title(latestReport(5, 4, held, fresh)) == "held" &&
        title(latestReport(5, 4, None, fresh)) == "none" &&
        announce(list, 7) == 8 && shown == "first/7" &&
        head(reverse(abc)) == 3 && length(append(abc, abc)) == 6 &&
        roundTrip(-42) == -42 &&
        label(0) == Some("calm") && label(1) == Some(#"a "quoted" \ ${price}"#) && label(2).isNone()
    if (ok) { 0 } else { 1 }
}
"""


def main():
    with tempfile.TemporaryDirectory(prefix="cjr-library-") as temporary:
        work = Path(temporary)
        compiler, env = toolchain(work)
        packages = {"reports": ["reports", "lists"], "cells": ["cells"], "labels": ["labels"]}

        def compile(*args):
            result = subprocess.run([str(compiler), *map(str, args)], cwd=work, env=env,
                                    capture_output=True, text=True, timeout=120)
            if result.returncode:
                raise RuntimeError(f"compile failed: {args}\n{result.stdout}{result.stderr}")

        modules = work / "demo"
        modules.mkdir()
        for package, files in packages.items():
            source = work / "src" / package
            source.mkdir(parents=True)
            for name in files:
                (source / f"{name}.cj").write_text((OUTPUT / f"{name}.cj").read_text())
            if package == "reports":
                (source / "host.cj").write_text(HOST)
            compile("-p", source, "--output-type=staticlib", "--output-dir", modules, "-o", f"lib{package}.a")
        (work / "main.cj").write_text(MAIN)
        compile("main.cj", "--import-path", work, "-L", modules, "-lreports", "-lcells", "-llabels", "-o", work / "main")
        run = subprocess.run([str(work / "main")], cwd=work, env=env, capture_output=True, text=True, timeout=10)
        if run.returncode or run.stdout or run.stderr:
            raise RuntimeError(f"unexpected outcome {run.returncode}\n{run.stdout}{run.stderr}")
    print("Emitted libraries compile with application code and behave as expected.")


if __name__ == "__main__":
    main()
