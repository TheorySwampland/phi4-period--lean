"""Check archived types, public theorem coverage and axiom lists. No Lean builds."""
from collections import Counter
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import tomllib

import prepare

ROOT, OUT, HERE = prepare.ROOT, prepare.OUT, prepare.HERE
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SELECT = {
    "常数项分组": [
        "constant_term_grouping", "grouping_from", "constant_term_grouping_ratFunc",
        "constant_term_grouping_field", "mixed_lucas", "shifted_lucas",
    ],
    "原始计数": [
        "martin_count", "martin_moments_deletion", "martin_coefficient_deletion",
        "martin_chart_deletion", "torusEval_phiChart", "tree_partition_deletion_eq",
        "martin_deletion_eq", "chart_deletion_eq", "tupleCount_digits",
    ],
    "正性与增长": [
        "complementary_trees_deletion", "choose_le_tupleCount_deletion", "tupleCount_le",
        "martinTerm_pos_deletion", "martin_log_growth", "vertex_eq_of_infinite_martinTerm_eq",
    ],
    "恢复与识别": [
        "martin_tail", "martin_tail_deletion", "martin_progression",
        "chart_scale", "dimension_minimum", "martin_iff_moments",
        "martin_iff_chart", "martin_iff_chart_progression",
    ],
    "关系与系数": [
        "martin_chart_grouping", "martin_chart_grouping_ratFunc", "factorial_moment_independence",
        "martin_rational_relation", "martin_independence", "martin_rational_relation_field",
    ],
}


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def records():
    raw = (HERE / "Audit.log").read_text()
    assert not re.search(r"(error\b|warning\b|sorryAx|Lean\.ofReduceBool)", raw)
    version, revision, rest = raw.split("\n", 2)
    assert (OUT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + json.loads(version)
    pos, decls, counts = 0, {}, Counter()
    for name, kind, file, line in prepare.declarations():
        start = pos
        m = re.compile(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|"
                       r"does not depend on any axioms)\n", re.M).search(rest, pos)
        assert m, f"Missing axiom result for {name}"
        typ = rest[pos:m.start()].strip()
        assert typ.removeprefix("@").startswith(name + " :"), (name, typ[:170])
        assert "⋯" not in typ and "sorry" not in typ, name
        axs = tuple(a.strip() for a in m[1].split(",")) if m[1] else ()
        assert set(axs) <= ALLOWED, (name, axs)
        counts[axs] += 1
        pos = m.end()
        decls[name] = (file, line, typ, m[0].strip(), rest.count("\n", 0, start)+3, axs, kind)
    assert len(decls) == len(re.findall(r"^'[^\n]+' (?:depends on|does not depend)", raw, re.M))
    return json.loads(version), json.loads(revision), decls, counts


def selected_types(decls):
    text = ["# 最终类型", "",
            "下列逐字摘自 [Lean 输出](verification/Audit.log)，保留隐式参数、类型类和传递公理。"
            "完整清单见[源码索引](verification/source.tsv)。符号与范围见[结果说明](RESULT.md)。", ""]
    for section, names in SELECT.items():
        text.extend(["## " + section, ""])
        for short in names:
            f, line, typ, ax, begin, _, _ = decls["Martin." + short]
            text.extend(["### `" + short + "`", "",
                         f"[源码](../{f}#L{line}) · [输出](verification/Audit.log#L{begin})", "",
                         "```text", typ, ax, "```", ""])
    return "\n".join(text)


def verify_inputs():
    for entry in (ROOT / "input/SHA256").read_text().splitlines():
        expected, path = entry.split("  ", 1)
        assert digest(ROOT / path) == expected, path
    cfg = tomllib.loads((OUT / "lakefile.toml").read_text())
    lock = json.loads((OUT / "lake-manifest.json").read_text())
    assert cfg["name"] == lock["name"]
    assert {x["name"] for x in cfg["require"]} == {"mathlib"}
    dep = next(d for d in lock["packages"] if d["name"] == "mathlib")
    assert cfg["require"][0]["rev"] == dep["rev"]
    return dep["rev"]


def verify_cache():
    build = OUT / ".lake/build/lib/lean"
    overrides = json.loads((OUT / ".lake/package-overrides.json").read_text())
    mathlib = Path(next(d["dir"] for d in overrides["packages"] if d["name"] == "mathlib"))
    for mod in prepare.ordered_modules():
        src = prepare.MODULES[mod]
        obj = (build / src.relative_to(OUT)).with_suffix(".olean")
        assert obj.stat().st_mtime_ns >= src.stat().st_mtime_ns, mod
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", prepare.code(src), re.M):
            base = mathlib / ".lake/build/lib/lean" if dep.startswith("Mathlib.") else build
            upstream = base / (dep.replace(".", "/") + ".olean")
            assert obj.stat().st_mtime_ns >= upstream.stat().st_mtime_ns, (mod, dep)
    print(f"{len(prepare.MODULES)} current module objects and their direct imports checked")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true", help="refresh the report and hash list")
    parser.add_argument("--cache", action="store_true", help="also check local object timestamps")
    args = parser.parse_args()
    os.chdir(ROOT)
    assert (HERE / "Audit.lean").read_text() == prepare.audit_source(list(prepare.declarations()))
    version, revision, decls, counts = records()
    primary = [v for k,v in prepare.MODULES.items() if k != prepare.DEFINITION]
    result = {
        "lean": version, "lean_commit": revision, "mathlib": verify_inputs(),
        "evidence": "Incremental Lean elaboration and independent import. No Comparator verdict.",
        "module_count": len(prepare.MODULES),
        "local_source_lines_including_comments_and_imports": sum(len(f.read_text().splitlines()) for f in primary),
        "original_atlas_definition_lines": len(prepare.MODULES[prepare.DEFINITION].read_text().splitlines()),
        "checked_declarations": len(decls),
        "local_public_theorems": sum(d[-1] == "theorem" for d in decls.values()),
        "selected_types": sum(map(len, SELECT.values())),
        "axiom_counts": {", ".join(ax) or "none": n for ax,n in sorted(counts.items())},
        "public_theorem_axioms": sorted({x for d in decls.values() if d[-1] == "theorem" for x in d[-2]}),
    }
    if args.cache:
        verify_cache()
    content = {ROOT / "work/TYPE.md": selected_types(decls),
               HERE / "summary.json": json.dumps(result, indent=2, ensure_ascii=False) + "\n"}
    for file, value in content.items():
        if args.record:
            file.write_text(value)
        else:
            assert file.read_text() == value, file
    files = [*prepare.MODULES.values(), OUT / "lean-toolchain", OUT / "lakefile.toml",
             OUT / "lake-manifest.json", OUT / "license/Apache-2.0.txt",
             ROOT / "input/SHA256", ROOT / "work/check", ROOT / "work/override",
             *[HERE / x for x in ("prepare.py", "report.py", "Audit.lean", "Audit.log",
                                   "source.tsv", "order.txt")], *content]
    manifest = "".join(f"{digest(f)}  {f.relative_to(ROOT)}\n" for f in sorted(files))
    if args.record:
        (HERE / "SHA256").write_text(manifest)
    else:
        assert (HERE / "SHA256").read_text() == manifest
    print(content[HERE / "summary.json"], end="")


if __name__ == "__main__":
    main()
