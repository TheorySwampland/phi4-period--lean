"""Generate the ordered import list and Lean audit for this source tree.

This reader handles the declarations and named namespaces used here. It is not
a general Lean parser. Authoritative types and axiom reports come from Lean.
Run from anywhere via uv run --no-project python work/verification/prepare.py.
"""
import argparse
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "output"
ATLAS = "ResearchAtlas.Atlas0025MartinSequenceCompleteness"
DEFINITION = ATLAS + ".Definition"
MODULES = {
    ".".join(f.relative_to(OUT).with_suffix("").parts): f
    for f in [OUT / "Martin.lean", *sorted((OUT / "Martin").rglob("*.lean")),
              *sorted((OUT / "ResearchAtlas").rglob("*.lean"))]
}
DECL = re.compile(r"^(?:@\[[^\]]+\] )?(?:noncomputable |scoped )?"
                  r"(theorem|lemma|def|abbrev|structure|instance) ([\w'.₀₁₂₃₄₅₆₇₈₉]+)")
EXPLAIN = {
    "Laurent", "ct", "moments", "term", "SplitsFrom", "regularAt", "Agree",
    "Tree", "TreePartition", "Occ", "Balanced", "Ordered", "tupleCount", "orderedCount",
    "edgeVector", "treeVector", "psi", "phi", "tupleExponent", "FreeEdge",
    "phiChart", "chartParameter", "positiveValues", "Saddle.value", "Saddle.Scale",
    "Saddle.steps", "Saddle.Small", "Saddle.Rich", "Saddle.Centered",
    "Deletion.Slots", "Deletion.Acyclic", "Deletion.EqualEnds",
}


def code(f):
    raw = f.read_text()
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), raw, flags=re.S)
    return re.sub(r"--.*", "", text)


def ordered_modules():
    order = []
    def visit(name):
        if name in order:
            return
        text = code(MODULES[name])
        for dependency in re.findall(r"^(?:public )?import ([\w.]+)", text, re.M):
            if not dependency.startswith("Mathlib."):
                visit(dependency)
        order.append(name)
    visit("Martin")
    assert set(order) == set(MODULES), set(MODULES).difference(order)
    return order


def declarations():
    seen = set()
    for mod in ordered_modules():
        f = MODULES[mod]
        text = code(f)
        assert not re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|extern|Challenge)\b", text), f
        ns = []
        for line, source in enumerate(text.splitlines(), 1):
            if m := re.fullmatch(r"namespace ([\w.]+)", source):
                ns.append(m[1])
            elif ns and source == "end " + ns[-1]:
                ns.pop()
            elif m := DECL.match(source):
                name = ".".join([*ns, m[2]])
                assert name not in seen, name
                seen.add(name)
                yield name, m[1], f.relative_to(ROOT), line
        assert not ns, (mod, ns)


def audit_source(decls):
    lines = ["import Martin", "", "-- Independent import. No challenge or extra hypotheses.",
             "#eval Lean.versionString", "#eval Lean.githash", "",
             "set_option format.width 130", "set_option pp.maxSteps 50000", "set_option pp.proofs true"]
    prev = None
    for name, _, f, _ in decls:
        if f != prev:
            lines.extend(["", "-- " + str(f)])
            prev = f
        lines.extend([f"#check @{name}", f"#print axioms {name}"])
    lines.extend(["", "set_option pp.proofs false", "-- Definitions used in the reported types"])
    for name, _, _, _ in decls:
        if name.startswith(ATLAS + ".") or name.removeprefix("Martin.") in EXPLAIN:
            lines.append(f"#print {name}")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="check the stored files without writing")
    args = parser.parse_args()
    ds = list(declarations())
    data = {
        "Audit.lean": audit_source(ds),
        "order.txt": "".join(f"{MODULES[m].relative_to(OUT)}\n" for m in ordered_modules()),
        "source.tsv": "declaration\tkind\tfile\tline\n" + "".join(
            f"{name}\t{kind}\t{f}\t{line}\n" for name, kind, f, line in ds),
    }
    for filename, value in data.items():
        target = HERE / filename
        if args.verify:
            assert target.read_text() == value, filename
        else:
            target.write_text(value)
    print(f"{len(MODULES)} modules, {len(ds)} public declarations, "
          f"{sum(kind in ['theorem', 'lemma'] for _,kind,_,_ in ds)} public theorems")


if __name__ == "__main__":
    main()
