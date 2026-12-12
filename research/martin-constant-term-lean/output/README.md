# Martin constant terms

[Martin.lean](Martin.lean) is the single import root. It covers all local proof modules and the unchanged [Atlas #25 definition](ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean). For the statement boundary see [the result](../work/RESULT.md), [actual Lean types](../work/TYPE.md) and [the proof map](../work/MAP.md). These are discrete and asymptotic results on sequences. No period comparison or coaction theorem is claimed.

## Module

| Import | Main use |
| --- | --- |
| `Martin.Grouping`, `Martin.Rational` | Rational Laurent moments with varying coordinate types, arbitrary numerators, shifts, and polynomial or rational-function weights |
| `Martin.Count`, `Martin.Coefficient`, `Martin.Digit` | Label and ordering factorials, diagonal coefficients, chart specialization and Lucas digits of the balanced tuple count |
| `Martin.Packing`, `Martin.Bound`, `Martin.LogGrowth` | Complementary trees, positivity, graph size and the logarithmic limit |
| `Martin.Deletion` | Independence of the deletion vertex for unordered tree partitions |
| `Martin.Tail`, `Martin.Arithmetic`, `Martin.Signature` | Recovery of every raw term and comparison of discrete signatures |
| `Martin.Dimension` | Positive minimum and dimension from finite Fourier bounds on square indices |
| `Martin.Relation`, `Martin.Scalar` | Classification of raw Martin relations with coefficients in rational function fields of characteristic zero |
| `Martin.Bridge` | Weighted chart grouping by the full raw Martin sequence |

## Environment

The [toolchain](lean-toolchain) is Lean 4.37.0-rc1. [Lake](lakefile.toml) has one direct dependency, Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All nine package revisions are pinned in [lake-manifest.json](lake-manifest.json). The Lean sources, including the Atlas input, are inside this directory. See [NOTICE](NOTICE.md) for provenance and rights.

On the shared research machine, start at the unit root, one directory above this file. [work/override](../work/override) recreates the ignored Lake path overrides from the pinned manifest and the installed Mathlib checkout. [work/check](../work/check) reads those paths and invokes elan's Lean on a single file with the library's implicit-variable options. It writes only local objects and acquires the shared low-priority lock separately for each command. Use [the module order](../work/verification/order.txt) to find the first missing dependency. Check only missing or changed modules and their affected dependents. For example, with the dependencies of the import root already available, the commands are

```sh
work/override
work/check Martin.lean
work/check ../work/verification/Audit.lean
```

The original run used the same-version cached Atlas definition and the locally elaborated proof objects. The cache is unnecessary for a fresh build. The module order includes the source for that definition. No other research repository is a build dependency.

On a separate machine without the shared queue, a fresh private checkout with elan, Git, and network access can resolve the pinned packages and build from `output/` using

```sh
lake exe cache get
lake build Martin
lake env lean ../work/verification/Audit.lean
```

Those clean-build commands describe recovery. They were not run on the shared machine. The [recorded audit](../work/verification/README.md) used incremental, one-target Lean invocations with existing dependency objects.
