# 输入

## 数学目标

* [分组原文](sequence.md)逐行摘自 [Atlas cache 93779b5e，第 1–32 行](https://github.com/TheorySwampland/research-atlas-cache/blob/93779b5ec0cf929ba22f9e5798d595d3f8bdeb11/problem/0008-phi4-motivic-coaction/attempt/20261211-framed-period-span/sequence.md#L1-L32)。主目标是第 24–32 行至“独立成立”的纯代数分组。末句关于图的正极小值和维数另以有限 Fourier 和证明。动机等式 (2) 未形式化。
* [评估](assessment.md)保留 2026-12-12 本机清单的 Constant term 段，原件现为 research-task 的 [task/research-swarm/lean/review/period-feasibility.md](https://github.com/ACACIA0047/research-task/blob/main/task/research-swarm/archive/lean/review/period-feasibility.md)。其工量数字是评估值。
* [计数定义](../output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean)是 [Comparator 6075d18f](https://github.com/ACACIA0047/research-atlas-comparator/blob/6075d18f74b1de0a0e95d4037415c7732f467233/lean/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean) 的逐字副本，也是工程实际导入的模块。[#25 原题](https://github.com/ACACIA0047/research-atlas-comparator/blob/6075d18f74b1de0a0e95d4037415c7732f467233/problem/0025-martin-sequence-completeness/statement.md)含实积分的双向等价。[#8 形式化状态](https://github.com/ACACIA0047/research-atlas-comparator/blob/6075d18f74b1de0a0e95d4037415c7732f467233/problem/0008-phi4-motivic-coaction/status.toml)说明缺失的几何定义。本单元没有导入占位 Challenge。
* 计数约定对应 Panzer–Yeats，[arXiv:2304.05299v2](https://arxiv.org/abs/2304.05299v2)，Theorem 1.3、Corollary 5.18 与 [Corollary 5.20](https://arxiv.org/pdf/2304.05299v2#page=40)。对四正则图，取 Kirchhoff 的树内边表示或题面的 Symanzik 树外边表示，在 $2r$ 次幂的中间对角上计数相同。本单元直接处理树外边。

## 课题仓既有成果

均取自 phi4-period 仓库 `2796d0a6b1a2daf54a443d3acbfb8a8ffa1cb220`，这些文件是数学输入。摘录内的链接已改为现行地址。

| 本地快照 | 原件 | 用途 |
| --- | --- | --- |
| [归一化](normalization.md) | [旧报告第 23–43、114–124 行](https://github.com/TheorySwampland/phi4-period/blob/2796d0a6b1a2daf54a443d3acbfb8a8ffa1cb220/research/martin-sequence-completeness/output/report.md#L23-L43) | 阶乘、增长与对角系数 |
| [Lucas](lucas.md) | [独立性笔记](https://github.com/TheorySwampland/phi4-period/blob/2796d0a6b1a2daf54a443d3acbfb8a8ffa1cb220/research/martin-sequence-completeness/work/lucas-linear-independence.md) | 纯矩例外、跨大小、系数域加强。只取离散部分 |
| [算术级数](progression.md) | [证书推论第 64–79 行](https://github.com/TheorySwampland/phi4-period/blob/2796d0a6b1a2daf54a443d3acbfb8a8ffa1cb220/research/martin-sequence-completeness/work/sequence-rigidity.md#L64-L79) | 固定同余类上最终相等。一般无穷指标集另计 |
| [图表](chart.md) | [图桥梁第 1–57 行](https://github.com/TheorySwampland/phi4-period/blob/2796d0a6b1a2daf54a443d3acbfb8a8ffa1cb220/research/martin-sequence-completeness/work/graph-bridge.md#L1-L57) | 射影参数、支撑和正极小值。此处经树分拆直接证明支撑，无积分收敛假设 |

## 版本

[校验和](SHA256)固定六份数学快照、[源码检索清单](upstream.tsv)与原定义。使用 `git show` 取固定提交的内容。清单保留实际检查过的仓库、提交、文件和整文件 Git blob，即使只读过其中的相关部分。使用决定见[上游核对](../work/upstream.md)与[许可说明](../output/NOTICE.md)。[工具链](../output/lean-toolchain)和 [Lake 清单](../output/lake-manifest.json)锁定构建环境。
