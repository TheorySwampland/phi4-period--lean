# 常数项分组与 Martin 序列

## 结论

**已完成 Lean 审计。** 一般有限异维有理 Laurent 族的带分子、移位和多项式权常数项关系按纯矩整列相等分组后，各组在同一尾段上消去。原始补全图的 Martin 项在任意一个固定同余类上最终相等，即可恢复全部正指标项。任意图表的常数项整列也足以判定这两条原始 Martin 序列是否相等，无须预设图大小相同。

[完整范围](work/RESULT.md) · [35 条最终类型与公理](work/TYPE.md) · [证明映射](work/MAP.md) · [源码](output/Martin.lean) · [独立导入证据](work/verification/README.md) · [上游核对](work/upstream.md) · [本端记录](work/STATE.md)

| 目标 | 直接入口 | 量词边界 |
| --- | --- | --- |
| [#8 分组步骤](input/sequence.md#L24-L32) | [constant_term_grouping](output/Martin/Grouping.lean#L52) | 任意有限族，坐标类型随指标变化。移位可为零。结论对所有整列同时成立 |
| [#25 计数](output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean#L60-L79) | [martin_moments_deletion](output/Martin/Count.lean#L48) · [martin_chart_deletion](output/Martin/Coefficient.lean#L48) | 复制边有标号，树分拆无序。保留 $(2r)!$ 与 $(r!)^{2(|V(G)|-2)}$ |
| 删点及图表 | [martin_deletion_eq](output/Martin/Deletion.lean#L51) · [chart_deletion_eq](output/Martin/Deletion.lean#L61) | 有限四正则图至少三顶点可换删点。原始图还可换任一实际固定边 |
| 尾项恢复 | [martin_tail](output/Martin/Tail.lean#L101) · [martin_progression](output/Martin/Arithmetic.lean#L63) | 普通尾段只需每图至少两顶点。单一同余类的加强适用于任意原始补全图及任意删点 |
| 维数与正极小值 | [dimension_minimum](output/Martin/Dimension.lean#L61) · [martin_iff_chart](output/Martin/Dimension.lean#L126) | 无界多个平方指标的常数项吻合可恢复维数与最小值。恢复整列另有明确条件 |
| 两题衔接 | [martin_chart_grouping](output/Martin/Bridge.lean#L71) · [martin_rational_relation_field](output/Martin/Scalar.lean#L115) | 带分子图表矩可按真实 Martin 类分组。纯 Martin 序列在零特征有理函数域上的关系等价于同类系数相消 |

**未核验原文动机等式 (2)**。本端未证明普通周期识别、#25 逆向或 #8 一般动机余作用。未将任意无穷集、有限前缀等同于单一同余类的整个尾段。未另建递归 Martin 定义。无对应的独立登记子题，只报 Lean 审计，未运行 Comparator。

## 任务

### 形式化目标

从 [93779b5e 的原文](input/sequence.md)与[可行性清单](input/assessment.md)出发，先处理一般代数分组，再复用真实 [Definition.lean](output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean) 完成统一计数与尾项恢复。图的维数与正极小值另由有限 Fourier 估计得到。此部分不进入一般代数分组的依赖。全程均为全称证明，未按参数扩表或以算例替代原结论。

### 已有材料

[输入与版本](input/README.md) · [独立工程与恢复](output/README.md) · [状态](work/STATE.md) · [草稿目录](draft/README.md)。原始 Lean 定义 80 行逐字保留。新写 67 个模块共 6,377 行，含注释与导入。234 条公开定理均已核验。所有公开声明的传递公理并集为 `propext`、`Classical.choice`、`Quot.sound`。

### 资源和权限

* 写入仅限本单元，含临时文件和构建产物。其他仓库、相邻单元、共享缓存和 sidecar 只读。仅分批提交本目录，保留 Owner 私有同步。未直接推送或发布。
* 默认 Home 的同模型原生代理共用[单文件检查](work/check)。Ising C 和研究优先。Lean 4.37.0-rc1，Mathlib 31ce06ea。按 [Lake 路径覆盖](work/override) 复用缓存，每次一个实际目标，低优先级单锁单线程，避开全编与大型重放。
* 普通进展与复核只记本端。定稿或停收交 t147。原题突破、实质阻塞或需处理的跨组依赖才另按 Owner 指定路线报告，不双发。

## 交付

正式源码版本 `5ce0eff`。完整 [公开声明索引](work/verification/source.tsv)、[Lean 类型和公理原始输出](work/verification/Audit.log)、[检查汇总](work/verification/summary.json)与[散列](work/verification/SHA256)均在本单元。项目不使用新增公理、占位证明或占位 Challenge。现已完成已授权的离散与常数项目标，无待编译的正式模块。

## 旧路径

`input/` 保留读取时的原样，不随路径迁移改写；其中 research-discussion 的 `zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/lean/`。`work/verification/SHA256` 中 `work/check` 一行随全机锁的撤销更新，验收时的清单与脚本用 `git show 315f5e4^:research/martin-constant-term-lean/<文件>` 取回。
