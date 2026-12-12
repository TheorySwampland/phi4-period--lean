# 常数项分组与 Martin 序列

## 任务

### 形式化目标

对任意有限族、可不同维数的有理多元 Laurent 多项式 $b_i,\Phi_i$、自然数移位 $k_i$ 及 $p_i\in\mathbb Q[X]$，由 $\sum_i p_i(n)\operatorname{CT}(b_i\Phi_i^{n-k_i})$ 最终为零推出按 $m\mapsto\operatorname{CT}(\Phi_i^m)$ 整列相等划分的每一组也最终为零。原文要求 $k_i\ge1$。参见[原文第 10–32 行](input/sequence.md)与[清单](input/assessment.md)。

随后以 [#25 实际定义](output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean)为准，建立有标号边、无序树分拆、常数项之间的计数公式，证明从某项起相等可恢复全部正指标 Martin 项。只处理代数和组合结论。普通实周期、动机等式、一般余作用与 #25 逆向均未纳入。本范围没有独立登记的匹配题目，只作 Lean 审计。

### 已有材料

[输入与版本](input/README.md) · [状态](work/STATE.md) · [独立工程](output/) · [草稿](draft/README.md)。全称结论不按参数扩表。若确需个案，在这里记录用途和停止条件。

### 资源和权限

* 写入仅限本目录，含临时文件和构建产物。项目、相邻单元、比较仓、共享缓存和文献只读。仅按批提交本目录，保留 Owner 私有同步和并行工作，不推送、不发布。
* 默认 Home 的原生同模型代理共用 [单文件检查入口](work/check)。优先级为 Ising C、研究、Lean。固定 Lean 4.37.0-rc1，Mathlib 31ce06ea，使用本地 Lake overrides。每次一个目标，单锁、低优先级、单线程，避开全编和重放。
* 以 Owner 指令、目标完成或本账号实测周余低于 1% 为交接条件。普通进展只在本地记录，定稿或停收报 t147。原题突破、实质阻塞、待处理的跨组依赖才报 t13y，不双发。

## 证明推进

先核查上游与本地源码，复用版本相符的证明。增量构建。禁止额外公理、占位证明、导入占位 Challenge。草稿在 `draft/`，状态与审计在 `work/`。区分已编译、独立导入审计与未完成部分。

## 交付

工程保存在 `output/`。记录依赖恢复、源映射、复用与新增、全称范围及其限制。保留最终 Lean 类型全部参数与假设、实际传递公理、可执行的独立审计。
