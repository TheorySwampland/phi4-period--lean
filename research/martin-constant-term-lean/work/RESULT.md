# 结果

**已证明带分子、移位与多项式权的常数项分组。原始 Martin 计数在任意一个固定同余类上最终相等，就在所有正指标上相等。** 对原始补全图，判据还可以直接换成任意射影图表的常数项整列相等，无须另给圈数相同。

[35 条最终类型与公理](TYPE.md) · [全部 314 条公开声明](verification/Audit.log) · [按声明查文件与行号](verification/source.tsv) · [证明与来源对照](MAP.md)

## 常数项

令 $s$ 为有限指标集，$D_i$ 为可变的坐标类型，$b_i,\Phi_i$ 为有理 Laurent 多项式，$k_i\in\mathbb N$，$P_i\in\mathbb Q[X]$。记

$$
F_i(n)=P_i(n)\operatorname{CT}(b_i\Phi_i^{n-k_i}),\qquad
C_i(m)=\operatorname{CT}(\Phi_i^m)\quad(m\ge 0).
$$

[constant_term_grouping](../output/Martin/Grouping.lean#L52) 的结论是

$$
\left(\forall n\gg 0,\ \sum_{i\in s}F_i(n)=0\right)
\Longrightarrow
\left(\forall n\gg 0,\ \forall z:\mathbb N\to\mathbb Q,\
\sum_{i\in s,\ C_i=z}F_i(n)=0\right).
$$

* 同一尾段对所有组同时有效。[grouping_from](../output/Martin/Grouping.lean#L40) 允许直接使用全关系已成立且覆盖所有移位的任一阈值。允许 $s$ 为空、序列重复、分子任意、权为零。无需选不同组的代表。
* [Laurent](../output/Martin/Laurent.lean) 是 `AddMonoidAlgebra ℚ (D → ℤ)`，对整数向量作有限支撑卷积。有限 $D$ 时就是通常的多元 Laurent 多项式，$D=\mathrm{Fin}(d_i)$ 可覆盖各有限维数。形式化也允许任意坐标类型的整数向量。移位用自然数减法，$n<k_i$ 的取值不参与推理。原文的 $k_i\ge1$ 包含在内。
* [有理函数](../output/Martin/Rational.lean#L86)允许极点。统一清分母只在避开全部极点的尾段使用。[系数域加强](../output/Martin/Scalar.lean#L45)允许权在任意零特征域 $K$ 的 $K(X)$ 中取值，$b_i,\Phi_i$ 仍取有理系数。没有将 $P_i$ 代入零来得出标架关系。

## 图计数

使用 [#25 的原始定义](../output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean)。$G$ 为有限多重图，$v$ 是实际顶点，$H=G\setminus v$。$M_H(r)$ 是 `martinTerm H r`，即在每条边有 $r$ 个不同标号副本的图上，分成 $2r$ 棵生成树的无序分拆数。另记 $A_H(r)$ 为有序的 $2r$ 元树族数，允许重复，要求每条实际边恰在 $r$ 个位置出现。

[计数公式](../output/Martin/Count.lean#L23) 对任何有至少两个实际顶点的有限 $H$ 和所有 $r\in\mathbb N$ 成立。令 $m=|E(H)|$，$\Psi_H$ 使用树外边，$\Phi_H=\Psi_H^2/\prod_{e\in E(H)}x_e$。则

$$
(2r)!\,M_H(r)=(r!)^m A_H(r),\qquad
A_H(r)=[x^{r\mathbf1_{E(H)}}]\Psi_H^{2r}
       =\operatorname{CT}(\Phi_H^r).
$$

* 第一式在自然数中成立。第二式把树元组数嵌入有理数。未使用模素数除阶乘。[逐位 Lucas 同余](../output/Martin/Digit.lean#L90)的对象是 $A_H$。
* 当 $G$ 满足 `IsPrimitiveCompletion` 时，$n_G=|V(G)|\ge3$，$h=n_G-2$，$m=2h$，射影自由维数 $d=2h-1$。任取一条实际边 $e_0$ 固定为一，令 $\Phi_{H,e_0}$ 为剩余变量上的 [phiChart](../output/Martin/Chart.lean#L47)。[martin_chart_deletion](../output/Martin/Coefficient.lean#L48) 给出 $A_H(r)=\operatorname{CT}(\Phi_{H,e_0}^r)$ 的相同阶乘式。非实际边从未计入 $m$。
* [martin_deletion_eq](../output/Martin/Deletion.lean#L51) 表明同一个有限四正则、至少三顶点的图，换删点不改变原始计数，允许自环与不连通。更一般的 [tree_partition_deletion_eq](../output/Martin/Deletion.lean#L36) 处理 $2k$ 正则图的 $k$ 棵树分拆。原始图还可同时更换固定边。若 $r=0$，复制图无边，仍有一个空分拆。Atlas 序列从 $r=1$ 开始。
* 原始补全图的两棵互补树给出 $\binom{2r}{r}\le A_H(r)\le |\mathcal T(H)|^{2r}$，其中 $\mathcal T(H)$ 是生成树集。由此 [martin_log_growth](../output/Martin/LogGrowth.lean#L67) 得 $\lim_{r\to\infty}\log M_H(r)/(r\log r)=2n_G-6$。

## 恢复

| 输入 | 已核验结论 | 范围 |
| --- | --- | --- |
| [两条原始计数最终相等](../output/Martin/Tail.lean#L101) | 所有 $r\ge0$ 相等 | 任意两个至少有两顶点的有限多重图，无原始性或非零假设 |
| [无穷多个原始项相等](../output/Martin/Growth.lean#L75) | 补全图大小相同 | 两个原始补全图，各自任删一点 |
| [无穷多个平方指标的图表常数项相等](../output/Martin/Dimension.lean#L61) | 自由维数、补全图大小及正实极小值相同 | 同上，另可任择各自的固定边 |
| [一个同余类上的原始计数最终相等](../output/Martin/Arithmetic.lean#L63) | 大小、常数项整列及全部 Martin 项相等 | 同上，步长 $q>0$ 与余数 $a$ 任意 |
| [一个同余类上的图表常数项最终相等](../output/Martin/Bridge.lean#L45) | 等价于全部正指标原始 Martin 项相等 | 同上，无同圈数前提 |

正极小值指 $\Psi_H(x)^2/\prod_{e\ne e_0}x_e$ 在所有自由参数严格为正、$x_{e_0}=1$ 时的最小值。等式中的正实参数延拓采用 [chartParameter](../output/Martin/Chart.lean#L139)。[chart_scale](../output/Martin/Dimension.lean#L44) 证明该最小值 $c$ 达到，且某些 $L,B>0$ 满足

$$
L c^{t^2}\le t^d A_H(t^2)\le B c^{t^2}\qquad(t\gg0).
$$

在本机旧稿中，任意无穷指标集恢复整列的主张还需分析论证。此处只在上表明确给出的输入下主张整列恢复。有限前缀并未得到判定界。

## 跨图关系

[图表分组](../output/Martin/Bridge.lean#L71)直接把第一节中的 $\Phi_i$ 取为真实删点图表。若再给 $d_i\in\mathbb N$，在任意固定同余类 $n\equiv a\pmod q$、$q>0$ 上有 $\sum_i (n!)^{d_i} F_i(n)=0$ 最终成立，则按 $(d_i,M_i)$ 分组后，组内 $\sum F_i(r)=0$ 对同一同余类中每个达到全部移位的 $r$ 成立。这里 $d_i$ 是任给的阶乘幂，和图的自由维数无关。[有理函数图表分组](../output/Martin/Bridge.lean#L96)处理无额外阶乘幂的普通尾段。

对纯 Martin 项，[martin_rational_relation_field](../output/Martin/Scalar.lean#L115) 给出零特征域 $K$、任意 $P_i\in K(X)$ 的完整等价

$$
\left(\forall n\gg0,\ n\equiv a\pmod q\Longrightarrow\sum_i P_i(n)M_i(n)=0\right)
\Longleftrightarrow
\left(\forall z:\mathbb N\to\mathbb N,\ \sum_{i:M_i=z}P_i=0\text{ in }K(X)\right).
$$

多重图类型、顶点和边类型都可随 $i$ 变化。图假设仅对有限集 $s$ 内要求，删点和图表选择是全指标类型上的函数，可直接把该有限族作为指标类型。若正指标上的 Martin 序列两两不同，每一系数本身为零。对一般纯 Laurent 序列，[独立性](../output/Martin/Pure.lean#L72)显式要求每条序列至少有一个非零正指标项，排除只在零点非零的序列。

## 验收边界

* 只报 [Lean 审计](verification/README.md)。没有匹配这些子结论的独立登记声明，未运行 Comparator，未修改题面或新增题号。
* 证明在树分拆定义内闭合。没有另建 Panzer–Yeats 的递归 Martin 定义并与之比较。
* 形式化不涉及两个实周期积分相等、鞍点全阶展开、Mellin 恢复、相对上同调、消失球、标架比较或动机式 (2)。没有推出 #8 的一般余作用或 #25 的任何周期方向。
