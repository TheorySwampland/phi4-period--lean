# 证明与来源对照

[输入版本](../input/README.md) · [最终类型](TYPE.md) · [完整声明索引](verification/source.tsv)

下文按数学依赖说明各步。源码索引按导入顺序列出每条公开声明的路径和实际行号。新增指本单元的 Lean 代码，未作数学优先权判断。

## 分组

[原文](../input/sequence.md#L24-L32)固定 $r,m$ 后取大素数 $p$。Lean 用 `∀ᶠ p : PrimeIndex in atTop` 表达，素数阈值可以随 $r,m$ 改变。有限求和前才合并族内各项的阈值。

1. [Residue](../output/Martin/Residue.lean#L28-L135) 定义分母在 $\mathbb F_p$ 中非零的有理数子环和到素域的环同态。`Agree p a b` 同时要求两端都在该子环中且像相同。固定有理数若对所有充分大素数都与零相合，其分子为零。逐个单项式归纳得到 $P(r+pm)\equiv P(r)$。
2. [Lucas](../output/Martin/Lucas.lean#L21-L112) 将任意固定的两个 Laurent 多项式 $A,B$ 提升到此子环上的幺半群代数。对 $A$ 每个非零支撑向量只选一个非零坐标，有限多个绝对值给出素数界。故 $v\ne0$ 时 $A_{-pv}=0$。在素域对 $B$ 作线性归纳，单项式情形直接用 $A_{-pv}$，和的情形用 Frobenius。于是
   $$
   \operatorname{CT}(A B^p)\equiv\operatorname{CT}(A)\operatorname{CT}(B)\pmod p.
   $$
   取 $A=b\Phi^{r-k}$，$B=\Phi^m$。整个论证允许零系数消失、支撑收缩和不同坐标类型。
3. [Separation](../output/Martin/Separation.lean#L22-L89) 抽出数位规则 `SplitsFrom N F C`。用全关系在 $r+pm$ 的值并取模，得到 $\sum_i F_i(r)C_i(m)=0$。要抽取指定整列 $z$ 的组，若某项 $j$ 在组外，选 $m$ 使 $C_j(m)\ne z(m)$。将各项替换为 $F_i(n)(C_i(m)-C_j(m))$ 后数位规则不变，且可删去第 $j$ 项。对剩余指标归纳，目标组上唯一增加的标量为 $z(m)-C_j(m)\ne0$。这实现了原文的有限插值，不要求预先知道区分指标的统一界。
4. [Grouping](../output/Martin/Grouping.lean#L40-L63) 给出指定阈值和最终式。[Rational](../output/Martin/Rational.lean#L28-L99) 对全族一次清分母，保留任意子族的系数和判据。[Scalar](../output/Martin/Scalar.lean#L19-L70) 将零特征域系数投到有理线性泛函。先固定全族共同阈值，再用所有泛函检验每个固定分组值，避免交换无限族的“最终”量词。

## Martin 计数

[真实输入](../output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean#L40-L79)采用割、基数、无序分拆和有标号复制边。[旧稿](../input/normalization.md)的两个阶乘分别由双射产生。

| 环节 | 接口与证明 |
| --- | --- |
| [复制边投影](../output/Martin/Projection.lean#L55-L86) | 从已有一侧逐条选跨割边，每次纳入一个新点，由此得击中所有割至少需 $|V|-1$ 条边。复制树的投影仍击中所有割，故每棵树内投影单射 |
| [无序变有序](../output/Martin/Order.lean#L116-L146) | [槽位定义](../output/Martin/Tuple.lean)逐条指定每个副本所属的唯一槽位。删点后至少有两顶点，每棵树非空，不可能有两个槽位对应同一树块。无序块赋序有 $(2r)!$ 种 |
| [给每条边加标号](../output/Martin/Lift.lean#L67-L178) | 有序复制树分拆与平衡树元组加上每条实际边的 $\mathrm{Occ}(T,e)\simeq\mathrm{Fin}(r)$ 等价。原图的树可在不同槽位重复。各条边独立选择标号，共 $(r!)^{|E(H)|}$ 种 |
| [树多项式](../output/Martin/Symanzik.lean#L35-L99) | 先展开 $2r$ 份独立树选择，再合并同类项。实际边 $e$ 的净指数是 $r-\#\mathrm{Occ}(T,e)$，非实际边的指数恒为零。常数项正好计平衡元组 |
| [对角及图表](../output/Martin/Coefficient.lean#L18-L57) | [齐次度](../output/Martin/Chart.lean#L67-L111)决定被省略的那个指数。环同态取非零实数值，得到 [原 symanzik](../output/Martin/Chart.lean#L184-L218) 的确切树外边乘积与自由参数之积。只比较函数，没有比较积分 |
| [全素数数位式](../output/Martin/Digit.lean#L21-L102) | 从树展开得整数系数提升。支撑在 $[-r,r]$ 的立方体内，故每个 $r<p$ 都满足隔离，迭代得到完整数位乘积 |

[Count](../output/Martin/Count.lean#L23-L74) 合并双射，证明计数和逐项消去公式。数学出处为 [Panzer–Yeats 5.20](https://arxiv.org/pdf/2304.05299v2#page=40)。实际构造使用 `Tree` 子类型和有限等势，没有引入 Kirchhoff 系数等于 Martin 项的公理。

## 换删点

[Deletion](../output/Martin/Deletion.lean) 给出 [Panzer–Yeats 定理 1.3](https://arxiv.org/abs/2304.05299v2) 中的删点独立性。证明没有将树计数同文献的递归量重新等同。

* 在无自环分支，把删 $v$ 的树根设在 $w$，反向则把根设在 $v$。两边的非根顶点都是 $V\setminus\{v,w\}$。每个颜色是一棵树，当且仅当为每条边指定一个非根端，使每个非根点在该色中恰用一次的方案唯一。正向从根逐岸扩张，反向若漏割，可在不含根一侧找到一个非空极小可替换集而改变指派。见 [Tree](../output/Martin/Deletion/Tree.lean#L176) 与 [Color](../output/Martin/Deletion/Color.lean#L160)。
* [Orientation](../output/Martin/Deletion/Orientation.lean#L144) 以两次删除后共同保留的边的端点次序作参数。左边取第一端，右边取第二端。只在一侧出现的边有唯一非根端。每个内部顶点两侧的出边数之和为它原来的度，见 [Incidence](../output/Martin/Deletion/Incidence.lean#L15)。
* 固定颜色后，起点和颜色的映射必须双射到顶点与颜色的笛卡尔积。若有另一种指派，将所有不同边连同颜色标出，两端的顶点颜色对像集相同。反过来，任何被满足的非空平衡标记集都可整体翻转，破坏唯一性。见 [Cycle](../output/Martin/Deletion/Cycle.lean#L98)。
* 对固定标记集，若左侧可解，则每个顶点左侧恰有 $k$ 条出边，度数迫使右侧也是 $k$。用两端的顶点颜色对匹配受约束边，按顶点配对余边，得到两侧解数相等。若左侧无解，反向比较即可。见 [Extend](../output/Martin/Deletion/Extend.lean#L34) 与 [Forced](../output/Martin/Deletion/Forced.lean#L117)。标记约束相交对应标记集取并，平衡性在并下保持。[Reversal](../output/Martin/Deletion/Reversal.lean#L89) 逐个排除非空平衡事件，[Compare](../output/Martin/Deletion/Compare.lean#L32) 对共同定向参数求和。
* [Loop](../output/Martin/Deletion/Loop.lean#L75) 中若自环仍在图上，树无法覆盖它。若自环在删点，删去的边数不足，余边超出树分拆允许的总数。最后用 [Copy](../output/Martin/Deletion/Copy.lean#L11) 证明删点与复制可交换，直接回到 `martinTerm`。

## 互补树、正性与增长

[Degree](../output/Martin/Degree.lean#L57-L111) 用限制握手公式 $4|S|=2|E(G[S])|+|\partial S|$ 及四割下界，得到删点图边数 $2(n_G-2)$，每个非空诱导子图满足 $|E(H[S])|\le2(|S|-1)$。

[Rank](../output/Martin/Rank.lean) 对边子集 $X$ 取在每条边两端相等的有理顶点势空间。余维 $r(X)$ 单调且子模。按点在全部势上的取值分成纤维，$X$ 中的边都留在某个纤维内。势空间注入纤维标签的函数空间，结合逐纤维稀疏界得 [每个 $X$ 满足 $|X|\le2r(X)$](../output/Martin/RankBound.lean#L61)。

[子模二分](../output/Martin/Partition.lean#L106) 由总容量条件把边分给两侧。若最后一条边无法交给任一侧，对两个违反容量的见证集合用交并基数和子模性导出矛盾。带走该边的一侧在较小问题上使用 $f'(A)=f(A\cup\{e\})-1$。两侧的秩都不超过 $|V(H)|-1$，因此总边数迫使两侧饱和。满秩意味着只剩常势，漏割的指标函数会给出非常势。于是得到 [互补的两棵树](../output/Martin/Packing.lean#L52)。

[Bound](../output/Martin/Bound.lean#L43-L97) 从 $2r$ 个位置任选 $r$ 个放第一棵树，其余放第二棵，得到中心二项式下界。记 $T=|\mathcal T(H)|$，则 [Growth](../output/Martin/Growth.lean#L35-L87) 给出

$$
(r!)^{2(n_G-3)}\le M_H(r)\le (r!)^{2(n_G-3)} T^{2r}.
$$

阶乘最终支配任何固定底数的指数，故较大图在整条尾段上严格较大。用 Stirling 的对数下界夹逼另得[增长极限](../output/Martin/LogGrowth.lean#L51-L80)。

## 尾项与算术级数

* [Tail](../output/Martin/Tail.lean#L34-L113) 直接在 $pm$ 处取模。纯矩 $C(0)=1$，故最终相等的纯矩恢复每个 $m>0$ 的值。有额外阶乘时先消去较小的公共幂，再取模。若两阶乘幂不同，低幂一方的所有正指标矩均须为零，高幂一方也由尾项恢复得零。由此至少两顶点的任意一对有限图都适用。
* [Progression](../output/Martin/Progression.lean#L43-L140) 从有限个模 $q$ 剩余类中挑出含无界素数的一类 $b$。插入一次固定数位 $m$ 使同余类改变量为 $bm$。重复 $q$ 次回到原类，同时多出 $C_i(m)^q$ 因子。因此能对整列的逐项 $q$ 次幂做分组。非负序列或奇数 $q$ 可消去幂。[Arithmetic](../output/Martin/Arithmetic.lean#L50-L81) 先由无界吻合恢复大小，再由一个同余类的尾段恢复正矩整列。
* [Factorial](../output/Martin/Factorial.lean#L90) 在 $r+pqm$ 处取模，$m>0$，只留下当前无阶乘的项。视所得式为关于 $m$ 的关系，按 $C_i(q\,\cdot)$ 整列分离。移除这一层，余项消去一个阶乘再归纳。纯矩在 $q=1$ 时满足必要的可见性，正矩在任意 $q>0$ 时满足。见 [Pure](../output/Martin/Pure.lean#L40) 与 [Independence](../output/Martin/Independence.lean#L19-L75)。后者借算术级数判据把采样整列还原为全整列。
* [Relation](../output/Martin/Relation.lean#L26) 乘回公共的 $(2n)!$，将每个原始 Martin 项换为阶乘幂乘纯矩。每组系数多项式有无穷多个根，故恒为零。清分母给有理函数版。[Scalar](../output/Martin/Scalar.lean#L78) 用有理对偶分离把结论推到任意零特征系数域，与[旧稿离散独立性](../input/lucas.md)对照。

## 维数与正极小值

为核验[原文第 32 行末句](../input/sequence.md#L32)，只需大尺度的双侧界。这里换用有限格点求和，整个证明不依赖周期积分的收敛性。

1. [Sparse](../output/Martin/Saddle/Sparse.lean#L22) 使用原始性中“大小为四的割必隔离单点”的条款。在删点图上，至少两个顶点的真子集满足严格稀疏界。把边 $b$ 改成边 $a$ 的平行副本，每个这样的子集至多多一条边。仍能打包出两棵互补树。将标号投回原图时每棵树内单射，得到净指数 $\delta_b-\delta_a$。取其中一条边为固定边，便得到 [每个正负单位步及零步](../output/Martin/Saddle/Support.lean#L39)。
2. 令 $v_j$ 遍历 [有序树对的指数](../output/Martin/Saddle/Graph.lean)，重复者分别计数。$V(x)=\sum_j\exp(\langle x,v_j\rangle)$ 为图表在正参数 $\exp x$ 上的值。正负单位步控制每个坐标且给严格凸性。[Minimum](../output/Martin/Saddle/Minimum.lean) 得唯一极小点 $x_*$，$c=V(x_*)>0$，权 $p_j=\exp(\langle x_*,v_j\rangle)/c$ 的均值为零。
3. 写 $W(\theta)=\sum_j p_j e^{i\langle\theta,v_j\rangle}$。长度 $n$ 的每个词的位移都在 $[-n,n]^d$。在每坐标取 $2n+1$ 个等距角度，[正交求和](../output/Martin/Saddle/Orthogonal.lean#L62)保留且仅保留零位移。零位移时倾斜因子为一，[Extraction](../output/Martin/Saddle/Extraction.lean#L29) 给
   $$
   (2n+1)^d A_H(n)=c^n\sum_{j\in[-n,n]^d\cap\mathbb Z^d}
      \Re\bigl(W(2\pi j/(2n+1))^n\bigr).
   $$
4. 取 $n=t^2$。在 $\|j\|_\infty\le Rt$ 的任一固定倍数窗口内，均值消去虚部一次项，[Taylor](../output/Martin/Saddle/Taylor.lean#L112) 得 $\Re W\ge1-O_R(t^{-2})$、$|\Im W|=O_R(t^{-3})$，故 [Near](../output/Martin/Saddle/Near.lean#L85) 给 $\Re(W^{t^2})$ 一致正下界。另一方面，$1-|W|^2$ 是非负的两步余弦亏损之和。保留零步和最大坐标方向的单位步一对，得到 [Decay](../output/Martin/Saddle/Decay.lean#L70) 的二次亏损。在第 $m=\lfloor\|j\|_\infty/t\rfloor$ 层上用 $e^{-\alpha m}$ 控制，每层点数至多 $(3(m+1)t)^d$，于是有[一致可求和尾界](../output/Martin/Saddle/Shell.lean#L67)。
5. 先取 $R=1$ 的内窗下界，再选一个足够大的固定 $R$ 使外尾代价小于该内窗贡献的一半，最后令 $t$ 足够大以使中间环带非负。这一次序在 [Window](../output/Martin/Saddle/Window.lean#L37) 中显式实现。[Estimate](../output/Martin/Saddle/Estimate.lean#L53) 给 $A_H(t^2)\asymp c^{t^2}t^{-d}$。[Scale](../output/Martin/Saddle/Scale.lean#L56) 先比较指数底数再比较幂次。
6. [Dimension](../output/Martin/Dimension.lean#L61) 把上述界带回题面的全部正参数。$d=2(n_G-2)-1$ 确定大小，故整列常数项相同时原始归一化也相同。[Bridge](../output/Martin/Bridge.lean#L71) 最终按实际 Martin 整列分组，接合一般 Laurent 定理与图计数。

这里的 $c$ 是单个实数，分组使用的 $C_i$ 是完整函数。相同极小值和维数不足以由本证明推出整列相同。
