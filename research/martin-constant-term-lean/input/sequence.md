# 带指标系数的序列与相对上同调

沿用[环面](torus.md)与[消失球](martin.md)的约定。设 $a=b/\Phi^k$ 是允许的收敛矩的系数，$\omega=a\nu$，写
\[
 f_{\Phi,a}(n)=\operatorname{CT}(b\Phi^{\,n-k})\quad(n\gg0),
 \qquad c_\Phi(n)=\operatorname{CT}(\Phi^n)\quad(n\ge0).
\]
序列只取充分大整数上的芽，允许 $a$ 取有限线性组合。此处 $c_\Phi$ 表示整列，正极小值仍单记为 $c$。

## 加强的线性定理

给有限多个题面图，允许不同圈数；取 $p_i\in\mathbb Q[n]$。若
\[
 \sum_i p_i(n) f_{\Phi_i,a_i}(n)=0\qquad(n\gg0),
 \tag{1}
\]
则按 $c_\Phi$ **整列相同**分组，每组 $J$ 都有
\[
 \sum_{i\in J}p_i(0)\,[M_{G_i},\sigma_{G_i},a_i\nu_i]^{\mathfrak m}=0 .
 \tag{2}
\]
亦可用在 $0$ 处正则的有理函数作系数，清分母即可。

**分组。** 采用[专项审读](https://github.com/ACACIA0047/research-discussion/blob/main/zoo/lean/review/martin-update.md)提示的 Lucas 拆分思路，以下给出带分子与指标系数的推导。固定充分大的 $r$ 和任意 $m\ge0$，取任意充分大素数 $\ell$。代入 $n=r+\ell m$ 后模 $\ell$，利用
\[
 b\Phi^{r-k}(\Phi^m)^\ell\equiv b\Phi^{r-k}\Phi(x^\ell)^m .
\]
第一因子的所有指数的绝对值都小于 $\ell$，所以只有其常数项可参与。又 $p_i(r+\ell m)\equiv p_i(r)$，得到
\[
 \sum_i p_i(r) f_{\Phi_i,a_i}(r)c_{\Phi_i}(m)=0
\]
对所有充分大素数成立，故为有理等式。固定 $m$，这又是关于所有充分大 $r$ 的原型等式，因而可迭代加入任意多个 $c_{\Phi_i}(m_j)$ 因子。对每对不同整列，各挑一个区分它们的指标，则这些指标上的有理坐标函数的多项式可以插值出每个等价类的指示函数。因此 (1) 在每组内独立成立。由[鞍点公式 (5)](martin.md)，同整列给相同的 $c$ 与相同的维数 $d$，后者由 $n^{-d/2}$ 确定。
