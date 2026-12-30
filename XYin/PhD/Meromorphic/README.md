# 亚纯性与亚纯函数域

《模函数在极点处的取值》（[中文](Notes/ModularFunctionsAtPoles-zh-CN.tex) ·
[British English](Notes/ModularFunctionsAtPoles-en-GB.tex)）比较了正规形、部分函数和黎曼球面值函数。
第 3 页用 CM 点 $i$ 说明为什么判断特殊值的代数性时还要检查正则性。两份源稿均可独立用 XeLaTeX 编译。

## Cox 用哪个谓词

[ModularFunction Γ](../../ForMathlib/NumberTheory/ModularFunctions/Basic.lean) 的底层是普通函数 `ℍ → ℂ`。
它满足权零 slash 不变性、`meromorphic' : MMeromorphicNF ℂ toFun` 和每个尖点的指数增长条件。
正规形在可去奇点取解析延拓值，在极点取零。要断言某个特殊值是经典意义下的有限值，
还应证明该点的阶非负，或直接证明函数在该点全纯。

[CM 点测试](../../../XYinTest/ModularFunctions/SpecialValues.lean) 在模函数域内构造
$t = j - j(i)$，证明 $t^{-1}(i)=0$ 是代数数，同时证明 $t^{-1}$ 在 $i$ 处的阶严格为负。
对正规代表，`(f.mmeromorphicNF τ).mdifferentiableAt_of_order_nonneg h`
可将 `h : 0 ≤ mmeromorphicOrderAt ℂ ⇑f τ` 转成该点的可微性。

[模函数运算测试](../../../XYinTest/ModularFunctions/Arithmetic.lean) 展示两种常用写法。

```lean
import XYin.ForMathlib.NumberTheory.ModularFunctions.Algebra
open UpperHalfPlane
open scoped MatrixGroups

variable {Γ : Subgroup (GL (Fin 2) ℝ)} (f g : ModularFunction Γ)

example : MMeromorphic ℂ (fun τ : ℍ ↦ f τ * g τ) :=
  f.mmeromorphic.mul g.mmeromorphic

example [Γ.HasDetPlusMinusOne] : MMeromorphicNF ℂ ⇑(f * g) :=
  (f * g).mmeromorphicNF
```

第一式处理逐点乘积，第二式使用模函数乘法得到的正规代表。
`f.coe_mul_eq_toMMeromorphicNF g` 证明第二个函数恰好是第一个函数的正规化，
`f.coe_add_eq_toMMeromorphicNF g` 给出相应的加法结论。例如在 $j(ρ)=0$ 处，
逐点计算 $j(ρ)j(ρ)^{-1}$ 得到零，模函数域里的 $j j^{-1}$ 却恒等于一。
[Algebra](../../ForMathlib/NumberTheory/ModularFunctions/Algebra.lean) 中的
`mul_apply_eq_iff_mmeromorphicNFAt` 与 `add_apply_eq_iff_mmeromorphicNFAt`
给出逐点取值与运算可交换的充要条件，即对应的逐点表达式在该点已是正规形。

若已有 `hf : 0 ≤ mmeromorphicOrderAt ℂ ⇑f τ` 和相应的 `hg`，
可直接使用 `f.add_apply_of_order_nonneg g hf hg` 与 `f.mul_apply_of_order_nonneg g hf hg`。
若分子和分母的倒数都在 `τ` 正则，可用 `f.div_apply_of_order_nonneg g hf hinv`，
其中 `hinv : 0 ≤ mmeromorphicOrderAt ℂ ⇑(g⁻¹) τ`。这也覆盖分母有极点的情形。
若已知 `hne : g τ ≠ 0`，可直接使用 `f.div_apply_of_ne_zero g hne`，无需另证分子正则。

[一级模函数构造器](../../ForMathlib/NumberTheory/ModularFunctions/Basic.lean) `ModularFunction.ofLevelOneCuspData`
和 [Γ₀(N) 构造器](../../ForMathlib/NumberTheory/ModularFunctions/Congruence.lean)
`ModularFunction.ofGamma0CuspData` 都直接接收 `MMeromorphicNF ℂ f`。
已有 `MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet` 的调用可改用
`ModularFunction.ofGamma0CuspDataOfComplex`，其余参数不变。
[尖点增长判据](../../ForMathlib/NumberTheory/ModularFunctions/Cusps/Basic.lean)也使用 `MMeromorphicNF ℂ f`。
对于正负两种行列式，[权零 slash 作用](../../ForMathlib/NumberTheory/ModularFunctions/NormalFormSlash.lean)
均保持正规形，可用 `hf.slash_zero γ`。

Cox 的 [CuspData](../Cox/ModularFunction/CuspData.lean) 用 `MMeromorphic ℂ f`
记录上半平面内部的亚纯性。在尖点处，局部变量是复数 $q$，条件仍为
`MeromorphicAt (cuspFunction …) 0`。
[插值系数](../Cox/ModularPolynomial/Interpolation.lean) 的亚纯性证明
`Cox.interpolation_coeff_mmeromorphic` 直接使用全纯复合、乘法和有限和。

## 共享实现与导入

两个谓词共用方案 E。源空间 `M` 局部以任意非平凡赋范域 `𝕜` 为模型，
值域 `E` 是赋范 `𝕜` 向量空间。在点 `x` 用 `extChartAt 𝓘(𝕜) x` 把问题化成
一元的 `MeromorphicAt` 或 `MeromorphicNFAt`。定义只需要拓扑与 `ChartedSpace 𝕜 M`。
在相容解析坐标图中判定结果和阶均不变。复一维情形中，坐标变换为复 C¹ 已足够。
这里的一维限制针对源空间，值域可以是高维的。

| 需要的内容 | 模块 |
| --- | --- |
| 一元辅助引理，多项式求值、负号和复共轭 | [Analysis/Meromorphic](../../ForMathlib/Analysis/Meromorphic) |
| 穿孔邻域有界性、正规化后的连续上界和正规代表的唯一性 | [Analysis/Meromorphic/NormalForm](../../ForMathlib/Analysis/Meromorphic/NormalForm.lean) |
| `MMeromorphicAt`、`MMeromorphicOn`、`MMeromorphic` 与逐点运算 | [Basic](../../ForMathlib/Geometry/Manifold/Meromorphic/Basic.lean)、[Arithmetic](../../ForMathlib/Geometry/Manifold/Meromorphic/Arithmetic.lean) |
| `mmeromorphicOrderAt`、运算法则与换坐标 | [Order](../../ForMathlib/Geometry/Manifold/Meromorphic/Order.lean)、[OrderChart](../../ForMathlib/Geometry/Manifold/Meromorphic/OrderChart.lean) |
| `MMeromorphicNFAt`、`MMeromorphicNFOn`、`MMeromorphicNF` 与正规化 | [NormalForm](../../ForMathlib/Geometry/Manifold/Meromorphic/NormalForm.lean)、[Normalization](../../ForMathlib/Geometry/Manifold/Meromorphic/Normalization.lean) |
| 解析复合、坐标无关性和复可微接口 | [Composition](../../ForMathlib/Geometry/Manifold/Meromorphic/Composition.lean)、[Complex](../../ForMathlib/Geometry/Manifold/Meromorphic/Complex.lean) |
| 上半平面、`ofComplex` 与正行列式矩阵作用 | [UpperHalfPlane/Meromorphic](../../ForMathlib/Analysis/Complex/UpperHalfPlane/Meromorphic.lean) |

在上半平面上只使用这两个谓词时，可直接
`import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic`。
`UpperHalfPlane.mmeromorphic_iff` 和 `UpperHalfPlane.mmeromorphicNF_iff`
分别转到 `f ∘ ofComplex` 的一元条件。原先的上半平面专用谓词和两套坐标图定义已合并。
一般流形上的定义从 `XYin.ForMathlib.Geometry.Manifold.Meromorphic.Basic` 和
`XYin.ForMathlib.Geometry.Manifold.Meromorphic.NormalForm` 导入。
对 `hf : MMeromorphicNFOn 𝕜 f s`，`hf.neg`、`hf.const_smul c` 保留集合上的正规形。
当函数取值于 `𝕜` 时，还可使用 `hf.inv`、`hf.pow n` 和 `hf.zpow m`。

`mmeromorphic_iff_existsUnique_mmeromorphicNF` 说明，给定亚纯函数 `f`，
恰有一个正规代表 `g` 在 `codiscrete M` 下与 `f` 最终相等。
`toMMeromorphicNF 𝕜 f` 实现这一正规化，保留各点的阶，重复正规化不会改变结果。
见[正规化反例](../../../XYinTest/Meromorphic/NormalForm.lean)及[复合测试](../../../XYinTest/Meromorphic/Composition.lean)。

一元情形下，`MeromorphicNFAt.analyticAt_of_frequently_norm_le` 只需有一个常数
`C`，使得每个去心邻域内都有点 `z` 满足 `‖f z‖ ≤ C`，就能排除极点。
若已有整个去心邻域上的界，可直接用 `MeromorphicNFAt.analyticAt_of_eventually_norm_le`。
集合版本 `MeromorphicNFOn.analyticOnNhd_of_norm_le` 只要求集合无孤立点，并允许连续的变动上界。
对无孤立点的集合 `U`，`MeromorphicNFOn.eqOn_of_eventuallyEq_codiscreteWithin`
把 `codiscreteWithin U` 下的相等提升为 `U` 上逐点相等。这些结论都允许向量值函数。

在复曲线上，`comp_eventually_mdifferentiableAt` 只需内层映射在该点的某个邻域内复可微。
集合版本 `comp_contMDiffAt` 要求它在集合的每一点附近解析，并把源集合映入目标集合。
两个接口都支持普通亚纯性和正规形。已有全局假设时仍可使用 `comp_mdifferentiable` 和 `comp_contMDiff`。

## 函数域与其他研究方案

函数域和模函数的通用构造位于 ForMathlib。在使用固定版本的 mathlib 时，
`import XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.MeromorphicField` 提供 Cox 使用的函数域。
`import XYin.PhD.Meromorphic` 还提供[函数芽的除子与赋值](Germ/Divisor.lean)。
[Germ/Field](../../ForMathlib/Analysis/Meromorphic/Germ/Field.lean) 用 `codiscreteWithin` 下的最终相等构造等价类，
[Germ/NormalForm](../../ForMathlib/Analysis/Meromorphic/Germ/NormalForm.lean) 选出正规代表，
[上半平面函数域](../../ForMathlib/Analysis/Complex/UpperHalfPlane/MeromorphicField.lean) 提供 `UpperHalfPlane.MeromorphicField`。
`ModularFunction.toMeromorphicField` 由模函数的解析条件构造域元素。
[LevelOneField](../Cox/LevelOneField.lean) 的 `Cox.LevelOneField.ratFuncModularEquiv`
将 `RatFunc ℂ` 的自变量送到一级模函数域中的 $j$。

[一级模函数 j](../../ForMathlib/NumberTheory/ModularFunctions/JFunction/ModularFunction.lean) 可单独导入
`XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.ModularFunction`。
[同余子群接口](../../ForMathlib/NumberTheory/ModularFunctions/Congruence.lean) 也可单独使用。
[显式系数](../ModularFunctions/JFunction/Coefficients.lean)和[变换 j(Nτ)](../ModularFunctions/JFunction/LevelN.lean) 留在 PhD。

以下研究方案可以分别导入。比较入口为 [Meromorphic.Comparison](Comparison.lean)
和 [ModularFunctions.Comparison](../ModularFunctions/Comparison.lean)。

| 方向 | 保留的内容 |
| --- | --- |
| [局部解析分式](LocalFraction/Basic.lean) | `Meromorphy.LocalFraction.MMeromorphic I f` 支持更高维的复模型和标量值函数。[比较定理](Comparison/LocalFraction.lean)及[复 C¹ 情形](Comparison/RiemannSurface.lean)只将一维复模型上的标量分式条件与 `MMeromorphic ℂ` 等同，正规形还需限制点值。 |
| [从谓词构造函数域](Germ/PredicateField.lean) | 独立的等价类与正规代表构造，以及[局部代表的粘合](Germ/NormalGluing.lean)。正规代表唯一性复用 ForMathlib 的一元定理。 |
| [亚纯层](Sheaf/Reference) | [开集上的截面](Sheaf/OpenField.lean)、[与函数芽的比较](Comparison/GermSheaf.lean)及[模函数与层](../ModularFunctions/Comparison/Sheaf.lean)。 |
| 模函数的其他接口 | [显式尖点坐标](../ModularFunctions/CuspCoordinates)和[另一种打包方式](../ModularFunctions/BundledClass.lean)。 |

## 构建与测试

```sh
lake build XYin.ForMathlib XYin.PhD.Meromorphic XYin.PhD.ModularFunctions
lake build XYin.PhD.Meromorphic.Comparison XYin.PhD.ModularFunctions.Comparison XYinTest.Comparison
lake build XYin.PhD.Cox.Theorem11_1.Main
```

[研究笔记](ResearchNotes.md) 保留早期设计及验证记录。
[模曲线](../ModularCurves/README.md) 有独立的构建入口。
