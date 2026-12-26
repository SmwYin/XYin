# 亚纯性与亚纯函数域

Cox 主线使用 `import XYin.PhD.Meromorphic` 所汇总的两部分。对模函数的具体要求
见 [ModularFunctions/Basic.lean](../ModularFunctions/Basic.lean)。

1. [Charts/Basic.lean](Charts/Basic.lean) 用 `extChartAt` 定义作用于原函数的
   `MMeromorphic` 和 `MMeromorphicNF`。[Charts/UpperHalfPlane.lean](Charts/UpperHalfPlane.lean)
   把它们与上半平面上的一元条件联系起来。`ModularFunction Γ` 要求正规形
   `MMeromorphicNF`、权零 slash 不变性和每个尖点处的指数增长条件。
2. [Germ/Field.lean](Germ/Field.lean) 按 `codiscreteWithin` 下的最终相等来构造亚纯函数域。
   [Germ/NormalForm.lean](Germ/NormalForm.lean) 给出正规代表，
   [Germ/UpperHalfPlane.lean](Germ/UpperHalfPlane.lean) 给出 `UpperHalfPlane.MeromorphicField`。
   `ModularFunction.toMeromorphicField` 将模函数送入这个域。极点相消时，代表元的逐点运算
   可能需要重新正规化。模函数的域结构见 [Algebra.lean](../ModularFunctions/Algebra.lean)。

[模函数域定理](../Cox/ModularFunctionField.lean) 沿用上述定义。
[LevelOneField.lean](../Cox/LevelOneField.lean) 中的 `Cox.LevelOneField.ratFuncModularEquiv`
给出从 `RatFunc ℂ` 到一级模函数域的代数等价，把自变量送到 j。
这两处都可以独立于模曲线的几何构造使用。

## 其他实现与比较

同一个问题的不同实现放在所属数学主题下。只在比较两种实现时导入对应的
`Comparison` 文件。下列路径均相对于本目录。

| 内容 | 入口 | 用途 |
| --- | --- | --- |
| 上半平面 | [UpperHalfPlane/Basic](UpperHalfPlane/Basic.lean) | 只在 ℍ 上定义亚纯性 |
| 普通坐标图 | [Charts/Preferred](Charts/Preferred.lean) | 使用 `chartAt`，也支持向量值函数 |
| 局部解析分式 | [LocalFraction/Basic](LocalFraction/Basic.lean) | 用局部的分子、分母及稠密非零条件描述标量函数 |
| 从谓词构造的域 | [Germ/PredicateField](Germ/PredicateField.lean) | 独立构造等价类与正规代表，另有 [粘合](Germ/NormalGluing.lean) 与 [有界性](Germ/BoundedNormalForm.lean) |
| 亚纯层 | [Sheaf/Reference](Sheaf/Reference)、[Sheaf/OpenField](Sheaf/OpenField.lean) | 局部化、层化及开集上的截面 |
| 比较定理 | [Comparison](Comparison.lean) | 坐标图、局部分式、一维复流形、函数芽与层截面之间的联系 |

[ExtendedCharts](Comparison/ExtendedCharts.lean) 比较两种坐标图下的原始亚纯谓词。
[ChartsLocalFraction](Comparison/ChartsLocalFraction.lean) 和
[RiemannSurface](Comparison/RiemannSurface.lean) 说明一维情形下的等价条件。
[GermSheaf](Comparison/GermSheaf.lean) 比较复开集上的函数芽与层截面。
各比较定理保留自己的假设。

## 构建与测试

```sh
lake build XYin.PhD.Meromorphic
lake build XYin.PhD.Meromorphic.Comparison
lake build XYin.PhD.ModularFunctions.Comparison
lake build XYinTest.Comparison
```

显式尖点坐标和另一种打包接口分别在
[CuspCoordinates](../ModularFunctions/CuspCoordinates) 和
[BundledClass.lean](../ModularFunctions/BundledClass.lean)。
[XYinTest](../../../XYinTest) 保存例子、反例和接口检查。

## Lean 名称

其他亚纯性实现和比较定理共用 `Meromorphy` 命名空间。下表列出常用入口。
旧的 `MMeromorphicTest` 和 `MMeromorphicExperiment` 名称通过原模块中的
`export` 继续可用。一级模函数域的旧名称使用带弃用提示的别名。

| 内容 | 新代码使用的名称 |
| --- | --- |
| 上半平面上的一元条件 | `Meromorphy.UpperHalfPlane.Meromorphic` |
| 普通坐标图与局部分式 | `Meromorphy.PreferredCharts.MMeromorphic`、`Meromorphy.LocalFraction.MMeromorphic` |
| 函数芽及其与层截面的比较 | `Meromorphy.MeromorphicGerms`、`Meromorphy.SheafLocalBridge` |
| 尖点坐标与层上的模函数 | `Meromorphy.CuspCoordinates`、`Meromorphy.ModularSheaf` |

[研究笔记](ResearchNotes.md) 记录不同方案的出发点、证明范围和早期验证结果。
模曲线的几何部分见 [ModularCurves](../ModularCurves/README.md)。
