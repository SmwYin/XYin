# Cox 定理 11.1

[Main.lean](Main.lean) 是两个主定理的入口。单独检查它时，在仓库根目录运行
`lake build XYin.PhD.Cox.Theorem11_1.Main`。要一并检查
[局部根式生成元](ClassField/Local/RadicalGenerator.lean) 和
[二次序兼容入口](Orders/Basic.lean)，可使用汇总入口
`lake build XYin.PhD.Cox.Theorem11_1`。

## 两个主定理

- `Cox.theorem_11_1_i` 证明理想的 j 值是代数整数。
  [SingularModulusBridge](SingularModulusBridge.lean) 把理想的 j 值识别为奇异模数，
  随后应用 [SingularModuli](../SingularModuli.lean) 中的整性定理。
- `Cox.theorem_11_1_ii` 证明在虚二次域上添加这个 j 值得到相应的环类域。
  在 [Main](Main.lean) 中查找 `generatedField_le_ringClassField` 和
  `ringClassField_le_generatedField` 可分别查看两个方向的包含关系。

书中利用非平方范数的另一条整性证明保留在 [Integrality](Integrality.lean)。
这个文件集中保存原有的 11 个待证声明，单独运行
`lake build XYin.PhD.Cox.Theorem11_1.Integrality` 即可检查。
它不在 `Main` 的导入链上。

## 二次序和理想

[Orders/Basic](Orders/Basic.lean) 保留原有的完整导入接口。写新证明时可以按下表
直接导入所需的模块。例如，类域论的 [Defs](ClassField/Defs.lean) 只从二次序部分
导入 `Orders.Conductor`，因此修改 j 函数不会触发这条依赖链的重新编译。

| 主题 | 入口 |
| --- | --- |
| 二次序、分式理想与理想类 | [Proper](Orders/Proper.lean) 用乘子环定义 `IsProper`，证明它等价于可逆性，并定义 `idealClass` |
| 虚二次域的整数基与判别式 | [Quadratic](Orders/Quadratic.lean) |
| 导子与极大序 | [Conductor](Orders/Conductor.lean)、[Extension](Orders/Extension.lean) |
| 理想范数、本原理想与循环商 | [Norm](Orders/Norm.lean)、[PrimitiveIdeal](Orders/PrimitiveIdeal.lean) |
| 二次型和理想类群 | [Forms](Orders/Forms.lean)、[Classes](Orders/Classes.lean) |
| 复格和 j 不变量 | [Lattice](Orders/Lattice.lean) 选取周期对，[IdealJ](Orders/IdealJ.lean) 证明 `idealJ_eq_iff_idealClass_eq` 并构造循环子格 |

## 类域论与解析数论

- [Chebotarev/Artin](Chebotarev/Artin.lean) 在 `artinLSeries_one_ne_zero` 的分圆扩张假设下，
  证明非平凡特征标的 Artin L 函数在 1 处非零。
  [Characters](Chebotarev/Artin/Characters.lean) 定义理想上的特征标及其 Dirichlet 级数。
  [AnalyticContinuation](Chebotarev/Artin/AnalyticContinuation.lean) 和
  [Factorization](Chebotarev/Artin/Factorization.lean) 分别处理解析延拓和 Dedekind ζ 函数的分解。
- [ClassField/Construction](ClassField/Construction.lean) 由
  [NormRay](ClassField/Construction/NormRay.lean) 中的范数判据和
  [AuxiliaryFamily](ClassField/Construction/AuxiliaryFamily.lean) 中的辅助域族证明互反律。
- [ClassField/Descent](ClassField/Descent.lean) 处理循环扩张上的类域下降。
  只需沿相容的域同构搬运理想、同余子群和 Artin 核时，可单独导入
  [SemilinearTransport](ClassField/Descent/SemilinearTransport.lean)。

## 其他前置结果

| 主题 | 从这里读起 |
| --- | --- |
| 类域论与 Artin 映射 | [ClassField/Defs](ClassField/Defs.lean)、[ClassField](ClassField.lean)、[ClassField/Artin](ClassField/Artin) |
| Chebotarev 密度与分裂素数 | [Chebotarev](Chebotarev.lean)、[Splitting](Splitting.lean) |
| 环类域的共轭与分裂 | [RingClassField/Conjugation](RingClassField/Conjugation.lean)、[RingClassField/Splitting](RingClassField/Splitting.lean) |
| 剩余域与模方程的约化 | [Residue](Residue.lean)、[Reduction](Reduction.lean) |
| 模函数域与模多项式 | [Section11BC](../Section11BC.lean)、[ModularFunctionField](../ModularFunctionField.lean) |

旧的扁平文件名已按主题分层。例如，`ClassFieldLocalArtinMap` 对应
[ClassField/Local/ArtinMap](ClassField/Local/ArtinMap.lean)，`ChebotarevDensity`
对应 [Chebotarev/Density](Chebotarev/Density.lean)。Lean 定理名称保留不变。
