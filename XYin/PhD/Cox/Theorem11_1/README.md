# Cox 定理 11.1

[Main.lean](Main.lean) 是两个主定理的入口。单独检查它时，在仓库根目录运行
`lake build XYin.PhD.Cox.Theorem11_1.Main`。要一并检查
[局部根式生成元](ClassField/Local/RadicalGenerator.lean)，可使用汇总入口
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

## 前置结果

| 主题 | 从这里读起 |
| --- | --- |
| 二次序与理想 | [Orders/Basic](Orders/Basic.lean)、[Orders/Forms](Orders/Forms.lean)、[Orders/Classes](Orders/Classes.lean) |
| 类域论与 Artin 映射 | [ClassField/Defs](ClassField/Defs.lean)、[ClassField](ClassField.lean)、[ClassField/Artin](ClassField/Artin) |
| Chebotarev 密度与分裂素数 | [Chebotarev](Chebotarev.lean)、[Splitting](Splitting.lean) |
| 环类域的共轭与分裂 | [RingClassField/Conjugation](RingClassField/Conjugation.lean)、[RingClassField/Splitting](RingClassField/Splitting.lean) |
| 剩余域与模方程的约化 | [Residue](Residue.lean)、[Reduction](Reduction.lean) |
| 模函数域与模多项式 | [Section11BC](../Section11BC.lean)、[ModularFunctionField](../ModularFunctionField.lean) |

旧的扁平文件名已按主题分层。例如，`ClassFieldLocalArtinMap` 对应
[ClassField/Local/ArtinMap](ClassField/Local/ArtinMap.lean)，`ChebotarevDensity`
对应 [Chebotarev/Density](Chebotarev/Density.lean)。Lean 定理名称保留不变。
