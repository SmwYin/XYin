# 模曲线

本目录有独立的构建入口。模曲线可引用 Cox 的模函数域与模多项式定理。
Cox 与默认测试均不导入这里的几何构造。

## XYin 环境

在仓库根目录运行以下命令。

```sh
lake build XYin.PhD.ModularCurves
```

| 目录 | 内容 |
| --- | --- |
| [LevelOne](LevelOne) | 一级轨道商、拓扑、仿射坐标和函数域比较 |
| [ProjectiveLine](ProjectiveLine) | 射影直线的标准开集、坐标环、函数域和 properness |
| [ModularPolynomialCurve](ModularPolynomialCurve/README.md) | 模多项式定义的平面模型、复点、轨道映射与函数域 |

[一级模函数域的代数等价](../Cox/LevelOneField.lean) 只依赖 Cox 的函数域定理。
从射影直线的函数域到模函数域的比较见 [ProjectiveLine/Field.lean](ProjectiveLine/Field.lean)。

## 独立 AINTLIB 环境

[桥接文件](ModularPolynomialCurve/AINTLIBDrafts) 使用不同版本的 Lean 和 mathlib。
[验证脚本](ModularPolynomialCurve/RunAINTLIBBridge.py) 会检查版本，再将源码复制到
指定的独立工作树中构建。版本和调用方式见[验证记录](ModularPolynomialCurve/README.md#验证记录)。

[源码核查](AINTLIBSourceAudit.md) 和[阶段记录](SessionResult.md) 保留了此前研究的上下文。
平面模型与实际模曲线之间仍需证明的几何结论见[比较缺口](ModularPolynomialCurve/YZeroCoarseComparisonGaps.md)。
