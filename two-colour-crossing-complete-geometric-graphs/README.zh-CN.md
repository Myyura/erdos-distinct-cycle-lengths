# 完整几何图边二染色交叉最小化的 NP 困难性

**Myyura** · **The Kai Project** · [English](README.md)

本仓库整理固定完整几何图边二染色交叉最小化问题阈值判定版本的 NP 完全性证明、Lean 证明及可复现的有限诊断计算。

输入是二进制编码的互异有理点，无三点共线，并给定整数阈值。固定直线完整图的每条边都可以自由选择两种颜色之一；目标计数为同色且严格内部交叉的无序边对数。整数坐标限制下结论仍成立，精确最小化问题为 NP-hard。

**项目地址：** [原仓库公开版本](https://github.com/Myyura/two-colour-crossing-complete-geometric-graphs/tree/2da1ac3274b51c0df282a9ff52e5833f480e66ef) · [CI 运行记录](https://github.com/Myyura/math/actions/workflows/two-colour-verify.yml)。下文核验记录来自原仓库的公开版本；当前 CI 结果见上述链接。

## 阅读入口

| 文件 | 内容 |
|---|---|
| [论文](paper/manuscript.pdf) · [LaTeX 源码](paper/tex/main.tex) | 完整数学证明与参考文献。 |
| [定理与范围](docs/theorem.md) | 精确输入、量词、规约及外部定理。 |
| [证明导读](docs/proof-guide.md) | 论证结构与 Lean 模块对应。 |
| [有效规约](docs/effective-reduction.md) | 确定性构造、位复杂度与可计算阈值。 |
| [形式化范围](docs/formalization.md) · [Lean 复现说明](lean/README.md) | 最终声明、验证入口及信任边界。 |
| [核验摘要](verification/audit/README.md) · [来源说明](docs/provenance.md) | 实际检查范围及论文与形式化的关系。 |
| [有限诊断计算](verification/README.md) | 精确有限检查及其适用范围。 |

规约只输出一个完整图实例，计入所有补全边和跨类费用。最终形式化采用保守局部界 `2SW^4` 和严格间隔 `4(E_- + E_+) < Δ`。

## Lean 实际证明的内容

原定理 `Q4.Candidate.ConstructedReduction.constructed_maxcut_instance`
证明完整图全部边自由染色的目标实例及双向阈值等价。本次复杂性增补的资源主声明为

```text
Q4.Candidate.BitReduction.integer_reduction_polynomial
```

增补把构造接到具体二进制算术与列表算法，覆盖各阶段 raw 中间位宽、全程序运行时间与
输出总位数、实际整数阈值、清分母算法，以及具有多项式证书长度和执行界的有限操作验证器。
原有 127 个数学证明模块和论文在这次增补中均未修改。

外部证书仍为 `∀ m, ConvexOptimum m (knownZ m)`，由已知完全图双页最优值定理提供；
源困难性来自带排列表示的 permutation-graph MaxCut。两项结果均在
[定理说明](docs/theorem.md#the-two-external-results)中精确引用。

已保存的本地核验使用 **Lean 4.34.1** 和锁定依赖，构建并逐文件重核了
**229 份 Lean 源码**；**1740 次公理查询覆盖 1726 个不同声明**，
依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。
这些是源码与选定查询的核验数量，不表示逐条语义审计了每个声明。
详见[机器可读记录](lean/verification-summary.json)。

资源定理采用明确的 Boolean-word/list 成本模型。规约输入是经过验证的非空排列表和
任意有符号阈值，目标验证器则覆盖任意词输入。通用图灵机或寄存器机的编译，以及任意
扁平二进制串的解析，仍在形式化接口之外；这里没有声称已给出某标准机器 NP 类的成员
定理。[形式化说明](docs/formalization.md)列出精确声明与边界；未参与实现的独立子代理
已在该范围内[完成复审并给出 PASS](verification/audit/new-manuscript-review.md#complexity-extension-review-26-october-2026)。
核验信任 Lean 内核、
运行时和锁定依赖的构建产物，没有从源码重建全部 mathlib。

## 目录结构

论文和 LaTeX 源码在 `paper/`，Lean 工程在 `lean/`，有限计算、核验记录和打包工具在 `verification/`，数学说明在 `docs/`。

## 复现与打包

从 math 仓库根目录执行 `cd two-colour-crossing-complete-geometric-graphs`，再用 Python 3.10 或更新版本运行以下命令。

```bash
python3 verification/tools/repository.py check
python3 verification/run_checks.py
python3 lean/verify.py
```

第一条命令检查公开包与清单。有限诊断计算只使用 Python 标准库。Lean 核验还需要 elan、锁定工具链和依赖，初始化方法见 [Lean 说明](lean/README.md)。新运行的结果写入 `lean/build/verification/`，原仓库发布的核验摘要保存在 `lean/verification-summary.json`。

维护者重建论文应在 Git checkout 中先运行：

```bash
python3 verification/tools/build_paper.py
```

这需要支持的 LaTeX 引擎：`latexmk`、`pdflatex` 或 `tectonic`。检查重新生成的[论文 PDF](paper/manuscript.pdf)后，再有意更新发行记录：

```bash
python3 verification/tools/repository.py refresh
python3 verification/tools/repository.py export
```

重建可能改变 PDF 元数据及其哈希。`refresh` 会重新记录已检查的公开文件，并且要求 Git checkout；它不是原发行包复验的一部分。导出命令验证文件清单和编译绑定后，在 `.local/build/releases/` 下生成 `github.zip` 与 `public-source.tar.gz`，不会上传或投稿。

可选的本地投稿版本可以使用被忽略的 `.local/arxiv/metadata.json` 中的独立元数据。运行 `python3 verification/tools/build_paper.py --edition arxiv` 后，该版本的源码、PDF 和投稿压缩包都保存在被忽略的 `.local/arxiv/` 目录，不进入公开导出包。

[CI 配置](https://github.com/Myyura/math/actions/workflows/two-colour-verify.yml)在一个 job 中运行公开包检查和有限计算，在另一个 job 中通过[官方 Lean Action](https://github.com/leanprover/lean-action)准备环境并运行本仓库的完整验证器。它使用官方 mathlib 缓存，禁用 GitHub 工程缓存复用。最新结果见 [GitHub Actions](https://github.com/Myyura/math/actions/workflows/two-colour-verify.yml)；上文的完整核验记录随原仓库发布。

## 署名与许可

作者为 **Myyura**，单位为 **The Kai Project**，引用元数据见 [CITATION.cff](CITATION.cff)。代码，包括 Lean 工程和验证脚本，使用 **Apache-2.0**；论文及配套论文说明使用 **CC BY 4.0**。具体范围和完整条款见[许可说明](LICENSE)。

本工作使用 AI 辅助，并包含分开的 LLM 审阅会话。这些审阅不是外部人类同行评审；有限计算通过也不替代全称数学证明或准确的形式化范围说明。
