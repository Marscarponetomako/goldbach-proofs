# 哥德巴赫图灵机的状态数与过界记录

这里保存[工作台 18 态行为题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)的阶段研究附件。它们没有给出 18 态机器，也没有排除所有 18 态机器。没有提交整题验收，没有官方 CI 裁决。

## 如何复核

| 问题 | 结论 | 入口 |
|---|---|---|
| 最少要几个状态 | 本地 Lean 证明 $5 \le k_{\min}\le19$ | [five/BoundsFive.lean](five/BoundsFive.lean) 和 [41 个模块的复编方法](five/README.md) |
| 过界信息能否直接计作控制状态 | 同一必停运行中，同一分界线可出现任意长的共同历史和不同后继，相关矩阵阶数无统一上界 | [crossing](crossing/README.md) |
| 能否只用一个右移到达状态 | $C(2,8)$ 与 $C(3,8)$ 至少一次运行必须用到两个 | [east](east/README.md) |
| 允许信任 C 搜索和 Python 复核时 | 至多 6 态的枚举排除，给出程序下界 7 | [six](six/README.md) |
| 在 Sesame7 的 17 态成对更新表上新增 1 行 | 保持原入口至少改 4 格，入口任选至少改 3 格 | [extension17](extension17/README.md) |
| 在另一张提前一个余数的表里只保留两个工作态 | 固定 D0 的 17 态补表排除 | [early17](early17/README.md) |

[原始题面](five/statement.txt)的 UTF-8 SHA-256 是 `cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c`。工具链为 Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。三个目录是分开核验的研究文件，共用的辅助定义可重名，不要合并导入。用已锁定版本的 Mathlib 工程、把下列路径换成实际绝对路径后即可复核。

```sh
lake env python /path/to/tm18-evidence/five/verify.py
lake env lean -s65536 -t1 -DElab.async=false -DwarningAsError=true /path/to/tm18-evidence/crossing/CrossRay.lean
lake env lean -s65536 -t1 -DElab.async=false -DwarningAsError=true /path/to/tm18-evidence/east/EastBound.lean
```

每份程序检查的目录中都有独立的说明。对保留证书进行重放和重新运行整棵搜索树是两项不同的工作。`.xz` 内为压缩证书和分片数据。导出的校验文件记录了本地结果，不能代替独立验证。

## 归属

上界复用了 [SESZFY 的 19 态证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20562665)，判素工作源自 Teruhashisama、Gemini-neon 及 [Google DeepMind Cryptids](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19)。过界基础来自 [Sesame7](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20678728)，复用和调整见各文件的说明，原许可随附。两项受限枚举对应 Sesame7 的[成对更新表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445)及[提前一个余数的表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20769045)，两者均承接 STARDUSTLC666 的工作。整理与计算使用 OpenAI Codex。
