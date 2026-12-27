# 哥德巴赫机的两条轨迹和一条补表限制

对应 [18 态挑战](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge) 与[公开讨论 #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)。四张部分表的具体约束见 `PulseBarrier.lean` 的 `mirror0` 至 `mirror3`。这项工作没有解决一般的 18 态问题。

## 从头重放

使用 Lean `leanprover/lean4:v4.36.0`（提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将下列两个 Lean 文件复制到已装好该版本 Mathlib 的 Lake 项目根目录，在该目录执行以下命令。第二个文件导入第一个文件。

~~~sh
lake env lean -j 1 -DElab.async=false -DwarningAsError=true -s65536 -o PulseBarrier.olean PulseBarrier.lean
lake env sh -c 'LEAN_PATH=".:${LEAN_PATH}" lean -j 1 -DElab.async=false -DwarningAsError=true -s65536 Boot18M.lean'
~~~

Windows PowerShell 可在同一目录运行以下命令。

~~~powershell
$env:LEAN_PATH = ".;" + $env:LEAN_PATH
lake env lean -j 1 -DElab.async=false -DwarningAsError=true -s65536 -o PulseBarrier.olean PulseBarrier.lean
lake env lean -j 1 -DElab.async=false -DwarningAsError=true -s65536 Boot18M.lean
~~~

从本目录执行 `python -B replay.py`，使用 Python 3.10 或更新版本，不要开启优化选项。它直接解析 Lean 里的五张表，另用绝对坐标和有限集合逐步重算。无需任何第三方 Python 包或网络服务。

## 结论范围

* `statement.txt` 保留题面快照，SHA-256 为 `cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c`。其中 `pairRules`、单位输出和输出停机条件在 Lean 中合称 `Laws`。本判据甚至不需要题面中的启动条件和入口与停态不同的条件。
* `PulseBarrier.lean` 的 `ordered_steps` 说明一条最终必须停机且依次通过两个输入的确定性轨迹，不能在错误的时间次序上产生完全相同的下一步。对每张部分表，`traces` 用内核算出 327 步和 372 步的前缀。`forbid_common_action` 证明 O0 若写 1 并左移到 u，就不能把 u0 和 P1 设成同一动作。部分表中的 `none` 不限制补法，完整机器的 `none` 表示没有下一步。
* `Boot18M.lean` 给出另一张表。该表用 K 启动，按需可整体置换标签。它扩充了 `mirror0`，但 O0 为 0RJ。Lean 核验其 23 步启动和反例，证明从 C(2,2) 不可能到达 C(4,2)。不能将这张表用于整题提交。
* `checkboot.py` 中 `LC=322` 和 `RC=126` 仅指 p、q 在 2 至 24 闭区间的移位复核。`DP=81` 统计的是双素数输入出现预期的**错误中间带**的次数，不能计为成功。该脚本还单独检查 23 个单位输入。脚本中的这些批量测试没有在 Lean 中证明为全称命题。

## 背景

判素与回写参考 Teruhashisama 与 Gemini-neon 的 [Goldbach19](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19)、STARDUSTLC666 的 [Fresh12Clean](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20415064) 及 [Sesame7 的双分支控制器](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445)。这里的检查只依赖列出的 Lean 文件和 Mathlib，不以外部构造的正确性为前提。
