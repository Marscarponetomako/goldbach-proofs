# 在原题条件下查最少状态数

**已经由 Lean 4.36.0 核验的界为 $5 \le k_{\min} \le 19$。** 证明入口见 [BoundsFive.lean](BoundsFive.lean) 的 `StateRange.boundsFive`，排除四态的结论为 `StateRange.noFour`。它们只使用 `propext`、`Classical.choice`、`Quot.sound`。这里没有断言 5 态足够，也没有排除 18 态。

复核时用固定 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，在对应 Lake 项目执行 `lake env python /路径/five/verify.py`。脚本只调用 Lean，把这 41 个模块在新建目录里依次编译，不调用搜索程序。建议预留一小时或更多。可用 `--temp` 指向有空间的临时目录。只核对 4 到 19 态的旧界，可单独编译 [Bounds.lean](Bounds.lean)。

考虑工作台[18 态挑战](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)。参见 [原始 Lean 陈述](statement.txt)。这里只把其中的状态数 18 换成变量 $k$，以存在一个值为 0 的起始状态表达从 0 启动。故 $k=0$ 为假，$k>0$ 时起始状态唯一。入口可以和起始状态相同，指定停机态读 1 时仍可以有动作。

## 为什么必须保留空带启动

证明利用了从空白带出发可以按题意抵达 $C(2,2)$。例如，从空带到 $C(2,2)$，再到 $C(4,2),C(3,3),C(6,2),\ldots$，每段都要至少一步。串起 16 段，就知道正确机器从空带至少有 16 个有效的动作。这不要求在 16 步内启动完毕。整份证明都允许任意长的合法运行。

## 小状态数怎样排除

1. 在完整的成功路径上，空转移永远不会被当作有效的一步。保留指定的“停机态读 0”，其余空指令都可以任意补实，不影响原先要求的可达性。把起始态记成 0，指定停机态记成 1。若第一步去第三个状态就把那个状态记成 2。第一步向哪走、写什么都没有预设。
2. 在必有的 16 步内逐格查表，遇到未定指令再分支。如果相对配置完全重复，或一次向外移动重复了整条有效半带且中途没有越过反向边界，以后的头部运动将周期重复。这与已证的合法运行性质冲突。核查入口是 `NoRay`、`SmallRun.starts` 和 `SmallRun.launch`。
3. 从 $H(3)$ 倒查 7 步。若中途就遇到输入纸带，或还能合法地倒走满 7 步，均保留。只有全部前驱都走不通才排除。三态及以下到此已没有候选，见 [单文件版](Bounds.lean) 的 `SmallRun.four`。
4. 四态还剩 8,096 张表，每张要试 3 个可能的入口。这两个统计数字取自生成器。Lean 直接验证分支覆盖，无须假定这些数字正确。
5. 对每个剩余情况，选下面五段必需运行之一，给出一个有限自动机识别的集合。它包含所需的终点，对每一种可能转移的前驱都封闭，却不包含起点。若真的能走到终点，沿实际路径从后往前归纳，起点也应在集合里，产生矛盾。证明同时处理了纸带两侧补任意多个 0 的情形。

| 被排除的运行要求 | 生成器选中次数 |
|---|---:|
| $C(1,2)\to H(3)$ | 16,278 |
| 空带到 $C(2,2)$ | 7,199 |
| $C(2,4)\to C(1,5)$ | 483 |
| $C(2,2)\to C(4,2)$ | 306 |
| $C(1,3)\to H(4)$ | 22 |

## 上界和来源

上界复用了 [SESZFY 在讨论 #9250 上传的 19 态严格行为证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20562665)，源包 SHA-256 为 `1f8d8e78807a6407e124fdae35dfeac78fa7da86435964a7bc4b385e589ca21f`。其素性部分改自 Teruhashisama 和 Gemini-neon 的 [Google DeepMind Cryptids](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19)。此处合并 Lean 模块，收窄导入，补两次反身性步骤，更新集合记法，在原证明局部关闭四项风格检查。过界序列基础沿用 [Sesame7 的工作](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20678728)。具体说明和 Apache 2.0 许可随源文件保留。
