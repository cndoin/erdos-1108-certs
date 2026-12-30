# 第 1108 题的平方分支复核包

**[最大下标无上界的两项分类](unbounded_last.md)** 综合了有限筛与新的 Lean 证明。至多四项且至多一个下标超过一亿，平方和恰有 10 个。项数不限且至多一个下标超过 32，平方和恰有 15 个。

以下保留[原有有限分类](classification.md)与计算说明。 对至少一项、至多四项且最大下标不超过一亿的平方和，恰有 10 个解，含平凡解 1。以下按部分分支说明。 对 $N=10^8$，这份计算给出以下结果。前两行的最小下标是 1。

|条件|全部解，列出下标|
|---|---|
|恰三项，最大下标 $\le N$，含 1|$(1,2,3),(1,5,6)$|
|恰四项，最大下标 $\le N$，含 1，第二下标 $\le10^8$|$(1,2,3,6),(1,4,8,9)$|
|恰四项，最小下标为 4，最大下标 $\le N$|无|
|项数不限，最大下标 $\le N$，至多一个下标大于 32|恰好 15 个，均在 15 以内，见 proof.md|

[三项与四项论证](four_terms.md) 给出更强的分支结论，包括很多无需限制末项的情况。[前缀与后缀论证](proof.md) 给出不限制后缀项数的模约束。这是独立于项目目录的计算草稿，未作 Lean 形式化，未核实发表优先权。以上四行均未调用任何最新预印本的高度不等式。

## 独立复核

[最小下标筛查](square_minimum.md) 单独验证了一亿范围内的平方最小下标。第一轮留下 540 个，逐个分析后只有 1 和 4 能取到。[四项扩展](classification.md) 已检查 400 个分段。下方保留早期百万范围和归档对照，便于交叉验证。[十亿复核](square_minimum.md#extension-to-one-billion)也只留下 1 和 4。结合[大下标证明](../../docs/FOUR_TERM_PRIME_PRODUCT.md)，至多四项时，这个最小下标结论对所有正下标成立。

## 复现顺序

本地实测使用 64 位 Python 3.14、NumPy 2.4.6、Numba 0.68.1。顺序运行即可，较大的程序会临时占用约 1.6 GB 内存。所有输入常量在脚本内。随包文本是本轮输出，脚本默认只写到标准输出。所有计算脚本重跑后还须比较输出与归档。最后一条只核对随附记录的见证计数、极值点与小解。

~~~powershell
python -B verify.py
python -B reverse.py
python -B four_square.py
python -B four_large.py
python -B more_shifts.py
python -B one_million.py
python -B square_minimum.py
python -B check_minimum.py
python -B one_large.py > fresh.csv
python -B check_bands.py fresh.csv
python -B summary_check.py
~~~

verify.py 对应 replay.txt，其余脚本对应同名 txt。one_small.txt 是[主仓库原脚本](https://github.com/cndoin/erdos-1108-certs/blob/f86a12d504aca8f85a766b6245bc1c3ac54d57f5/experiments/four_term_one_square_sieve.py)的独立小范围对照。每个版本由 Git 提交标识，脚本可直接重算。

## 下一步

三项平方分支仍需处理第二下标超过一亿且最小下标是 1 的情形。[局部可解性](../../docs/LOCAL_ADMISSIBILITY.md) 讨论了只做同余检查时留下的候选。
