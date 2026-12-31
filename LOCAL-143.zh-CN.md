# Erdős #1108 本地运行指南

目标是检查 $S=14!+17!+24!+143!$ 的计算证书。**143 仍未排除。**
第一次运行建议在 Windows 双击仓库根目录的 `run143.cmd`。只需 64 位 Python 3.11 或更高版本，无需安装第三方 Python 包、Lean 或编译器。

| 想做的事 | 在仓库根目录运行 | 运行环境 |
| --- | --- | --- |
| 核验归档、导出原始 50 组结构 | `py -3 -X utf8 run143.py check` | Windows |
| 增加独立整数核算、局部直接乘法、联合不等式和反例测试 | `py -3 -X utf8 run143.py audit` | Windows |
| 核对已有的 13 份原始输出 | `py -3 -X utf8 run143.py raw --input "D:\raw143"` | Windows |
| 编译两个 C++ 程序，先跑小规模对照 | `python3 run143.py smoke` | WSL2 或 Linux |
| 只复算原始阶乘到 27H | `python3 run143.py replay27` | WSL2 或 Linux |
| 沿用 27H 归档，复算六段乘积并重建 30H | `python3 run143.py replay30` | WSL2 或 Linux |
| 从原始长计算到六段重建，依次完成 | `python3 run143.py replay` | WSL2 或 Linux |

前三个模式在 Linux 下也可用，把 `py -3` 换成 `python3`。双击入口固定运行 `check`。
这些模式复核已发表在本分支的结果，不延长搜索区间。长任务会占用较多 CPU 和内存，只有显式选择最后三种模式才会启动。

[立方剩余筛](experiments/min14_cubetail143.md) 已完成 17,653 个分块。`check` 会核对归档和结构表。`replay` 与 `raw` 只针对阶乘计算复算或比对原始文件。要重新运行立方剩余筛，请按[单独复算说明](experiments/min14_cubetail143.md#verification) 执行。

## 1. 获取研究分支

可以[下载研究分支 ZIP](https://github.com/cndoin/erdos-1108-certs/archive/refs/heads/research/min14-valuation-certificates.zip) 并完整解压，也可以在 PowerShell 或 Linux 终端克隆到新目录。

```sh
git clone --single-branch --branch research/min14-valuation-certificates https://github.com/cndoin/erdos-1108-certs.git erdos-1108-min14
cd erdos-1108-min14
git log -1 --oneline
```

如果已有旧版本并想保留本地修改，可以在原仓库里执行以下命令，另建一个只用于复核的工作目录。选用尚不存在的目录名。以下命令不切换原目录分支。

```sh
git fetch origin research/min14-valuation-certificates
git worktree add --detach ../erdos-1108-local143 FETCH_HEAD
cd ../erdos-1108-local143
```

## 2. 查看本次结果

每次运行都在 `repro/min14-143/` 下新建独立目录，终端第一行 `Output:` 给出完整路径。结果由 Git 忽略，脚本不会提交、上传或改写 `experiments/` 中的证书。

- `summary.json` 记录模式、UTC 时间、Python 版本、结果状态和校验摘要。在 Git 工作区还记录当前提交号。只有 `status` 为 `passed` 且退出码为 0 才表示本次检查成功。
- `run.log` 记录各阶段的输出和报错。`running` 也可能表示上次被强制中止，不能单独证明程序还在运行。
- `canonical50.csv` 可用 Excel 打开。它按原始 50 个互素 $A^2B^3$ 结构列出全局判定和未排除的素数排列。`(2,3,10)` 是三个指数。排列 `283` 表示按素数递增时的指数依次为 2、8、3。

默认检查的成功提示如下。

```text
PASS check | d=143 OPEN | 24/50 canonical lists, 144 orders | 46 lists, 285 orders overall
```

`PASS` 仅说明所选检查通过。原始 50 组中已排除 26 组，余 24 组、144 个排列。全部家族共余 46 组、285 个排列。[平方自由部分的新下界](experiments/min14_square4731.md) 排除 14 个排列，含原始 50 组中的 8 个。[最新结构表](experiments/min14_square4731_orders.csv) 已排除原始 50 组之外的 22225、2245、256。需分别复算[平方剩余筛](experiments/min14_square4731.md#replay)、[五次剩余筛](experiments/min14_odd143.md#replay)和[立方剩余筛](experiments/min14_fourcube143.md#replay)。[条件表](experiments/min14_six143_orders.csv) 的 `S4_narrow` 栏另有比值假设，不能据此缩减全局范围。`audit` 中出现的 `v_p(S) = 1` 对照例属于 **142**。

## 3. 在 Windows 上准备长计算

若尚未安装 WSL，可按 [Microsoft 安装指南](https://learn.microsoft.com/zh-cn/windows/wsl/install) 在管理员 PowerShell 执行 `wsl --install`，按提示重启并完成 Ubuntu 初始化。已有 64 位 Linux 环境可以直接使用。

在 **Ubuntu 终端** 安装依赖，确认 Python 至少为 3.11。

```sh
sudo apt-get update
sudo apt-get install -y git python3 g++ libgmp-dev
python3 --version
```

建议在 Ubuntu 的主目录按第 1 节克隆项目。进入含有 `run143.py` 的仓库根目录，先运行以下两项。

```sh
python3 run143.py check
python3 run143.py smoke
```

小规模对照通过后，如需独立复算 30H 的阶乘记录，执行下面这一条即可。保持终端开启。无需再分别启动 `replay27` 和 `replay30`。

```sh
python3 run143.py replay
```

脚本串行运行，先执行原程序的 `--long`，再按证书顺序计算六段。编译需要 64 位 Linux 的 `unsigned long` 和 64 位 GMP limb。无需 CUDA。较长时间没有新行可能是程序尚未抵达下一个输出点。

### 中断、重复启动和恢复

- 同一工作目录只允许一个 C++ 复算进程组。`replay.lock` 文件可长期存在，锁随持有它的进程退出而释放。不要删除锁文件来启动第二份任务。不同克隆不共享锁和缓存。
- 每个长任务按行落盘，逐行与归档核对。只有全部字节匹配且进程正常退出，才会写入 `repro/min14-143/completed/` 下按 C++ 源码摘要区分的缓存。
- 中断后在同一目录重跑同一命令。`REUSED` 表示完整阶段已经核验并复用，`COMPUTED` 表示这次重新算完。`--long` 算一个阶段，每段等差乘积各算一个阶段。**中断的阶段从头开始**，旧的 `.partial` 保留供检查。小规模对照每次都重新运行。
- 缓存内容、成功记录或摘要不一致时，程序会停止。请先保留日志和相关文件，检查报错路径。需要全新复算可另建工作目录，不要用归档覆盖本地原始输出。
- 若归档摘要检查失败，先检查分支和换行符。Windows 手动保存 CSV 可能改变字节。建议在新解压目录或新工作目录重试，别覆盖自己修改过的文件。

## 4. 复核已有原始输出

完整 `replay` 目录包含以下 13 个输入。`raw` 也能检查用[原命令](experiments/min14_six143.md#replay) 分别生成后放在同一目录的文件。该模式不会把文件写入复算缓存，也不证明原始输出的来源。

```text
long.csv
x64.1  x66.1  x72.1  x64.5  x69.5  x72.5
test64.1  test66.1  test72.1  test64.5  test69.5  test72.5
```

若装有 Node.js，还可以独立检查大整数恒等式。把下面的路径换成上一步实际目录。

```sh
raw="$HOME/raw143"
python3 run143.py raw --input "$raw"
node experiments/min14_six143_audit.cjs "$raw/long.csv" "$raw"
```

## 5. 证据范围和其他入口

- 令 $H=2^{44}$，$Y=S/959920164403200$。[原始长计算](experiments/min14_frontier143.md) 到 27H。核验包含旧 4H 前缀及 20H、21H、27H 的摘要。六段输出共有 50 条控制或乘积记录，与原始 50 个指数结构是两种不同的数据。
- [30H 证明](experiments/min14_six143.md) 给出 $\gcd((30H)!,Y)=1$，所以每个整除 $Y$ 的素数均大于 527765581332480。[阶乘表](experiments/min14_six143_factorials.csv) 在 27H 后直接附加 30H，没有单独的 28H、29H 阶乘记录。[八个区间乘积](experiments/min14_six143_units.csv) 单独保留余数和逆元。
- [最新区间乘积](experiments/min14_weight143_units.csv) 和[精确阶乘表](experiments/min14_exact143_factorials.csv) 把素因子下界推进到 $192H=3377699720527872$。在 $186H$ 已足以推出 $Y$ 的素因子按重数计至多 14 个。`check` 和 `audit` 核验这些归档。`replay` 和 `raw` 对原始计算的覆盖范围仍到 $30H$。后续各段请按[分段复算说明](experiments/min14_exact143.md#reproduction) 执行。新增的精确阶乘点为 $32H$、$64H$、$96H$ 和 $192H$。参见[研究总览](experiments/README-min14.md)和[联合不等式](experiments/min14_jointgap143.md)。
- [Lean 4 编译](README.md#lean-4) 和[原版有限搜索](README.md#reproduce-the-computation) 独立运行。如只想接着编译 $N=12$，可在已有工具链的 `lean/` 目录执行 `lake build Erdos1108Certs.PowerfulClosure12`。建议与长计算错开，避免内存竞争。该 Lean 模块不覆盖 143。
- 维护入口时可运行 `python3 -B -S -O experiments/test_run143.py -v`。Linux 测试涵盖重复启动、截断、多余行、错误内容、非零退出和缓存篡改。
