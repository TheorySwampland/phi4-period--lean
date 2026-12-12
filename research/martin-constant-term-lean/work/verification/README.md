# Lean 审计

**通过。** 2026-12-12 UTC，在 macOS 上使用 elan 的 Lean 4.37.0-rc1，Git 修订 `0b77e12952ad39077d80d8bd6b66d601f225c321`。本单元 Lean 源码版本为 `9a69d8d5be9e5fc4589a7202d1cc44dafc67bfb4`。先分别编译依赖已就绪的文件，再以独立 Lean 进程导入 `Martin`。最后的 [Audit.lean](Audit.lean) 退出码 0，无诊断。[原始输出](Audit.log)首两行由 Lean 打印版本和提交。

| 项目 | 结果 |
| --- | --- |
| 输入 | `Definition.lean` 为 Comparator `6075d18f` 原件 80 行，Git blob `42c8ac75c895d0d90dafd30cecd6c9ed71d1dcc6`。其余 67 个本地模块共 6,377 行，含注释、空行及导入 |
| 声明 | 314 条逐一输出实际类型与传递公理。其中 234 条本地公开定理、73 条本地公开定义等声明、7 条原始定义 |
| 定理 | 232 条使用标准三项。`Martin.mem_parallel_iff` 不依赖公理，`Martin.sample_one` 仅用 `propext` 与 `Quot.sound` |
| 传递公理并集 | `propext`、`Classical.choice`、`Quot.sound`。无额外公理、`sorryAx` 或原生计算信任项 |
| 判定范围 | 增量 Lean 核验和独立导入。没有匹配本批子定理的 Comparator 声明。未运行原题比较、全编或外部内核重放 |

## 证据

* [摘要](summary.json)与[35 条类型摘录](../TYPE.md)由 [report.py](report.py) 检查生成。脚本逐条核对命名、次序、类型非省略和公理集合。以 `#check @` 显式查看声明参数，保留隐式类型与类型类。日志末尾另打印关键定义，定义体中部分证明项由默认格式折叠。
* [source.tsv](source.tsv) 含文件、行号和种类。[prepare.py](prepare.py) 只识别本源码树所用的公开声明和命名空间形式。计数不包括 `private` 引理、自动生成的字段、实例派生或辅助声明。公开定理的传递公理仍覆盖其调用的私有证明。源码词法扫描是辅助检查。
* [order.txt](order.txt) 是单文件依赖顺序。它来自对本工程导入图的遍历，并非按时序重放清单。全部 68 个模块均由主入口可达。本机各目标对象的修改时间均不早于本模块源码及直接依赖，且最后的独立导入成功。
* [输入散列](../../input/SHA256)固定原文摘录、上游文件索引及定义。[交付散列](SHA256)覆盖所有正式 Lean 文件、构建锁、审计源、日志和生成文件。两张表都以单元根目录为基准。缓存对象及绝对路径未提交。

## 实际运行

共享 Mathlib 在 `~/.local/share/lean/mathlib/v4.37.0-rc1`。本地 [override](../override) 已逐个比对九个修订，生成的 `.lake/package-overrides.json` 与参考工程逐字一致。仅复用 Comparator 的 `Definition.olean` 及其私有、服务端与 IR 文件，在本单元复制后逐一比较。主对象 SHA-256 为 `794bd5a71b7f2ed487566498396fc3b72872775c64a7779e361819feda562161`。未复制 Challenge，也未将比较仓目录列入 `LEAN_PATH`。

[check](../check) 设置 `autoImplicit=false` 与 `relaxedAutoImplicit=false`，在本地对象目录和这九个依赖上逐模块执行。每项实际编译使用的前缀为

```sh
/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1
```

同端在进入全局队列前也串行化。最终审计的单文件入口为 `work/check ../work/verification/Audit.lean`。Lean 的 `#print axioms` 对导入声明读取导出时记录的依赖数据，见 [CollectAxioms](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Util/CollectAxioms.lean)。此处不把导入检查称为独立内核重演。

## 离线查验

只核对随附证据与当前源码时，在单元根运行以下命令。它们不启动 Lean。使用 `--cache` 时另外核对本机已有对象，未编译的复制件省略该选项。

```sh
shasum -a 256 -c input/SHA256
shasum -a 256 -c work/verification/SHA256
uv run --no-project python -B work/verification/prepare.py --verify
uv run --no-project python -B work/verification/report.py
```

源码变化后，按受影响范围增量检查，用 `prepare.py` 更新审计源及索引，重新独立导入并检查输出，最后用 `report.py --record --cache` 更新证据。两个脚本只依赖 Python 标准库，本机使用 Python 3.14。恢复说明见[独立工程](../../output/README.md)。
