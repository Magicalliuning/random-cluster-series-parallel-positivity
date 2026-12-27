# 本槽证据的读取与复算

所有路径相对 rc05_r3h3 根目录。以下为本次 WSL2 计算记录及复核入口。Mac 只承担编辑、传输和检查。重算要在获准的 WSL2 隔离副本中进行，避免重写已归档结果。所有 C++ 和 Python 程序均要求断言开启。没有使用 Lean、外部 PR 证明、第三方图目录或系统安装。

## 1. 工作目录与检查条件

本次入口为 `bash`。在远端目录 `.` 中通过如下设置运行。

```bash
cd .
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD" TZ=Asia/Shanghai
exec nice -n 19 taskset -c 21,23,25 bash -se
```

以下片段均在这个受限进程内使用。`source src/env.sh` 设置单进程地址空间 3,900,000 KiB、私有编译环境、`guard`、`bounded`、`buildcpp` 和 `buildc`。守卫要求 MemAvailable 至少 12 GiB，2026-12-27 07:30（UTC+8）起拒绝启动计算。`bounded` 另设 07:41 的本槽运行时限。此处保留原始冲刺日期，不安排任何后续运行。编译器依赖解包在本槽 `toolroot`，来源清单在 `logs/ubuntu-packages.txt`，构建步骤见 `src/bootstrap.sh`。Mac 归档只带源文件、输入、结果、日志及摘要，无编译器包或常驻程序。

## 2. 首选核查入口

```bash
source src/env.sh
bounded sha256sum -c --quiet SHA256SUMS
bounded python3 src/query.py Rand6_24 3 23 13 5 1/4 2
bounded python3 src/query.py Gray 0 27 13 31 1/100 10
bounded python3 src/query.py Foster 0 1 2 3 1/25 1/10
bounded python3 src/query.py Foster 0 2 31 61 1/1000000 2000000
bounded python3 src/check_schema.py
bounded python3 src/aggregate_check.py
bounded python3 src/large_masks.py
```

第一个查询会显示较早的正首项和较晚的变号系数。第二个查询读精确的离散点。第三个查询读全部配对有效的正下界。`query.py` 接受从 0 开始的顶点编号、整数或分数字符串。它先用四点集自同构轨道定位，若交换了事件顺序，会把分类量一起换回。对网格外有完整多项式的标记可直接求值。对仅有局部证书的图，未被此工具识别的输入不会报告为已通过。连续区间的陈述另见各说明文档。

`SHA256SUMS` 在 WSL2 生成。`src/verify_stream.py` 将 Mac 归档作为只读 tar 字节流送回同一目录，逐文件比对大小和 SHA-256，不在 Mac 运行哈希计算。`receipts` 包含传输分组的清单。工作协调文件、运行中的聊天日志、远端二进制及临时测试目录不在科研证据清单内。

## 3. 输入、枚举和全部四端点

源图在 `data/<图名>.json` 和 `.in`，两者的边表顺序相同，`.in` 首行为顶点数、边数。`.aut` 每行一个自同构，`.reps` 每行为四点子集代表及重数。代表 `a b c d` 依次配为 `(a,b;c,d)`、`(a,c;b,d)`、`(a,d;c,b)`。端点顺序以及两个事件互换不改变协方差。每张图三倍重数之和为 $3\binom n4$。`Rand8_30` 独立计算，用同构核验后只在含别名口径保留。

下列为依赖顺序，重新生成和复算应在新的授权工作副本中分开处理。使用本次原始数据时无需再运行生成器。C++ 文件大多按 `buildcpp src/程序名.cpp -o 程序名` 编译。`cert3` 对应 `src/cert.cpp`，`packed` 需在命令中附加 `"$LIBS/libgmp.a"`。`original/rc_wave4.c` 与 `original/verify_fraction.py` 是复制进本槽的只读来源。新增前沿、整数表及校验实现都在 `src`。

```bash
bounded python3 src/graphs.py
bounded python3 src/add8.py logs/inc_30_*.txt logs/inc_34_*.txt logs/inc_36_*.txt
bounded ./cages6 14 22
bounded ./cages 30 36
bounded python3 src/cage6_audit.py 14 16 18 20 22
bounded python3 src/cage_audit.py 30 32 34 36
bounded python3 src/grid.py
mapfile -t names < <(cut -f1 results/series.tsv | tail -n +2)
bounded ./orbits "${names[@]}"
bounded ./audit orbits "${names[@]}"
bounded python3 src/verify.py iso
```

图清单也可以从 `data/*.in` 的文件名取。`logs/inc_*.txt` 是本次 `rand8` 产生的原始二分邻接行。32 点的无解由独立穷举得出。围长六样本是条件化的三个随机匹配，每个偶数阶 20 至 36 用一份固定种子。原始邻接表已冻结，不对同构类分布作均匀随机的假设。

## 4. 配分表及两端公式

对 `names` 中每张图用 `n` 表示图名。以下是单图顺序，只有小于等于 36 点的图计算完整前沿表。

```bash
bounded ./ends "$n"
bounded ./cuts "$n"
bounded ./high2 "$n"
bounded ./forest "$n"
bounded ./short "$n"
bounded ./bag "$n" 80 8 -1 "laws/$n.bin" "logs/$n.trace"
bounded ./cert3 "$n" "laws/$n.bin" "results/$n" 3
bounded ./coefficient2 "$n"
bounded python3 src/minimum.py "$n"
bounded ./distance "$n"
bounded ./low2 "$n"
bounded ./packed --symmetric "$n"
```

`bag` 使用共享的终端袋，按最终划分投影多个四点集。不同束宽或单四点版 `./laws "$n" 96 0 -1 1 fresh.bin` 的顺序、运行量和宽度可变，事件整数表须相同。新文件以排他方式创建。不要覆盖既有 `laws`。`logs/width_check.log` 记录另一个边次序的复核，包括 `./audit plan TutteCoxeter 0 12` 和 `./audit plan Dyck 0 12`，这里 12 表示临时前沿宽度，两张图分别为 30、32 点。`audit plan` 最后一个参数取 0 时使用指定的代表编号。四张分数对照所用的代表和边次序已保存在 `results/*.order`。

`.bin` 头部有 1,280 个小端 uint64，总表下标为 `k+64h`，对应 $t^k q^h$。每个四点集记录有 24 字节元数据及按总表非零位置排列的无符号 7 位变长整数。三种配对各存 10、01、11 三类，00 由总量相减恢复。`src/readlaw.py` 是独立读取入口。`.cert` 逐项核验原始行列式、低高首项、森林项。`.bad` 为空是预期结果。模式 1 的 `.min` 为逐点 binary128 探索，模式 2、3 的 `.checks` 逐点记录实际完整求值数。模式 3 的辅助中段列只作抽查。`minimum.py` 对所有网格点先比较整数下界，再对不能排除的候选逐个用精确分数比较。三类最小值的见证、缩放及四分类整数见 `.minimum.json`。

```bash
bounded python3 src/verify.py fraction Heawood MobiusKantor TutteCoxeter Dyck
bounded ./packed Heawood TutteCoxeter
bounded python3 src/packed_tamper.py
```

分数核对只替换原始 Python 程序的边次序，使用其原有的分类和 Fraction 算法。该项是 4 张图各 3 个点的独立核查。`packed` 的普通模式用 GMP 大整数乘法，`--symmetric` 用对称配对及有符号整数卷积。`results/integer_verifiers.tsv` 列出每张图实际通过的方法。两种模式都重读同一份存档，因而不构成全体图的第二次独立状态生成。

## 5. 有限核与补充网络

```bash
bounded ./layers
bounded ./partitions 8
bounded ./sym9 9
bounded ./classcheck classes
bounded ./classcheck negative
bounded python3 src/kernels.py
bounded ./null4
bounded ./exception
bounded python3 src/exception_layers.py
bounded ./modules
bounded python3 src/lift.py
for mode in high grid polys; do
  bounded python3 src/lift_eval.py "$mode" Heawood TutteCoxeter
done
bounded ./subdivide 0 2000 results/subdivide
bounded python3 src/subdivide_audit.py results/subdivide
bounded python3 src/block_check.py
```

九点有限核为重计算。`results/sym9.list`、`sym9.neg`、`classes.tsv`、`negative_audit.tsv` 和运行日志使分类数与例外项可单独核查。`lift_*.json` 是另外两张提升图的限定端点实验。`subdivide.*` 是 Heawood 标记细分证明。它们都未计入主样本的 61 张图。

## 6. 大图和 Gray

```bash
big=(Gray Harries Foster Tutte12Cage)
ctrl=(Heawood MobiusKantor Pappus Desargues Nauru TutteCoxeter Dyck)
six=(Gray Harries Foster Tutte12Cage Heawood TutteCoxeter)
bounded python3 src/flow.py "${big[@]}"
bounded ./arms 2 "${big[@]}" "${ctrl[@]}"
bounded python3 src/minors.py "${big[@]}" "${ctrl[@]}"
bounded ./ears "${big[@]}" "${ctrl[@]}"
bounded ./gray_boundary
bounded python3 src/gray_boundary.py
bounded ./gray_dyad 1 0 graydata/d10.dyad
bounded ./gray_dyad 1 1 graydata/d11.dyad
bounded ./gray_dyad 2 1 graydata/d21.dyad
bounded ./gray_forest graydata/forest.raw
bounded ./gray_wide 1 1 2 0 graydata/w1120.wide
bounded ./gray_wide 1 1 3 1 graydata/w1131.wide
bounded ./gray_wide 1 2 1 0 graydata/w1210.wide
bounded ./gray 3 1 2 1 1 -1 graydata/g1_2_1_1_3.mod
bounded ./gray_rational --test >check/gray_products.txt
bounded python3 src/gray_probe.py
bounded ./gray_rational 100 1 10 graydata/r253.rat
bounded python3 src/gray_dyad.py graydata/*.dyad graydata/forest.raw graydata/*.wide graydata/*.rat
bounded python3 src/gray_boundary.py compare
```

大图也先运行上节的 `ends cuts high2 forest short` 以及 `low2`。各 `r*.rat` 首行前四个数依次为 $r,Q,p,b$，一般复算命令为 `./gray_rational Q p b 输出路径 r`，$q=r/Q,\ qt=p/b$。程序还需检查独立总量、事件上界与全部标记对称性，单靠模运算余数无法完成证明。

```bash
bounded python3 src/tailcert.py --vertices=10 "${big[@]}"
bounded python3 src/audit_tail.py 10 Gray "${ctrl[@]}"
bounded ./pivot 10 "${six[@]}"
bounded python3 src/pivot_bound.py "${six[@]}"
bounded python3 src/bands.py "${six[@]}"
bounded python3 src/witness_table.py
bounded ./witness "${six[@]}"
bounded python3 src/witness_audit.py "${six[@]}"
bounded python3 src/foster.py
buildcpp -DTRANSITIVE src/witness.cpp -o bridge
bounded python3 src/bridge_table.py
bounded ./bridge Heawood TutteCoxeter Gray Foster Tutte12Cage
bounded python3 src/bridge_join.py
bounded python3 src/witness_bands.py table
bounded ./witness --bands "${six[@]}"
bounded python3 src/witness_bands.py "${six[@]}"
bounded python3 src/bands_check.py "${six[@]}"
```

## 7. 低端补充和总表

复算时先完成下列低端转移，在注释处插入第 8 节的步骤，再做最后的总表与查询。

```bash
buildcpp -frounding-math -ffp-contract=off -fno-fast-math src/nucleus.cpp -o nucleus
buildcpp -fno-tree-vectorize src/nucleus_integer.cpp -o nucleus_integer
bounded ./edge_order 384 0 "${six[@]}"
for n in "${six[@]}"; do
  bounded ./nucleus "$n" "check/$n.384.0.order" 10 24
  bounded ./nucleus_integer "$n" 45
done
bounded python3 src/nucleus_audit.py --verify Heawood TutteCoxeter Gray
bounded python3 src/nucleus_audit.py "${six[@]}"
for f in core_check reliability_check large_cuts_check sprinkling_check two_scales_check constant_check root_check; do
  bounded python3 "src/$f.py"
done
bounded python3 src/series_report.py "${names[@]}"
# 在此执行第 8 节
bounded python3 src/report.py
bounded python3 src/families.py --final
bounded python3 src/query.py --test "${names[@]}"
bounded python3 src/aggregate_check.py
bounded python3 src/large_masks.py
```

复算全部区间时还需对每个 `.inuc数字` 文件以该数字作 `nucleus_integer` 的第二个参数。`nucleus_audit.py` 取全部可用上界中最佳者。若只重放整数计算，可从 `.nuc10` 的第二行逐个读出顶点顺序，第三行为固定边编号，浮点结果不参与下界计算。相关程序对本次 x86-64 计算机使用 BMI2 位存取指令。

`series.tsv` 按轨道重数统计，`series_roots.tsv` 给出变号或接触零的系数，`series_by_q.tsv` 给出分数切片。`coverage.tsv` 按图列出结果，`grid_coverage.tsv` 按图和格点列明整体或部分覆盖。`pair_audit.tsv`、`regimes.tsv`、`method_cells.tsv` 另行核算去重计数。最后一次汇总沿用本次真实输出的各个复核日志，新增一次复核不会改变数学结论，但运行计数、文件时间及日志哈希会不同。

## 8. 后续的块划分和换色检查

```bash
bounded python3 src/block_cut_check.py
bounded python3 src/chain_check.py
buildcpp src/nucleus_fixed.cpp -o nucleus_fixed
for n in "${six[@]}"; do
  sed -n '2p' "results/$n.nuc10" >"check/$n.base.order"
  for k in 65 100; do
    bounded ./nucleus_fixed "$n" "check/$n.base.order" "$k" 24
  done
done
bounded python3 src/chain_audit.py --verify Heawood TutteCoxeter Gray
bounded python3 src/chain_audit.py "${six[@]}"
bounded python3 src/chain_overlap.py
bounded python3 src/forest_ceiling.py Heawood TutteCoxeter Gray Harries Foster Tutte12Cage
```

先生成本节的 .chain.json 和 .forest_upper.json 文件，再运行第 7 节最后五项总表或查询。两份定点上界表均读取本次真实切边顺序。程序不允许覆盖现有定点表。block_cut_check.py 的 262,144 个构型只用于检验局部化恒等式。query.py 也能识别大图连续低端区间中的非网格输入。

## 9. 总数复核及二次读取

主表内各方法按使用顺序去重。Gray、Foster、Tutte12Cage 使用 .joined 交叉树表，Harries 使用 .witness 表。Foster.residual.json 的五个代表项可独立复核极端情形。Gray 的全部 18 组有理值与相应标记见 [coverage.md](results/coverage.md) 的“Gray 全端点直接精确求值”。logs/gray_final.log 生成时已有 13 组，其余五组有独立的增量日志。logs/gray_overlap_final.log 最终检查全部 18 组。

[large_grid.tsv](results/large_grid.tsv) 在四张大图上逐个参数给出包含平行线的总重、未判号重数、双直径重数及已覆盖项的严格下界。src/large_masks.py 直接解码位图，比较集合并集、互斥分账、轨道权重、全配对标记和低高界。对含 Gray 平行线的部分格点，grid_coverage.tsv 各行已扣去全部平行线，另加 1,134 恰好一次。全配对格点无需另加。小图按全部覆盖计数，最后的有理数夹逼见 [checked_minima.json](results/checked_minima.json)。

第 2 节中查询与模式检查可只读操作。最后两项汇总会重新写出核验表，应在复算副本运行。冲刺时限以后，静态摘要仍可由获准的执行机直接运行 `sha256sum --quiet -c SHA256SUMS` 检查，保留原有守卫且不在 Mac 上计算。

在最终目录上，可用 `python3 -B src/readback_final.py` 只读复核主报告数字、分区、极值精度、重标号去重和相对链接。该脚本不重算配分表。integer_verifiers.tsv 保留 58 份原始输入的证据，报告汇总时去掉别名 Rand8_30。

[森林端点补充](FOREST_RESPONSE.md) 的附加核验使用 `python3 -B src/q_zero.py` 从现有表读取三层。该脚本会写出 results/q_zero.tsv 和 results/q_zero.json，重放时应在复算副本运行。六张全表及 Gray 四平行线是该核验的全部范围。它不调用前沿求解器。

[并行通路比较](PARALLEL_LINKS.md) 的短回归为 `python3 -B src/parallel_check.py`。它只枚举一个九点小例，直接输出分数和分类计数，不改原表。

## 10. 证据清单口径

SHA256SUMS 相对本目录，以两空格分隔 SHA-256 与路径。它包括原始代码副本、实现、图表数据、58 份事件配分表、Gray 数据、实际引用的辅助记录、研究说明及三份传输列表。后补的森林端点和并行通路核验文件逐一列在 SHA256SUMS 内。历史撤回日志只供追溯。运行协调文件、会话日志、临时预览和旧中间表不在复算输入内。摘要清单本身的哈希单列于交付说明，避免自引用。

本次先对从 Mac 回读的 2,071 个文件在 WSL2 逐个做 SHA-256 比较，07:27 再次整批核验。余下的短检查及文档另行回读并核验。合并前检查先前已核验文件未变化，路径不重复。Mac 没有承担哈希或数值计算。把归档转存时应以 SHA256SUMS 为准。
