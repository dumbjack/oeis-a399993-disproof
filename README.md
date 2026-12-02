# Disproof of the OEIS A399993 Conjecture (Lean 4) / OEIS A399993 猜想的形式化证伪（Lean 4）

[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Zero%20(Standalone)-brightgreen.svg)](#verification--验证方式)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-success.svg)](#verification--验证方式)

---

## 中文说明

### 1. 问题背景（OEIS A399993）

- **原始条目**：[OEIS A399993](https://oeis.org/A399993)（作者：Sajid Hussain，条目创建于 2026 年 12 月 1 日 `14:16:34-05:00`）。
- **定义**：$a(n)$ 是满足以下条件的**严格递增正平方数三项等差数列** $(x^2, y^2, z^2)$（即 $0 < x < y < z$ 且 $x^2 + z^2 = 2y^2$）的**最小中间项 $y^2$**，使得三项的正因数个数均为 $6n - 3$：
  $$\tau(x^2) = \tau(y^2) = \tau(z^2) = 6n - 3.$$
- **原猜想**：OEIS A399993 评论区提出如下猜想（作者穷举验证至 $n \le 50$）：
  > **Conjecture**: $a(n) = 169 m^2$，其中 $m$ 是满足 $\gcd(m, 7 \cdot 13 \cdot 17) = 1$ 且 $\tau(m^2) = 2n - 1$ 的最小正整数。

该猜想的直觉来源于最小的素数三平方数等差数列 $(7^2, 13^2, 17^2)$（$49 + 289 = 338 = 2 \cdot 169$）：对任意与 $7 \cdot 13 \cdot 17$ 互素且 $\tau(m^2) = 2n - 1$ 的正整数 $m$，$(7m)^2, (13m)^2, (17m)^2$ 均恰有 $3(2n-1) = 6n-3$ 个正因数，从而总有上界 $a(n) \le 169 m^2$。

### 2. 主要结论（无条件证伪 + 无穷反例族）

本仓库给出了该猜想的**完全无条件证伪**，不仅构造出显式反例，还证明了**存在无穷多个反例**：

1. **无穷反例族（`OeisA399993.counterexample_family`）**：
   对**任意素数 $p \ge 7$**，令 $n = \frac{p^4 + 1}{2}$、$k = \frac{p - 1}{2} \ge 3$（于是 $2n - 1 = p^4$，$6n - 3 = 3p^4$）：
   - 满足 $\gcd(m, 7 \cdot 13 \cdot 17) = 1$ 且 $\tau(m^2) = p^4$ 的最小正整数**恰好为**
     $$m(n) = 330^k = (2 \cdot 3 \cdot 5 \cdot 11)^k.$$
   - 另一方面，取本原素数三平方数等差数列 $(23^2, 37^2, 47^2)$（满足 $23^2 + 47^2 = 529 + 2209 = 2738 = 2 \cdot 37^2$，且三者均与 $210 = 2 \cdot 3 \cdot 5 \cdot 7$ 互素），乘以 $m_0 = 210^k$ 后得到合法的三平方数等差数列
     $$\big((23 \cdot 210^k)^2,\; (37 \cdot 210^k)^2,\; (47 \cdot 210^k)^2\big),$$
     其三项正因数个数均为 $3 \cdot (2k+1)^4 = 3p^4 = 6n - 3$。
   - 比较两者中间项的平方根：因为 $k \ge 3$，有
     $$\frac{13 \cdot 330^k}{37 \cdot 210^k} = \frac{13}{37}\left(\frac{11}{7}\right)^k \ge \frac{13}{37} \cdot \frac{1331}{343} = \frac{17303}{12691} > 1,$$
     因此严格成立
     $$a(n) \le (37 \cdot 210^k)^2 < (13 \cdot 330^k)^2 = 169 \cdot m(n)^2.$$
2. **显式具体反例（`OeisA399993.counterexample_1201` / `OeisA399993.disproof_oeis_a399993`）**：
   取 $p = 7$（即 $n = 1201$，$k = 3$，$2n - 1 = 2401 = 7^4$，$6n - 3 = 7203$）：
   - 猜想给出的最小 $m(1201) = 330^3 = 35{,}937{,}000$，对应中间项根 $13 \cdot 330^3 = 467{,}181{,}000$，中间项 $169 \cdot m(1201)^2 = 218{,}258{,}086{,}761{,}000{,}000$。
   - 我们的构造 $(23 \cdot 210^3)^2, (37 \cdot 210^3)^2, (47 \cdot 210^3)^2$ 中间项根为 $37 \cdot 210^3 = 342{,}657{,}000$，中间项为 $117{,}413{,}819{,}649{,}000{,}000$，严格小于猜想值（比例约 $0.538$）。
   - *附注（计算发现的更小反例）*：数值搜索还表明在 $n = 851$（$2n-1 = 1701 = 3^5 \cdot 7$）处原猜想就已失效：$37 \cdot 120120 = 4{,}444{,}440 < 13 \cdot 451440 = 5{,}868{,}720$。

### 3. 核心证明思路（为什么 $m \ge 330^k$ 无条件成立）

设 $p = 2k + 1 \ge 7$ 为素数，$m > 0$ 满足 $7 \nmid m$ 且 $\tau(m^2) = p^4$。记 $m$ 的素因数分解为 $m = \prod_{j=1}^{r} q_j^{e_j}$（$q_1 < q_2 < \dots < q_r$），则
$$\prod_{j=1}^{r} (2e_j + 1) = p^4.$$
因为 $p$ 为素数且每个因子 $2e_j + 1 \ge 3$，每个 $2e_j + 1$ 必为 $p^{i_j}$（$i_j \ge 1$），且 $\sum i_j = 4$：
- **情形 A（$r = 4$，即四个不同素因子各取 $i_j = 1$）**：每个指数 $e_j = k$。由于 $7 \nmid m$，四个互异素数中最小可能组合为 $(2, 3, 5, 11)$，故 $q_1 q_2 q_3 q_4 \ge 2 \cdot 3 \cdot 5 \cdot 11 = 330$，从而 $m \ge 330^k$。
- **情形 B（$r \le 3$，即存在某个 $i_j \ge 2$）**：
  - 若 $i_1 \ge 3$，则 $2e_1 + 1 \ge p^3 \ge 7(2k+1)^2 \implies e_1 \ge 9k$，于是 $m \ge 2^{9k} = 512^k > 330^k$。
  - 若 $i_1 = 2$，则 $2e_1 + 1 = (2k+1)^2 \implies e_1 \ge 8k$，且剩余部分 $r_1$ 满足 $\tau(r_1^2) = p^2$，故存在素因子 $q_2 > q_1 \ge 2$（即 $q_2 \ge 3$）满足 $e_2 \ge k$，于是 $m \ge 2^{8k} \cdot 3^k = 768^k > 330^k$。
  - 若 $i_1 = 1$ 但某个 $i_j \ge 2$（$j \ge 2$），则 $q_j \ge 3$ 且 $e_j \ge 8k$，于是 $m \ge 3^{8k} = 6561^k > 330^k$。

因此所有情形均严格满足 $m \ge 330^k$，而 $m = 330^k$ 本身满足 $\gcd(330^k, 7 \cdot 13 \cdot 17) = 1$ 且 $\tau((330^k)^2) = p^4$，故 $330^k$ 确为最小候选值。

### 4. 四重查重记录（2026-12-01 核实）

| 查重渠道 | 查询结果 |
| --- | --- |
| **Left to Solve API & `open-math-agents`** | `https://lefttosolve.com/api/problems/oeis-a399993` 返回 `404 Not Found`（尚未收录）；`lefttosolve2/open-math-agents` 检索 `399993` 为 **0 PR**。 |
| **上游 `google-deepmind/formal-conjectures`** | 全部 open/merged/closed PR 与 Issue 中检索 `399993` 为 **0 条记录**。 |
| **OEIS 原文页面与学术文献** | [OEIS A399993](https://oeis.org/A399993) 于 2026-12-01 14:16 EST 刚发布，明确标注为未解决猜想；Google 检索无任何已证伪或已证明文献。 |
| **全网 GitHub 检索** | `gh search repos A399993` 与 `gh search issues A399993` 均为 **0 条记录**。 |

---

## English Overview

### 1. Problem Statement (OEIS A399993)

- **Source**: [OEIS A399993](https://oeis.org/A399993) (by Sajid Hussain, published Dec 1, 2026).
- **Definition**: $a(n)$ is the least middle term $y^2$ of a strictly increasing arithmetic progression of three positive squares $x^2 < y^2 < z^2$ ($x^2 + z^2 = 2y^2$) such that each square has exactly $6n - 3$ positive divisors:
  $$\tau(x^2) = \tau(y^2) = \tau(z^2) = 6n - 3.$$
- **Conjecture (OEIS A399993)**: For all $n \ge 1$, $a(n) = 169 m^2$, where $m$ is the least positive integer coprime to $7 \cdot 13 \cdot 17$ such that $\tau(m^2) = 2n - 1$ (verified by exhaustive search in OEIS only for $n \le 50$).

### 2. Main Results (Unconditional Disproof & Infinite Counterexample Family)

We unconditionally disprove the conjecture and establish an **infinite family of counterexamples**:

- **Theorem (`OeisA399993.counterexample_family`)**: For every prime $p \ge 7$, set $n = (p^4 + 1)/2$ and $k = (p - 1)/2 \ge 3$.
  1. The least positive integer $m$ coprime to $7 \cdot 13 \cdot 17$ with $\tau(m^2) = 2n - 1 = p^4$ is $m(n) = 330^k = (2 \cdot 3 \cdot 5 \cdot 11)^k$ (because avoiding the prime $7$ forces four distinct prime factors to have product at least $2 \cdot 3 \cdot 5 \cdot 11 = 330$, while any factorization with $\le 3$ distinct prime factors forces an exponent $\ge 8k$, giving $m \ge \min(2^{9k}, 2^{8k} 3^k, 3^{8k}) > 330^k$).
  2. Scaling the primitive prime square-AP $(23^2, 37^2, 47^2)$ ($23^2 + 47^2 = 2 \cdot 37^2$) by $210^k = (2 \cdot 3 \cdot 5 \cdot 7)^k$ yields three positive squares in arithmetic progression each having $3 \cdot (2k+1)^4 = 3p^4 = 6n - 3$ divisors, with middle term $(37 \cdot 210^k)^2$.
  3. Since $k \ge 3$, $37 \cdot 210^k < 13 \cdot 330^k$, hence
     $$a(n) \le (37 \cdot 210^k)^2 < (13 \cdot 330^k)^2 = 169 \cdot m(n)^2.$$
- **Concrete Counterexample (`OeisA399993.counterexample_1201` / `OeisA399993.disproof_oeis_a399993`)**: At $p = 7$ ($n = 1201$, $k = 3$),
  $$a(1201) \le (37 \cdot 210^3)^2 = 342{,}657{,}000^2 < 467{,}181{,}000^2 = 169 \cdot (330^3)^2 = 169 \cdot m(1201)^2.$$
  *(Remark: Computational search also finds a smaller counterexample at $n = 851$, where $2n-1 = 1701 = 3^5 \cdot 7$ and $37 \cdot 120120 = 4{,}444{,}440 < 13 \cdot 451440 = 5{,}868{,}720$.)*

---

## Verification / 验证方式

This project is **100% standalone Lean 4 (`v4.33.1`) with zero external dependencies** (no Mathlib download required; builds in ~2 seconds).

```bash
lake build
```

Expected output (0 errors, 0 warnings, standard Lean axioms only):

```text
info: OeisA399993Disproof.lean:907:0: 'OeisA399993.counterexample_family' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OeisA399993Disproof.lean:908:0: 'OeisA399993.counterexample_1201' depends on axioms: [propext, Classical.choice, Quot.sound]
info: OeisA399993Disproof.lean:909:0: 'OeisA399993.disproof_oeis_a399993' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3 jobs).
```

## References / 原始文献

- Sajid Hussain, [OEIS A399993](https://oeis.org/A399993): *Least middle term of an arithmetic progression of three squares that each have exactly $6n-3$ divisors*, On-Line Encyclopedia of Integer Sequences, published Dec 1, 2026.
