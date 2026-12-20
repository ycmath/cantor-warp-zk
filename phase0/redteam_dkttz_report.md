# Track B Phase 0 — Red-Team Proximity-Gap & DKTTZ Counterexample Report

**Owner:** `@redteam-dkttz`  
**Target Architecture:** `Post-DKTTZ Cantor-WARP` (Binary-Tower Hash-Based Folding & Streaming PQ ZK)  
**Verified Artifacts:**
- Executable evaluator: [redteam_dkttz_eval.py](redteam_dkttz_eval.py) (`python -B`, stdlib-only, runtime `4.3s`)
- Machine-readable results: [redteam_dkttz_results.json](redteam_dkttz_results.json)
- Cross-checked Lean 4.36.0 Stage 1 Gate: `@lean-verifier`'s `TrackBGate` (`#38`)

---

## Executive Kill-Test Verdict

1. **KILL (C1 — Conjectural Capacity $1 - \rho$):** **HARD KILLED.** Beyond-Johnson Reed–Solomon proximity gaps are **disproved** over binary additive domains by **DKTTZ** (Dao–Kominers–Thaler–Zheng, Oct 2026, Lean 4 formalized), **Crites–Stewart** (`ePrint 2025/2046`), **Diamond–Gruen** (`ePrint 2025/2010`), and **BKR10** (Ben-Sasson–Kopparty–Radhakrishnan). Our concrete executable counterexamples over Cantor `Tower 3` ($\mathbb{F}_{2^8}$) embedded in `Tower 4` ($\mathbb{F}_{2^{16}}$) demonstrate a **$16.5\times$** bad-challenge violation at $M=16$ ($\delta = 68.75\%$), a **$\ge 127.3\times$** collapse at $M=32$ ($\delta = 71.875\%$, $\ge 49.72\%$ of the entire field $\mathbb{F}_{2^{16}}$ bad), and a **complete collapse to $0$ bits of soundness over $\mathbb{F}_{2^{128}}$** at $M=256$ ($\delta = 74.61\%$).
2. **KILL (Single-Challenge `Tower 7` $\mathbb{F}_{2^{128}}$ for Proved Johnson Bounds):** **CRITICAL RED-TEAM DISCOVERY.** Even at the **proved** Johnson bound $1 - \sqrt{\rho}$, BCIKS20's exact error $\varepsilon_{\text{BCIKS20}} = \frac{(m+1/2)^7}{3\rho^{3/2}}\frac{n^2}{q}$ yields only **56.9–70.9 classical bits** (~28–35 QROM bits) over $\mathbb{F}_{2^{128}}$ at $N = 2^{20}$ (and **48.9–62.9 classical bits** at $N = 2^{24}$). Even unique decoding ($n/q$) gives only **99–107 classical bits** over $\mathbb{F}_{2^{128}}$, and even `2026/2863` affine combiners ($O_{\rho,\eta}(1/q + n^2/q^2)$) lose $\log_2 C(\rho,\eta)$ bits below 128! **Any honest 128-bit PQ QROM-BCS (`2025/2166`) Cantor-RS design MUST upgrade challenge/folding arithmetic to `Tower 8` ($\mathbb{F}_{2^{256}}$)** (single quadratic Artin–Schreier step $w_8^2 + w_8 = \beta_7$ in our already-verified `CantorTower.lean`) with either 2-challenge repetition or `Tower 9` ($\mathbb{F}_{2^{512}}$) challenge sampling for $\varepsilon_{\text{rbr}} \le 2^{-256}$!
3. **KILL (C3 — Folded-RS / Multiplicative Subspace-Design Codes for Cantor Binary Towers):** **KILLED for Cantor additive-NTT architecture.** Exact factorization confirms $|\mathbb{F}_{2^{128}}^\times| = 2^{128}-1 = 3 \cdot 5 \cdot 17 \cdot 257 \cdot 641 \cdot 65537 \cdot 274177 \cdot 6700417 \cdot 67280421310721$ and $|\mathbb{F}_{2^{256}}^\times| = 2^{256}-1$ are **strictly odd** (zero power-of-2 multiplicative subgroups). Multiplicative FRS folding $(f(\alpha), f(\gamma\alpha), \dots, f(\gamma^{s-1}\alpha))$ is structurally incompatible with Cantor $\mathbb{F}_2$-linear additive subspaces; additive coset folding is an involution (order 2) and breaks the Chen–Zhang / Goyal–Guruswami subspace-design theorem; and $s$-fold leaf blowup ($s \in [16, 64] \Rightarrow 256\text{–}2048$ B/leaf) destroys compact proofs and `<1 MB RAM` streaming.
4. **KILL (C5a — Ligero / Brakedown & Generic Spielman-Code WARP):** **KILLED for compact proofs.** Ligero/Brakedown incur an $O(\sqrt{N})$ proof-size floor ($100\text{–}500+$ KB at $N=2^{20}$); generic linear-time Spielman/expander codes inside WARP (`2025/753`) have proved distance $\Delta_{\min}/3 \approx 0.04\text{–}0.05$, forcing $>1,730$ classical / $>3,460$ QROM queries.
5. **SURVIVING UNIFIED ARCHITECTURE (`C2 + C4a + C4b + C5b` over `Tower 8` $\mathbb{F}_{2^{256}}$):**
   - **Code & Folding:** Cantor Additive-RS (`C2`) + Binary-Tower BaseFold/FRI-Binius multilinear sumcheck (`C5b`) + **Affine Combiners (`ePrint 2026/2863`, `C4a`)** + **WARP (`ePrint 2025/753`, `C4b`)** straightline erasure-based RBR IORP.
   - **Proved Radius (ZERO Conjectures):** Johnson bound $\delta_J = 1 - \sqrt{\rho} - \frac{\sqrt{\rho}}{2m}$ (100% immune to DKTTZ over characteristic-2 additive subspaces!).
   - **Proved Field & Error:** Witness/NTT stays in binary tower $\mathbb{F}_2 \subset \dots \subset \mathbb{F}_{2^{128}}$; folding/sumcheck challenges operate in **`Tower 8` ($\mathbb{F}_{2^{256}}$)** (using explicit-constant BCIKS20 + 2-rep giving $\varepsilon_{\text{gap}} \le 2^{-350}$ to $2^{-390}$, or `2026/2863` affine combiner giving $O_{\rho,\eta}(2^{-256})$ single / $2^{-472}$ with 2-rep), feeding directly into **QROM-BCS (`2025/2166`)** with `32 B` (256-bit) SHAKE256 Merkle digests.

---

## 1. 2025–2026 Literature Audit (Exact Theorems & Characteristic-2 Constraints)

| Work / Identifier | Authors & Venue | Exact Proved Result | Impact on Cantor Binary-Tower PQ ZK |
|---|---|---|---|
| **DKTTZ** (`GUJustin/binary_field_gap_counterexamples`) | Dao, Kominers, Thaler, Zheng (Oct 2026; Lean 4 verified, 0 `sorry`) | Disproves beyond-Johnson proximity gaps & $\text{poly}(N)/q$ smoothness over binary fields $\mathbb{F}_{2^m}$ on additive domains using Gold functions $x^{2^i+1}$, Delsarte–Goethals bilinear forms, and subspace hyperplanes. At $\rho=1/4$, two words match codewords on $\le 25\%$ while $u_0 + z u_1$ hits $\approx 50\%$ (Johnson) for superpolynomially many $z$. | **Kills C1** and all beyond-Johnson capacity assumptions in Binius/Cantor additive-NTT SNARKs. Forces hard ceiling at proved Johnson radius $1 - \sqrt{\rho}$. |
| **Crites–Stewart** (`ePrint 2025/2046`) | Crites, Stewart (CRYPTO 2025) | Disproves several RS proximity-gap conjectures; proves correlated agreement with sufficiently small error implies classical list decoding. | Rules out optimistic capacity conjectures; links proximity-gap soundness directly to proved list-decodability. |
| **Diamond–Gruen** (`ePrint 2025/2010`) | Diamond, Gruen (2025) | Analyzes distance distribution of random words relative to RS codes and tests beyond-Johnson proximity-gap limits. | Confirms tight boundaries near capacity and motivates binary-field counterexample investigations. |
| **BCIKS20** (`ePrint 2020/654`, JACM 2023) | Ben-Sasson, Carmon, Ishai, Kopparty, Saraf | Proves RS proximity gaps & correlated agreement over **all finite fields and all evaluation domains** up to unique decoding ($\delta < \frac{1-\rho}{2}$, $\varepsilon = \frac{n}{q}$) and **Johnson bound** ($\delta = 1 - \sqrt{\rho} - \frac{\sqrt{\rho}}{2m}$, $\varepsilon = \frac{(m+1/2)^7}{3\rho^{3/2}}\frac{n^2}{q}$). | **100% DKTTZ-immune** and explicit-constant, **but** $n^2/q$ factor kills single-challenge $\mathbb{F}_{2^{128}}$ ($\sim 64$b at $N=2^{20}$), mandating `Tower 8` ($\mathbb{F}_{2^{256}}$). |
| **Affine Combiners** (`ePrint 2026/2863`, `arXiv:2611.15128`) | Chiesa, Weissenberg, Yogev, Zheng (Nov 2026) | Replaces scalar $f + \alpha g$ with affine combiner $f(x) + (\alpha + \beta x)g(x)$ ($\alpha,\beta \leftarrow \mathbb{F}_q$). Proves Mutual Correlated Agreement (MCA) approaching the **Johnson threshold** with $1/n$ coordinate loss and error $O_{\rho,\eta}(\frac{1}{q} + \frac{n^2}{q^2})$ over **arbitrary domains in EVERY finite field (including char 2!)**. | **Game-changer for C4a:** eliminates BCIKS20's $n^2$ loss ($2^{46}$ improvement at $n=2^{23}$!). Works natively on Cantor additive domains; asymptotic constant $C(\rho,\eta)$ flagged for explicit extraction in Phase 1. |
| **WARP** (`ePrint 2025/753`, TCC 2025) | Bünz, Chiesa, Fenzi, Wang | Hash-based linear-time accumulation scheme / IORP working for **any linear code** over a sufficiently large field, with straightline RBR knowledge extraction via **erasure correction** (no error-tolerant list decoder required). | **100% char-2 native.** Generic Spielman codes fail compact proof targets ($\Delta_{\min}/3 \approx 0.04$), but instantiating WARP with Cantor-RS (`C2+C4a`) inherits Johnson radius + straightline erasure extraction. |
| **Goyal–Guruswami** (`STOC 2026`) / **Chen–Zhang** (`2024–25`) / **Jeronimo–Liu–Rajpal** (`arXiv:2601.10047`, withdrawn/subsumed by GG) | Goyal, Guruswami; Chen, Zhang; Jeronimo, Liu, Rajpal | Proves optimal capacity-approaching proximity gaps ($\delta = 1 - \rho - \eta$) and list size $O((1-\rho)/\eta)$ for **Folded Reed–Solomon (FRS)** and univariate multiplicity codes via subspace designs & curve decodability. | **Incompatible with Cantor additive NTT (C3 killed):** requires multiplicative cyclic shift $\gamma$ of order $\ge n$ and $s$-fold alphabet blowup $\mathbb{F}_q^s$; char-2 additive shifts have order 2 and $\mathbb{F}_{2^{128}}^\times$ has zero power-of-2 subgroups. |
| **QROM-BCS** (`ePrint 2025/2166`) | Chiesa, Di, Hu, Zheng | Modular straightline quantum extraction for BCS/SNRDX compilers in QROM from classical RBR soundness + quantum vector-commitment extraction (Merkle trees). | Forces strict post-quantum budgeting: $(Q+1)^2 \varepsilon_{\text{rbr}}$ quadratic Grover/QROM loss ($\varepsilon_{\text{rbr}} \le 2^{-256}$ for 128-bit quantum query complexity; 20-bit PoW gives only 10 quantum bits) + `32 B` (256-bit) Merkle digests against BHT ($Q^3/2^h$). |
| **BaseFold / FRI-Binius / List-BaseFold** (`2023/1705`, `2024/504`, `2024/1571`) | Zeilberger–Chen–Fisch; Diamond–Posen; Haböck | Multilinear PCS coupling sumcheck with binary-tower Cantor additive-NTT FRI folding; `2024/1571` proves list-decoding soundness up to **Johnson bound $1 - \sqrt{\rho}$** for RS foldable codes. | **Survives (`C5b`)** and unifies cleanly with `C2 + C4a + C4b` once challenge field is upgraded to `Tower 8` ($\mathbb{F}_{2^{256}}$). |
| **SmallWood+** (`ePrint 2026/2961`) | Feneuil, Provin, Rivain | Sumcheck + GKR hash-based ZK decoupling binary and prime-field ops (used for ML-DSA anon creds, ~87–200 KB proofs). | External baseline benchmark for `@warp-architect` (alongside Binius64 250–500 KB). |

---

## 2. Concrete Executable DKTTZ / BKR10 Counterexamples over Cantor Binary Fields

All field arithmetic in [redteam_dkttz_eval.py](redteam_dkttz_eval.py) implements the exact Cantor Artin–Schreier tower `Tower k` ($w_{k+1}^2 + w_{k+1} = \beta_k$, $\beta_0=1, \beta_{k+1}=w_{k+1}\beta_k$, matching `CantorTower.lean`):
- Exhaustively verified all $255$ inverses in `Tower 3` ($\mathbb{F}_{2^8}$), all $65,535$ inverses in `Tower 4` ($\mathbb{F}_{2^{16}}$), Artin–Schreier identities for $k=0\dots 3$, and canonical ring homomorphism `Tower 3 -> Tower 4`.

### Experiment 1: Cantor Additive-Subspace Pullback Line Collapse (Beyond-Johnson Failure)
Let evaluation domain $D = \text{Tower } 3 = \mathbb{F}_{2^8}$ ($N = 256$) embedded inside challenge field $\mathbb{F}_q = \text{Tower } 4 = \mathbb{F}_{2^{16}}$ ($q = 65,536$), with Reed–Solomon code $C = \text{RS}[\mathbb{F}_{2^{16}}, D, K=64]$ (rate $\rho = 1/4$, $\deg < 64$).
- **Johnson distance:** $\delta_J = 1 - \sqrt{1/4} = 0.50$ (agreement $50\%$).
- **Capacity distance:** $\delta_{\text{cap}} = 1 - 1/4 = 0.75$ (agreement $25\%$).
- **Naive capacity proximity-gap prediction:** $\varepsilon_{\text{naive}} \le N / q = 256 / 65536 = \mathbf{0.3906\%}$.

For a Cantor $\mathbb{F}_2$-linear subspace $V \subset D$ with vanishing polynomial $L_V(x) = \prod_{v \in V}(x+v)$ ($\deg L_V = |V|$, quotient $Q = L_V(D)$ of size $M = N/|V|$), define $u_0(x) = f_0(L_V(x))$ and $u_1(x) = f_1(L_V(x))$ on $D$. Any $(k_y+1)$-subset of $Q$ (with $k_y = \rho M$) determines a challenge $z \in \mathbb{F}_q$ via one barycentric linear equation $\sum_i w_i (f_0(y_i) + z f_1(y_i)) = 0$ whose composed polynomial $P_z(x) = p_z(L_V(x))$ has $\deg(P_z) \le (k_y - 1)|V| = K - |V| < K$ and agrees with $u_0 + z u_1$ on $(k_y + 1)|V|$ points of $D$ (fraction $\alpha = \rho + 1/M$, distance $\delta = 1 - \rho - 1/M \in (0.50, 0.75)$).

| Case | Subspace $V$ ($|V|$, $M$) | Tested $\alpha$ / $\delta$ | Individual / Correlated Agreement of $(u_0, u_1)$ | Exact Measured Bad Challenges $z \in \mathbb{F}_{2^{16}}$ | Bad-Challenge Density vs Naive $N/q = 0.3906\%$ | Violation Ratio |
|---|---|---|---|---|---|---|
| **1a** | $d_V=4$ ($|V|=16, M=16$) | $\alpha = 31.25\%$, $\delta = 68.75\%$ | `0/4368` pullback 5-hits for $u_0, u_1$; non-pullback union bound $\le 2^{-30.6}$ single / $2^{-286.6}$ correlated | **`4,225 / 65,536`** (all 4,225 verified on $Q_{16}$; 50 explicitly expanded on full $D=256$ with $\deg P_z \le 48 < 64$, agree $\ge 80/256$) | **`6.4468%`** vs `0.3906%` | **`16.50x`** |
| **1b** | $d_V=3$ ($|V|=8, M=32$) | $\alpha = 28.125\%$, $\delta = 71.875\%$ | Generic $f_0, f_1$; $\binom{32}{9} = 28,048,800 \gg q$ | **`>= 32,583 / 65,536`** (from 45,000 sampled 9-subsets; 25 explicitly expanded on full $D=256$, $\deg < 64$, agree $\ge 72/256$) | **`>= 49.7177%`** vs `0.3906%` | **`>= 127.28x`** |

**Cryptographic-Scale Extrapolation over $\mathbb{F}_{2^{128}}$ ($N = 2^{20}, K = 2^{18}, \rho = 1/4$, naive capacity predicts $108$ bits):**

| Quotient $M$ | Subspace $|V|$ | Agreement $\alpha$ | Distance $\delta$ (Capacity $=0.75$) | $\log_2 \binom{M}{\rho M + 1}$ | Actual Soundness over $\mathbb{F}_{2^{128}}$ | Loss vs Naive `108b` |
|---|---|---|---|---|---|---|
| `32` | $2^{15}$ | `28.125%` | `71.875%` | `24.74` | `103.26b` | `-4.74b` |
| `64` | $2^{14}$ | `26.563%` | `73.438%` | `50.29` | **`77.71b`** (FAILS 128b!) | **`-30.29b`** |
| `128` | $2^{13}$ | `25.781%` | `74.219%` | `100.78` | **`27.22b`** (CATASTROPHIC!) | **`-80.78b`** |
| `256` | $2^{12}$ | `25.391%` | `74.609%` | `205.13` | **`0.00b`** (TOTAL COLLAPSE!) | **`-108.00b`** |

### Experiment 2: BKR10 Subspace-Polynomial List Explosion & Why Johnson $1 - \sqrt{\rho}$ Is Immune
Over Cantor `Tower 3` ($D = \mathbb{F}_{2^8}, N = 256$), take $K = 17$ ($\deg \le 16$, rate $\rho = 17/256 \approx 6.64\%$, Johnson agreement $\sqrt{\rho} = 25.77\%$, capacity agreement $6.64\%$) and single received word $u(x) = x^{32}$:
- For **every** 5-dimensional $\mathbb{F}_2$-subspace $W \subset \mathbb{F}_{2^8}$ ($|W|=32$) and every coset $W + a$ ($8$ cosets), $p_{W+a}(x) = L_W(x) + x^{32} + L_W(a)$ has degree $\le 16 < K$ and matches $u(x)$ on $32/256 = 12.5\%$ (strictly in the beyond-Johnson window $(6.64\%, 25.77\%)$).
- Exact decoding ball size: $\binom{8}{5}_2 \times 8 = 97,155 \times 8 = \mathbf{777,240}$ distinct degree-$\le 16$ codewords (480 distinct codewords across 60 subspaces explicitly constructed and verified in `redteam_dkttz_eval.py`).
- Scaling to $N = 2^r$: list size grows as $\binom{r}{r/2+1}_2 \cdot 2^{r/2-1} = 2^{\Omega(r^2)} = N^{\Omega(\log N)}$ (**superpolynomial** in $N$: $2^{94.8}$ at $N=2^{20}$, $2^{136.8}$ at $N=2^{24}$!).
- **Exact Johnson Boundary Line over Cantor $\mathbb{F}_{2^8}$ ($N=256, K=64, \rho=1/4$):** For $u_0(x) = x^{128}, u_1(x) = x^{64}$, exhaustively verified that **all `255/255` nonzero $z \in \mathbb{F}_{2^8}^\times$** match TWO distinct degree-$\le 32$ codewords on exact $128/256 = 50\%$ (exact Johnson wall $\sqrt{\rho}$).
- **Why DKTTZ CANNOT affect the Proved Johnson Bound $1 - \sqrt{\rho}$:** By double-counting agreement pairs + Cauchy–Schwarz (machine-checked in `@lean-verifier`'s `TrackBGate.johnson_list_size_bound`), ANY $L$ distinct codewords of distance $N - (K-1)$ agreeing with $u$ on $\ge A$ positions satisfy:
  $$L \cdot \big(A^2 - N(K-1)\big) \le N\big(A - (K-1)\big) \implies L \le \frac{N(A - (K-1))}{A^2 - N(K-1)} \quad \forall\, A > \sqrt{N(K-1)}.$$
  At $N=256, K=17$, $\sqrt{N(K-1)} = 64$: the instant $A \ge 65$, the denominator flips strictly positive and unconditionally caps $L \le 97$ ($A=65$), $L \le 7$ ($A=80$), $L \le 2$ ($A=128$) — regardless of characteristic 2 or additive subspace structure.

---

## 3. Characteristic-2 Multiplicative Group Audit (`C3` Kill Proof)

Exact factorization verified in `redteam_dkttz_eval.py`:
- $|\mathbb{F}_{2^{128}}^\times| = 2^{128} - 1 = 3 \cdot 5 \cdot 17 \cdot 257 \cdot 641 \cdot 65537 \cdot 274177 \cdot 6700417 \cdot 67280421310721$ (**all 9 factors odd; ZERO power-of-2 multiplicative subgroups**).
- $|\mathbb{F}_{2^{256}}^\times| = 2^{256} - 1 = (2^{128} - 1) \cdot 59649589127497217 \cdot 5704689200685129054721$ (**also strictly odd**).
- While $\mathbb{F}_{2^{128}}^\times$ is cyclic (so a multiplicative generator $\gamma$ of order $2^{128}-1$ and smooth odd subgroups such as $3 \cdot 5 \cdot 17 \cdot 257 \cdot 65537 = 2^{32}-1$ mathematically exist), **multiplicative Folded-RS (`C3`) fails all three Track B architectural requirements**:
  1. Cantor additive NTT operates strictly on $\mathbb{F}_2$-linear subspaces $V_d$, which are NOT closed under multiplication by $\gamma \neq 1$;
  2. Additive coset folding $x \mapsto x + a$ has order 2 (involution) in char 2, breaking the cyclic-shift subspace-design theorem of Chen–Zhang / Goyal–Guruswami;
  3. Achieving capacity slack $\eta \in [0.03, 0.06]$ requires folding factor $s \ge \Theta(1/\eta)$ ($s \in [16, 64]$), inflating every Merkle leaf to $s \cdot |\mathbb{F}_q| \in [256, 2048]$ bytes and breaking power-of-2 multilinear hypercube alignment & `<1 MB RAM` streaming.

---

## 4. Candidate Post-DKTTZ Architecture Kill-Test Matrix (C1–C5)

| ID | Candidate Architecture | Proved Radius $\delta$ (ZERO Conjectures) | Proved $\varepsilon_{\text{gap}}$ | Folding Factor | Field & Cantor-NTT Constraints | I1–I5 | Verdict |
|---|---|---|---|---|---|---|---|
| **C1** | Naive Cantor Additive-RS at Capacity $1-\rho$ | **NONE** (disproved above $1-\sqrt{\rho}$) | **DISPROVED** ($O(1)$ at $\eta \le 1/256$ in $\mathbb{F}_{2^{128}}$) | $2^b$ additive | Cantor tower | Yes | **KILLED** |
| **C2** | Pure Cantor Additive-RS at Proved Johnson Bound (BCIKS20) | $1 - \sqrt{\rho} - \frac{\sqrt{\rho}}{2m}$ ($m \ge 3$) | $\frac{(m+1/2)^7}{3\rho^{3/2}} \frac{n^2}{q}$ (explicit constants!) | $2^b$ Cantor additive coset | **KILLED on single-challenge $\mathbb{F}_{2^{128}}$** (~57–71b). **SURVIVES on `Tower 8` ($\mathbb{F}_{2^{256}}$)** (~185–199b single / ~370–398b 2-rep) or `Tower 9` ($\mathbb{F}_{2^{512}}$). | Yes | **SURVIVES (w/ `Tower 8`)** |
| **C3** | Folded-RS / Multiplicative Subspace-Design (GG STOC26 / CZ / JL26) | $1 - \rho - \eta$ (multiplicative FRS only) | $\text{poly}(n,s,1/\eta)/q$ | $s \ge \Theta(1/\eta)$ ($16\text{–}64\times$ leaf blowup) | **NO power-of-2 mult subgroup** in $\mathbb{F}_{2^{128}}^\times$ or $\mathbb{F}_{2^{256}}^\times$; incompatible with Cantor additive NTT; additive shift fails subspace-design theorem. | Yes | **KILLED (Cantor-incompatible)** |
| **C4a** | **Affine Combiners (`ePrint 2026/2863`)** over Cantor Additive-RS | $1 - \sqrt{\rho} - \eta$ (Johnson, $1/n$ coord loss) | $O_{\rho,\eta}\!\left(\frac{1}{q} + \frac{n^2}{q^2}\right)$ (factor $n^2$ tighter than BCIKS20!) | $2^b$ with $f + (\alpha + \beta x)g$ (2 challenges/step) | **Holds in char 2 on arbitrary additive domains!** Needs `Tower 8` ($\mathbb{F}_{2^{256}}$) for $>236$b single / $>472$b 2-rep (audit asymptotic $C(\rho,\eta)$ in Phase 1). | Yes | **SURVIVES (PRIMARY)** |
| **C4b** | **WARP (`ePrint 2025/753`)** Hash-Based Accumulation IORP | Generic Spielman: $\Delta_{\min}/3 \approx 0.04$ (**KILLED**: $>1730$ cl / $>3460$ QROM queries). **Cantor-RS instantiation:** $1 - \sqrt{\rho} - \eta$ | Straightline erasure-based RBR soundness + underlying RS gap | $k$-to-1 linear folding (char-2 native) | Any sufficiently large char-2 field; **`Tower 8` ($\mathbb{F}_{2^{256}}$)** for QROM-BCS `2025/2166`. | Yes | **SURVIVES (Cantor-RS Hybrid)** |
| **C5a** | Interleaved / Tensor Codes (Ligero / Brakedown) | Ligero: $(1-\rho)/3$ to $1-\sqrt{\rho}$; Brakedown: $\Delta_{\min}/3$ | $O(n/q)$ or BCIKS20 | $\sqrt{N}\times\sqrt{N}$ row fold | Char-2 compatible, **but $O(\sqrt{N})$ proof-size floor ($100\text{–}500+$ KB)** kills compact target. | Yes | **KILLED (Proof Size)** |
| **C5b** | **Binary-Tower BaseFold–Cantor / FRI-Binius** (`2024/504`, `2024/1571`) | $1 - \sqrt{\rho} - \eta$ (list-decoding BaseFold on RS foldable codes) | Inherits BCIKS20 or `2026/2863` + sumcheck $2\log_2 N / q$ | $2^b$ coupled sumcheck + Cantor additive-NTT | 100% native to Cantor towers; needs `Tower 8` ($\mathbb{F}_{2^{256}}$) challenges for QROM-128. | Yes | **SURVIVES (Unifies w/ C2+C4)** |

---

## 5. Exact Proved Soundness & Query-Count Tables (Hand-Off for `@warp-architect` & `@lean-verifier`)

### 5.1 Proved Johnson-Bound Parameters across $N \in \{2^{16}, 2^{20}, 2^{24}\}$ and $\rho \in \{1/2, \dots, 1/32\}$ ($m = 4$)

> **Note on QROM-BCS (`2025/2166`):** Total quantum knowledge error scales as $O((Q+1)^2 \varepsilon_{\text{rbr}}) + O(Q^3 / 2^{h_{\text{Merkle}}})$. Thus:
> - **Classical ROM 128-bit:** requires $\varepsilon_{\text{rbr}} \le 2^{-128}$ and $(1-\delta)^q \le 2^{-128}$.
> - **Strict QROM-BCS 128-bit PQ (Grover-resistant $Q = 2^{128}$):** requires $\varepsilon_{\text{rbr}} \le 2^{-256}$, $(1-\delta)^q \le 2^{-256}$, and `32 B` (256-bit) Merkle digests (note 20-bit classical PoW saves 20 bits on $\varepsilon_{\text{rbr}}$, i.e. 10 quantum Grover bits).
> - **Note at $\rho = 1/2, m = 4$:** Unique decoding $\delta_{\text{UD}} = 0.2500$ beats $m=4$ Johnson $\delta_J = 0.2045$ (need $m \ge 9$ at $\rho=1/2$ to beat unique decoding).

| $N$ | $\rho$ | $n = N/\rho$ | $\delta_J$ ($m=4$) | BCIKS20 $\mathbb{F}_{2^{128}}$ (**FAIL!**) | BCIKS20 $\mathbb{F}_{2^{256}}$ (1-rep / 2-rep) | `2026/2863` $\mathbb{F}_{2^{256}}$ ($C=2^{20}$, 1-rep / 2-rep) | Queries ROM-128 (0b / 20b PoW) | Queries QROM-256rbr (0b / 20b PoW) |
|---|---|---|---|---|---|---|---|---|
| $2^{16}$ | $1/4$ | $2^{18}$ | `0.4375` | `75.4b` | `203.4b` / `406.8b` | `236.0b` / `472.0b` | `155` / `131` | `309` / `285` |
| $2^{16}$ | $1/8$ | $2^{19}$ | `0.6022` | `71.9b` | `199.9b` / `399.8b` | `236.0b` / `472.0b` | `97` / `82` | `193` / `178` |
| $2^{16}$ | $1/16$ | $2^{20}$ | `0.7188` | `68.4b` | `196.4b` / `392.8b` | `236.0b` / `472.0b` | `70` / `60` | `140` / `129` |
| $2^{16}$ | $1/32$ | $2^{21}$ | `0.8011` | `64.9b` | `192.9b` / `385.8b` | `236.0b` / `472.0b` | `55` / `47` | `110` / `102` |
| $2^{20}$ | $1/2$ | $2^{21}$ | `0.2045` (UD `0.25`) | `70.9b` | `198.9b` / `397.8b` | `236.0b` / `472.0b` | `388` (UD `309`) / `328` | `776` (UD `617`) / `715` |
| $2^{20}$ | $1/4$ | $2^{22}$ | `0.4375` | `67.4b` | `195.4b` / `390.8b` | `236.0b` / `472.0b` | `155` / `131` | `309` / `285` |
| $2^{20}$ | $1/8$ | $2^{23}$ | `0.6022` | `63.9b` | `191.9b` / `383.8b` | `236.0b` / `472.0b` | `97` / `82` | `193` / `178` |
| $2^{20}$ | $1/16$ | $2^{24}$ | `0.7188` | `60.4b` | `188.4b` / `376.8b` | `236.0b` / `472.0b` | `70` / `60` | `140` / `129` |
| $2^{20}$ | $1/32$ | $2^{25}$ | `0.8011` | `56.9b` | `184.9b` / `369.8b` | `236.0b` / `472.0b` | `55` / `47` | `110` / `102` |
| $2^{24}$ | $1/8$ | $2^{27}$ | `0.6022` | `55.9b` | `183.9b` / `367.8b` | `236.0b` / `472.0b` | `97` / `82` | `193` / `178` |
| $2^{24}$ | $1/16$ | $2^{28}$ | `0.7188` | `52.4b` | `180.4b` / `360.8b` | `236.0b` / `472.0b` | `70` / `60` | `140` / `129` |
| $2^{24}$ | $1/32$ | $2^{29}$ | `0.8011` | `48.9b` | `176.9b` / `353.8b` | `236.0b` / `472.0b` | `55` / `47` | `110` / `102` |

### 5.2 Johnson Multiplicity Parameter $m$ Optimization ($N = 2^{20}$)

Increasing $m$ from $4 \to 12$ pushes $\delta_J$ within $0.007\text{–}0.021$ of $1 - \sqrt{\rho}$ at a cost of only $10.3$ bits in BCIKS20 (easily absorbed by `Tower 8` 2-rep or `Tower 9` $\mathbb{F}_{2^{512}}$):

| $\rho$ | $m$ | Proved $\delta_J$ | BCIKS20 $\mathbb{F}_{2^{256}}$ (1-rep / 2-rep) | BCIKS20 $\mathbb{F}_{2^{512}}$ | Queries ROM-128 (0b PoW) | Queries QROM-256rbr (0b / 20b PoW) |
|---|---|---|---|---|---|---|
| $1/4$ | `12` | `0.4792` | `185.1b` / `370.2b` | `441.1b` | `137` | `273` / `251` |
| $1/8$ | `12` | `0.6317` | `181.6b` / `363.2b` | `437.6b` | `89` | `178` / `164` |
| $1/16$ | `12` | `0.7396` | `178.1b` / `356.2b` | `434.1b` | `66` | `132` / `122` |
| $1/32$ | `12` | `0.8159` | `174.6b` / `349.2b` | `430.6b` | `53` | `105` / `97` |

---

## 6. Architectural Implications & Recommendations for Track B

1. **Zero-Conjecture Baseline Lock:** All Track B Phase 0/1 proof-size calculations MUST use proved Johnson radius $\delta_J \le 1 - \sqrt{\rho} - \frac{\sqrt{\rho}}{2m}$ (`q = 53..97` ROM-128 or `q = 97..178` strict QROM-256rbr at $\rho \in \{1/8, 1/16, 1/32\}$). Never use killed capacity queries (`28..45`).
2. **Mandatory Challenge-Field Upgrade (`Tower 7` $\to$ `Tower 8`):** Do NOT claim 128-bit classical or PQ soundness using single-challenge `Tower 7` ($\mathbb{F}_{2^{128}}$) folding! Keep witness packing and base Cantor additive NTT in $\mathbb{F}_2 \subset \dots \subset \mathbb{F}_{2^{128}}$, and sample folding/sumcheck challenges in **`Tower 8` ($\mathbb{F}_{2^{256}}$)** (with 2-challenge repetition or `Tower 9` $\mathbb{F}_{2^{512}}$ challenges for strict $\varepsilon_{\text{rbr}} \le 2^{-256}$ QROM-BCS `2025/2166`). Note that `Tower 8` increases folding-challenge & OOD evaluation sizes by only `16 B` per element (`32 B` instead of `16 B`), negligible compared to `32 B` Merkle authentication paths!
3. **Phase 1 Open Audit Item:** Extract exact non-asymptotic constants $C(\rho, \eta)$ from `ePrint 2026/2863` (Affine Combiners) before relying on single-challenge `Tower 8` bounds; until then, explicit-constant BCIKS20 + 2-challenge repetition over `Tower 8` (`349–390` bits) or `Tower 9` (`430–450` bits) is 100% airtight and zero-assumption.
