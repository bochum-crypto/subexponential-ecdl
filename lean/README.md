# ECDLog: Lean formalization of the master theorem

Lean 4 / Mathlib (`v4.34.1`) formalization of the accompanying paper on the elliptic-curve
discrete logarithm (EC-DLOG): the
master theorem (Theorem 2) for any finite abelian group with a small encoding of its group
operation, its instance for elliptic curves (Corollary 2), and the Boolean tensor network
(BTN) encodings both use.

References to the paper (Theorem 2 (Master theorem), Lemma 11 (Decomposition search), Figure 7, …)
use the numbering of the paper's version of 30 November 2026. Appendix D of the paper (Formal
Verification in Lean) describes this formalization; its Theorems 10 (Formal master theorem) and
11 (Formal elliptic-curve theorem) are `Master.dlog_spec` and `EC.dlog_spec`.

## Overview

### What is formalized

* The master theorem (Theorem 2) without its running time: `Master.dlog_spec`.
* Its instance for elliptic curves (Corollary 2): `EC.dlog_spec`.
* The networks both use: integer multiplication (Theorem 3), modular arithmetic
  (Lemma 8, Corollary 1), point addition, and the decomposition network
  (Lemma 11), with their edge counts and degrees.
* The contraction search (Lemmas 1 (Finding a Word in the Language) and 18 (Counting and sampling))
  and the probability analysis of the algorithm (Lemmas 10 (Coverage), 13 (Extraction) and 14 (Trial
  success)).

The table at the end lists every statement of the paper with its Lean counterpart and status.

### Modelling decisions

**Scope.** Running time is not modelled. The contraction theorem of the OpenAI document
(Theorem D.1, the paper's Theorem 1) is therefore neither stated nor assumed anywhere:
every result here is unconditional. A contraction solver is an *argument* of the algorithm,
specified by what it answers on admissible networks (`ContractionSolver`). What is formalized is
everything the paper proves about the algorithm apart from time: the encodings with their edge
counts and degrees, the correctness and success probability of the reduction, and the number of
solver calls and the size of every network passed to the solver. Polynomial-time computability
of vertex predicates is not part of the statements.

* **Algorithms are oracle programs** (`OracleProg`). A program is a tree of oracle queries:
  `p.run o` is its result against the oracle `o`, and `p.queries o` the list of queries it makes.
  Correctness and the number of solver calls are therefore theorems about the same definition,
  and the call bounds hold for every oracle.
* **The solver is a parameter**, not an axiom. `ContractionSolver D` is promised correct only on
  `D`-admissible networks, and every theorem names the solver it uses.
* **Probabilities are counts.** All coins of a trial (a seed and `B` target pairs) are sampled up
  front, and a probability is a count of coins, stated without division. The algorithm runs `t`
  trials instead of repeating until one succeeds.
* **Groups are bit words.** A group is an `AddCommGroup G` with `[Fintype G]` and an injective
  `rep : G → Fin ℓ → Bool`; an elliptic curve is Mathlib's group of points.

More detail on each choice is under "Modelling choices in detail" below.

## Building and checking

You need [elan](https://github.com/leanprover/elan); it installs the Lean version of
`lean-toolchain`, and Lake fetches Mathlib at the same tag.

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib, so only this project is built.
`lake build` checks every proof and runs the axiom checks in `ECDLog/Verify.lean`. It fails if
a main theorem uses `sorry` or any axiom other than `propext`, `Classical.choice` and
`Quot.sound`. Each file may use up to 8 GB of memory (`moreLeanArgs` in `lakefile.toml`).

**Nothing to run.** The algorithm is the object the theorems are about, not a program to
execute: `dlog` and the networks it queries are `noncomputable` (see "Known limitations").
Checking the formalization means building it.

**Optional kernel replay.** `lake env leanchecker ECDLog.Master.EllipticCurve` replays one module
through the kernel, independently of the elaborator. `lake env leanchecker ECDLog` replays every
module in one process. It exhausted the memory of a 16 GB laptop, so use a larger machine for it.

**The excerpts in the paper.** The Lean code in the paper's appendix "Formal Verification in
Lean" is generated from these sources by `extract.py` (Python 3, standard library only). To
check it against the sources, copy the script into an empty folder and run it from this folder:

```bash
mkdir excerpts && cp extract.py excerpts/
python3 excerpts/extract.py .
```

It writes five files next to itself (`oracleprog.lean`, `btn.lean`, `spec.lean`,
`theorems.lean`, `algorithm.lean`). Each is a list of declarations copied verbatim with their
docstrings, named in the list `EXCERPTS` at the top of the script; the two main theorems are
shown without their proofs (`sorry`). The script stops if a declaration is not found exactly
once.

## Main definitions and theorems

All names are in the namespace `ECDLog`. The notation is the paper's: `𝔾 ⊆ {0,1}^ℓ` is the
group, `n = |𝔾|`, `P` has order `r`, `Q = [ξ] P`, and `s` is the number of edges of the
encoding of `Γ_𝔾`. `O(·)` stands for `∃ C, ∀ parameters, …`, with one constant for all
parameters.

**Objects in the main theorems.** Everything the statements of `Master.dlog_spec` and
`EC.dlog_spec` use, and the objects of the other theorems below, with their counterparts in the
paper.

| Lean | Paper | Meaning |
|---|---|---|
| `BTN` | Definition 1 (Boolean Tensor Network) | A network $\mathsf{BTN}$ with edges $E$, vertices $V$ and predicates $P_v$; an edge may have fewer than two endpoints. |
| `BTN.contract` | Definition 1 | $\mathsf{Contract}(\mathsf{BTN})$, the number of satisfying assignments $x \in \lbrace 0,1\rbrace^{E}$. |
| `BTN.numEdges`, `BTN.degree` | Definition 1 | The number of edges $\lvert E\rvert$ and the degree $\max_v \deg(v)$. |
| `Encoding I L` | Definition 3 (Encoding a Language) | A network that encodes $\mathcal L \subseteq \lbrace 0,1\rbrace^I$, with its interface edges and the proof that it encodes $\mathcal L$. |
| `BTN.EncodesParsimoniously`, `HasEncoding L s δ`, `HasParsimoniousEncoding L s δ` | Definition 3 | The satisfying assignment for each word is unique; $\mathcal L$ has a (parsimonious) encoding with at most $s$ edges and degree at most $\delta$. |
| `BTN.Admissible D` | Definition 2 (Contraction solver) | A multigraph with $s = \lvert E\rvert \ge 2$ edges, degree at most $D(s)$ and $\lvert V\rvert \le 2s + 1$: the inputs a solver must handle. |
| `ContractionSolver D` | Definition 2 | Decides $\mathsf{Contract}(\mathsf{BTN}) > 0$ for every admissible $\mathsf{BTN}$; there is no time bound $T$. |
| `Master.SolverCovers D s δ` | Theorem 2 (Master theorem), $D(s) \ge c_0 s^{3/4}$ | $D$ is nondecreasing and $\delta \le D(s)$. |
| `OracleProg Q A α`, `run`, `queries` | — | An algorithm that calls an oracle $o : Q \to A$: `p.run o` is its output, `p.queries o` the list of its calls. |
| `rep : G → Fin ℓ → Bool`, injective | $\mathbb G \subseteq \lbrace 0,1\rbrace^\ell$ | The bits of each group element. |
| `Master.groupOpLang rep` | Definition 4 (Group-operation language) | $\Gamma_{\mathbb G} = \lbrace (A, B, C) : A, B, C \in \mathbb G,\ A + B = C\rbrace \subseteq \lbrace 0,1\rbrace^{3\ell}$. |
| `Γ : Encoding _ (groupOpLang rep)` | Theorem 2 | An encoding of $\Gamma_{\mathbb G}$ with $s$ = `Γ.net.numEdges` edges. |
| `[Fact (Master.ModulusFits ℓ h)]`, `[Fact h.Prime]` | Definition 8 (Hashed factor bases) | $h$ is a prime with $2^\ell \le h < 2^{\ell+1}$; the algorithm takes both as instances. |
| `Master.Seed m h` | Definition 8 | A seed $\mathcal S = (\alpha_i, \beta_i)_{i=1}^m \in (\mathbb F_h^* \times \mathbb F_h)^m$. |
| `hash`, `Master.factorBase` | Definition 8 | $H_i(A) = (\alpha_i A + \beta_i) \bmod h$ and $F_i = \lbrace A \in \mathbb G : H_i(A) < \tau\rbrace$. |
| `Master.decompSet`, `Master.DecompOracle` | Lemma 11, Figure 7 Step 2b | $\mathcal D_R = \lbrace (A_1, \dots, A_m) \in F_1 \times \dots \times F_m : A_1 + \dots + A_m = R\rbrace$; an oracle returns an element of $\mathcal D_R$, or `none` only if $\mathcal D_R = \emptyset$. |
| `Master.hashConst`, `Master.factorBaseEdges ℓ`, `Master.factorBaseDegree ℓ` | Lemma 11 (Decomposition search), proof | The test $A \in F_i$ as a network: constant $C_H$, $s_H = C_H(\ell + 2)$ edges, degree $\delta_H = \lceil C_H(\ell + 2)^{3/4}\rceil$ (the paper's $c_0(\ell + 1)^{3/4}$). |
| `Master.L₀ n m` | Section 5.1.3 | $L_0 = \max\lbrace n^{1/m}, 10m\rbrace$. |
| `Master.threshold n m h` | Section 5.1.3 | $\tau = \lceil h L_0 / n\rceil$. |
| `Master.L n m h` | Definition 8 | $L = n\tau / h$, the expected size of a factor base. |
| `Master.relationCount n m h`, `Master.budget n m h` | Section 5.1.3 | $K_0 = \lfloor 10 m L\rfloor + 1$ and $B = 20 K_0$. |
| `Master.Coins m h r B` | Figure 7, Steps 1 and 2a | The coins of one trial: a seed and $B$ pairs $(u_k, v_k) \in \mathbb Z_r^2$. |
| `Master.trial` | Figure 7 | One trial, with Step 2b asked of a decomposition oracle. |
| `Master.trialNet` | Figure 7 | One trial, with Step 2b done by the search of Lemma 11 through solver calls. |
| `Master.dlogProg` | Section 5.1.3 | If $L_0 > n$, try all $\xi \in \mathbb Z_r$; otherwise run $t$ trials and return the first result. |
| `Master.dlog` | Theorem 2 | `dlogProg` with the solver $S$ answering its calls. |
| `Master.failureBound r t` | Lemma 14 (Trial success) | $(1 - \varphi(r)/(10r))^t$, the fraction of coins on which all $t$ trials may fail. |
| `Master.trialQueryBound ℓ m h n t` | Lemmas 1, 11 and 15 | $t \cdot B \cdot (m\ell + 1)$ solver calls: at most $m\ell + 1$ per search and $B$ searches per trial. |
| `Master.decompEdgeBound ℓ m s s_H` | Lemma 11 | $20 m (s + s_H + \ell)$ edges per solver call, the paper's $c\,ms$. |
| `Master.IsDlogSolver` | Theorem 2 without time | The algorithm never returns a wrong $\xi$, fails on at most a `failure` fraction of the coins, makes at most `maxQueries` solver calls, and only asks admissible networks with at most `maxEdges` edges. |
| `EC.Points W` | Corollary 2 (Elliptic curves) | $E(\mathbb F_p)$ for $E : y^2 = x^3 + a_E x + b_E$ (`W.IsShortNF`, `W.IsElliptic`), with Mathlib's group law. |
| `EC.pointWord W b` | Corollary 2 | A point as $\ell = 2b + 1$ bits: an identity bit and the coordinates $x$ and $y$ with $b$ bits each. |
| `EC.addEncoding`, `EC.addConst` | Corollary 2, Corollary 4 (circuit $C_+$) | The encoding of $\Gamma_{E(\mathbb F_p)}$, with at most $C_+(b + 1)$ edges and degree at most $C_+(b + 1)^{3/4}$. |
| `EC.degreeConst` | Corollary 2 | $C = \max(C_+, 3 C_H)$: every network the algorithm builds on $E(\mathbb F_p)$ has degree at most $\lceil C(b + 1)^{3/4}\rceil$. |

**Theorems.**

| Lean | Paper | Statement |
|---|---|---|
| `Master.dlog_spec` | Theorem 2 (Master theorem) | Let `rep : G → {0,1}^ℓ` be injective, `Γ` an encoding of `groupOpLang rep`, `m ≥ 2`, `h` a prime with $2^\ell \le h < 2^{\ell+1}$ (`ModulusFits`), and `S` a solver whose degree bound `D` is monotone with $\max(\deg \Gamma, \delta_H) \le D(s)$ (`SolverCovers`). Then `dlogProg` with `t` trials is an `IsDlogSolver` with failure fraction $(1 - \varphi(r)/(10r))^t$, at most $t B (m\ell + 1)$ solver calls, and networks of at most $20 m (s + s_H + \ell)$ edges. |
| `EC.dlog_spec` | Corollary 2 (Elliptic curves) | The same for $E(\mathbb{F}_p)$ in short Weierstrass form with $3 < p < 2^b$, points as words of $\ell = 2b + 1$ bits (`EC.pointWord`) and `Γ = EC.addEncoding`. The solver hypothesis is one bound in $b$: $D$ is monotone with $\lceil C(b + 1)^{3/4}\rceil \le D(3\ell)$, $C$ = `EC.degreeConst`. The networks have at most $20 m (C_+(b + 1) + C_H(2b + 3) + 2b + 1) = O(mb)$ edges. |
| `Master.trial_success` | Lemma 14 (Trial success) | If $L_0 \le n$, one trial with any decomposition oracle returns $\xi$ on at least a $\varphi(r)/(10r)$ fraction of its coins. |
| `Master.trial_sound` | Lemma 13 (Extraction) | If every answer of the decomposition oracle sums to its target, a trial that returns `x` returns $x = \xi$. |
| `Master.card_isUnit_sum_mul` | Lemma 13 (Extraction) | For primitive $c \in \mathbb{Z}^K$: $r \cdot \lvert\lbrace v \in (\mathbb{Z}/r)^K : \sum_i c_i v_i \in (\mathbb{Z}/r)^\times\rbrace\rvert = \varphi(r)\, r^K$. |
| `Master.coverage` | Lemma 10 (Coverage) | If $2^\ell \le h$, $\tau \le h$, $m \ge 2$ and $\max(n^{1/m}, 10m) \le n\tau/h$, every `R` has a decomposition for at least $2/5$ of the seeds. |
| `Master.decompLang_hasMultigraphEncoding` | Lemma 11 (Decomposition search) | The decompositions of `R`, as bit words, have a multigraph encoding with at most $m\ell + (m + 1)\ell + 9(6\ell + m(s + s_H))$ edges and degree $\max(\deg \Gamma, \delta_H)$. |
| `Master.DecompOracle.ofSolver`, `Master.decProg_queries` | Lemma 11 (Decomposition search), Lemma 1 (Finding a Word in the Language) | The contraction search on that network is a decomposition oracle for every admissible solver, and makes at most $m\ell + 1$ solver calls. |
| `BTN.searchProg_spec`, `BTN.searchProg_queries` | Lemma 1 (Finding a Word in the Language) | If an admissible `N` encodes $L \subseteq \lbrace 0,1\rbrace^k$, the search returns a word of `L`, or `none` iff $L = \emptyset$. It makes at most $k + 1$ queries, each with as many edges as `N`. |
| `mulLang_hasParsimoniousEncoding` | Theorem 3 (Integer multiplication network) | For $d \ge 1$, the relation $a b = z$ on words of $d$, $d$ and $2d$ bits has a parsimonious encoding with $550(d + 1)$ edges and degree $136(d + 1)^{3/4}$. |
| `ModConstraint.lang_hasParsimoniousEncoding` | Corollary 1 (Arithmetic circuit satisfiability) | A list `cs` of constraints $x_i + x_j \equiv x_k$, $x_i x_j \equiv x_k$, $x_i \equiv c \pmod q$ on $n_w$ visible and $n_u$ hidden $d$-bit values, with $q < 2^d$, has an encoding with $O((\lvert cs\rvert + n_u + n_w + 1)(d + 1))$ edges and degree $O((d + 1)^{3/4})$, parsimonious when the hidden values are unique. |
| `EC.addLang_hasParsimoniousEncoding` | Corollary 2 (Elliptic curves), circuit $C_+$ | For $3 < p < 2^b$, point addition on $E(\mathbb{F}_p)$ has a parsimonious encoding with $O(b)$ edges and degree $O(b^{3/4})$. |

**What to read.** The proofs need no reading, only the statements and the definitions they use.

* Theorems: `Master.dlog_spec` (the master theorem) and `EC.dlog_spec` (elliptic curves).
* The algorithm, about 80 lines (`Master/Algorithm.lean`, `Master/Reduction.lean`): `L₀`, `threshold`, `L`, `relationCount`, `budget`, `collectRel`, `columns`,
  `relationMatrix`, `primitiveKernel`, `extract`, `trial`, `bruteForce`, `trialNet`, `firstSome`,
  `dlogProg`, `dlog`. The table "Checking the algorithm" below lists what to compare with Figure
  7.
* The solver and the programs: `ContractionSolver`, `BTN.Admissible`, `OracleProg` with `run`,
  `queries` and `subst`.
* Groups and networks: `Master.groupOpLang`, `Master.factorBase`, `hash`, `Master.Seed`, `BTN`,
  `BTN.Encodes`, `Encoding`, `HasEncoding`; for curves `EC.Points` and `EC.pointWord`.

The decomposition search (`Master.decProg`) runs on `Master.decompEncoding`, and the curve
instance uses `EC.addEncoding`. Both networks are obtained with `.choose` from existence
theorems, so their definitions do not display them; what is known about them is what the
theorems state. The search is checked through its theorems (`BTN.searchProg_spec`,
`BTN.searchProg_queries`).

## Known limitations

* **No running time.** No statement mentions time, and the contraction theorem
  (Theorem 1 (Theorem D.1 of the OpenAI document)) is not assumed. The bound of Theorem 2 (Master
  theorem) is derived on paper from the formal bounds on the number and size of solver calls (see
  "Deriving Theorem 2 on paper"). The time to evaluate a vertex predicate and the description length
  of a network are not modelled.
* **Free steps.** Sampling, hashing, the integer kernel, Step 5 and the group operations for the
  targets and the brute force cost nothing in Lean.
* **The integer kernel is only shown to exist.** `Master.primitiveKernel` is chosen from
  `Master.exists_primitive_dependency`; the paper computes it by the Smith normal form of
  Lemma 12.
* **Nothing is executable.** `dlog`, the networks `Master.decompEncoding` and `EC.addEncoding`,
  and the constants `hashConst` and `EC.addConst` are obtained with `.choose`, so they cannot be
  evaluated, and the constants have no explicit value. Only the multiplication network
  (Theorem 3 (Integer multiplication network)) has explicit constants.
* **Admissibility uses a linear vertex bound.** The paper's "polynomially many vertices" is
  replaced by `|V| ≤ 2 |E| + 1`, and the solver need only be correct on multigraphs with at least
  two edges.
* **Finitely many trials.** Lean bounds the failure of `t` trials; the paper repeats trials until
  one succeeds, and the expected number of trials is derived on paper.
* **Arithmetic circuits** (Definition 5, Corollary 3 (Circuit evaluation), Theorem 4 (Master theorem
  for arithmetic circuits), Corollary 4 (Computing the group operation), Corollary 5 (Hyperelliptic
  curves)) are not formalized. Point addition is encoded directly from the constraint gadgets of
  Corollary 1 (Arithmetic circuit satisfiability) instead, and a point is an identity bit and two
  `b`-bit coordinates rather than the paper's three canonical words.

## Further documentation

### Deriving Theorem 2 on paper

Only the running time is left.
* By `query_spec`, every solver call is on a network with at most
  `20 m (|E(Γ)| + C_H (ℓ + 2) + ℓ)` edges (`decompEdgeBound`), the paper's `c m s`, so it costs
  at most `T(c m s)`, for `T` nondecreasing.
* By `queries_le` (`Master.trialNet_queries_le` for one trial), a trial makes at most
  `B (m ℓ + 1)` calls, with `B = 20 K₀`,
  `K₀ = ⌊10 m L⌋ + 1` and `L < L₀ + 1` (`Master.L_bounds`). With `ℓ ≤ s` and `m ≤ s`, this is
  `poly(s) · n^{1/m}` calls.
* By `failure_le`, the number of trials until the first success is dominated by a geometric
  variable with parameter `φ(r)/(10 r)`, so its expectation is at most `10 r / φ(r)`.
* Not formalized, as in the proof of Lemma 15 (Trial cost): sampling, hashing, the
  integer kernel (`Master.primitiveKernel` is chosen from `Master.exists_primitive_dependency`;
  the paper computes it by the Smith normal form of Lemma 12), Step 5, and the
  group operations for the targets and the brute force. Lean takes those from the group law of
  `G` at no cost; the paper computes them by searches on `Γ` (footnote 8).

Together this is `poly(s, n^{1/m}) · T(c m s)`, the bound of Theorem 2 (Master theorem).

### Checking the algorithm

| Figure 7 | Lean | What to check |
|---|---|---|
| Parameters | `L₀`, `threshold`, `L`, `relationCount`, `budget` | `τ`, `K₀`, `B` as in Section 5.1.3; `n` and `r` are inputs |
| Small groups | `bruteForce` in `dlogProg` | taken iff `L₀ > n` |
| Step 1 (seed) | `ω.1 : Seed m h` | the factor bases are sets, never listed |
| Step 2 (targets, decompose, store) | `ω.2`, `collectRel` | `R_k = [u_k] P + [v_k] Q`; stops after `K₀` relations, at most `B` queries |
| Step 2 with the solver | `trialNet`: `trial` with `decProg` substituted | the oracle is a function of seed and target |
| Step 3 (matrix, fail) | `columns`, `relationMatrix` | columns tagged by slot `i`; fails unless `\|C\| < K₀` |
| Step 4 (kernel) | `primitiveKernel` | primitive, `λᵀ M = 0` over `ℤ` |
| Step 5 (extract) | `extract` | fails unless `V` is a unit of `ℤ/r` |
| Repetition | `firstSome` over `t` trials | fresh coins per trial |

### Modelling choices in detail

* **BTN** (`ECDLog/BTN/Basic.lean`). The network carries its finite vertex and edge types.
  A vertex has a finite set of incident edges and a
  predicate on full edge assignments that depends only on those edges; every edge has *at most*
  two endpoints. Free edges (fewer than two endpoints) make networks easy to compose.
  `BTN.toMultigraph` (`Multigraph.lean`) attaches degree-one terminal vertices with the
  constant-true predicate, giving the paper's multigraph form with the same edges, the same
  satisfying assignments, and degree `≤ max deg 1`.
* **Encodings** (`Encoding.lean`). An encoding adds an interface and its correctness proof
  to a `BTN`. `HasEncoding L s δ` / `HasParsimoniousEncoding L s δ`: some
  network encodes `L` with at most `s` edges and degree at most `δ`. `O(·)` claims are stated as
  `∃ C, ∀ parameters, …` with a constant uniform in every parameter (`d`, `q`, `m`, the curve,
  the seed, the target). The multiplication network keeps explicit constants.
* **Algorithms as oracle programs** (`OracleProg.lean`). The search, the decomposition oracle
  and the reduction are `OracleProg` values. Their correctness is a statement about `run`, and
  their number of calls a statement about `queries` of the same definition, for every oracle.
* **The solver** (`BTN/Solver.lean`). `ContractionSolver D` answers whether the contraction is
  positive, and is promised correct only on `D`-admissible networks: multigraphs with at least
  two edges, degree at most `D(|E|)` and at most `2 |E| + 1` vertices, which stands in for
  "polynomially many". Description length, predicate time and the time bound `T` are informal.
  The solver is a structure, not an axiom or a type class, so every theorem names the solver it
  uses; `ContractionSolver.exact` shows that one exists.
* **Groups** (`Master/`). "`G ⊆ {0,1}^ℓ`" is an `AddCommGroup G` with `[Fintype G]` and an
  injective `rep : G → Fin ℓ → Bool`. `P` may have any order `r`; targets are
  `u.val • P + v.val • Q`, so no `ZMod r`-module structure is needed.
* **Hash modulus.** As in the paper, `h` is a prime with `2^ℓ ≤ h < 2^(ℓ+1)`: the decomposition
  network, the search and the algorithm take the instance `[Fact (Master.ModulusFits ℓ h)]`, like
  `[Fact h.Prime]`. The factor-base test is then the modular-arithmetic gadget, with
  `Master.factorBaseEdges ℓ` edges and degree `Master.factorBaseDegree ℓ`.
* **Probabilities** are stated as exact counts over the finite sample space of coins: a seed and
  `B` target pairs per trial, all sampled up front, as in the paper's analysis. The paper repeats
  trials until one succeeds; Lean states the algorithm with `t` trials, and the paper's algorithm
  is the limit `t → ∞`.
* **Elliptic curves** are `EC.Points W`, an abbreviation for Mathlib's `W.toAffine.Point` with
  Mathlib's group law, for
  `W : WeierstrassCurve (ZMod p)` with `[W.IsShortNF] [W.IsElliptic]`.
  A point is stored as an identity bit and two `b`-bit coordinates (`EC.pointBits`), where the
  paper uses three canonical words. Both are injective, which is all the master theorem uses.
  Point addition is encoded directly from the constraint-system gadgets of Corollary 1 (Arithmetic
  circuit satisfiability); the paper derives it from arithmetic circuits (Corollary 4 (Computing the
  group operation)), which are not formalized.
* **Composition** (`BTN/Compose.lean`, `BTN/Gadget.lean`). Encodings are combined as
  *gadgets*: languages on their own interfaces wired to shared global positions. The
  composite has `|W| + 9 Σ sᵢ` edges and degree `δ` (for `δ ≥ 3`); it is parsimonious when
  the hidden positions are determined by the interface. Point addition, sums of points and
  decompositions are built this way from the constraint-system gadgets of Corollary 1 (Arithmetic
  circuit satisfiability).
* **Point addition.** As in the paper, the coordinates of `P₁ + P₂` are computed by a
  multiplexer `Σ σᵢ · candidateᵢ` over the five selectors. Every auxiliary value is given by a
  formula or a zero test, which makes the encoding parsimonious.

### Files

* `OracleProg.lean`: programs that query an oracle, with their result (`run`) and their queries
  (`queries`), and substitution of one oracle by programs over another (`subst`).
* `BTN/`: Boolean tensor networks (Definitions 1 and 3), composition of encodings, the
  multigraph completion, the vertex bound (`Normalize`), the contraction solver (`Solver`), and
  the search and sampling of Lemmas 1 and 18 (`Search`).
* `Encodings/`: Lemmas 2 and 8, Corollary 1 (Arithmetic circuit satisfiability).
* `Mult/`: the multiplication network of Theorem 3 (DFT, parameters, construction,
  correctness, size).
* `EC/`: point addition on `E(𝔽_p)` against Mathlib's group law.
* `Master/`, the master theorem, in the order of the paper:
  * `Basic`: the group-operation language, seeds, factor bases and their sizes
    (Lemma 9), and the specification of a decomposition oracle.
  * `Coverage`: Lemma 10.
  * `DecompNetwork`, `DecompSearch`: Lemma 11 (Decomposition search), and the decomposition
    oracle by contraction search.
  * `Algorithm`, `Reduction`: Figure 7; `Algorithm` holds one trial over
    decomposition queries, `Reduction` the whole algorithm over solver queries.
  * `TrialCorrectness`, `Extraction`: Lemma 13 (never wrong, and a
    `φ(r)/r` fraction of unit coefficients).
  * `Tail`: Markov's and Chebyshev's inequalities, counted.
  * `TrialSuccess`: Lemma 14 (Trial success).
  * `Theorem`: `t` trials and Theorem 2 (Master theorem).
  * `EllipticCurve`: Corollary 2 (Elliptic curves).

### Paper statement ↦ Lean

| Paper | Lean | Status |
|---|---|---|
| Definition 1 (Boolean Tensor Network), Definition 3 (Encoding a Language) | `ECDLog.BTN`, `BTN.contract`, `BTN.Encodes`, `BTN.EncodesParsimoniously` | done |
| Definition 2 (Contraction solver) | `ContractionSolver`, `BTN.Admissible`, `ContractionSolver.exact` | done, without the time bound |
| Lemma 1 (Finding a Word in the Language) | `BTN.searchProg`, `BTN.searchProg_spec`, `BTN.searchProg_queries` (`m + 1` calls); `BTN.restrict`, `BTN.contract_restrict_insert` (eq. (2)), `BTN.Encodes.contract_restrict_pos_iff` (eq. (3)) | proved |
| Lemma 18 (Counting and sampling) | `BTN.EncodesParsimoniously.contract_restrict_eq_ncard` (eq. (10)), `BTN.sampleProb` (eq. (11)), `BTN.EncodesParsimoniously.sampleProb_of_mem`, `sampleProb_of_notMem` | proved |
| multigraph form, polynomially many vertices | `BTN.IsMultigraph`, `BTN.toMultigraph`, `HasEncoding.hasMultigraphEncoding`; `BTN.normalize`, `BTN.card_normalize_le`, `Encoding.normalize` | proved |
| Definition 4 (Group-operation language) | `Master.groupOpLang` | done |
| Lemma 2 | `Words.add_/lt_/zero_/gatedEq_/copy_hasParsimoniousEncoding` | proved |
| Definition 6 (DFT over a ring), Lemma 3 (DFT inversion) | `IsPrincipalRoot`, `dft`, `IsPrincipalRoot.dft_dft`; convolution `dft_convolution` | proved |
| Lemma 4 (Principal root for the multiplication network) | `isPrincipalRoot_two_pow_zmod` (with `J = 4k`) | proved |
| Lemma 5 (Four-step factorization) | `dft_fourStep` | proved |
| Theorem 3 (Integer multiplication network), with Lemma 6 (Correctness) and Lemma 7 | `mulLang_hasParsimoniousEncoding`: `550 (d+1)` edges and degree `136 (d+1)^{3/4}`, with the paper's parameters (`J = 4k`, `L = k`, `ω = 2^8`) | proved |
| Lemma 8, Corollary 1 (Arithmetic circuit satisfiability) | `ModArith.add_/mul_hasParsimoniousEncoding`, `ModConstraint.lang_hasParsimoniousEncoding`, `ModConstraint.gadgets_hasParsimoniousEncoding` | proved |
| Definition 8 (Hashed factor bases) | `Master.factorBase`, `hash`, `Master.Seed` | done |
| Lemma 9 | `card_hash_lt`, `card_hash_lt_pair`, `Master.sum_factorBaseSize` (`E[N] = m L`) | proved |
| Lemma 10 (Coverage) | `Master.coverage` | proved |
| Lemma 11 (Decomposition search) | `Master.decompLang_hasMultigraphEncoding`, `Master.decompEncoding` with `_isMultigraph`, `_numEdges_le`, `_degree_le`; hash gadget `Master.factorBaseLang_hasCompactEncoding`; the search `Master.decProg`, `Master.decProg_queries`, `Master.DecompOracle.ofSolver` | proved |
| Figure 7 | see "Checking the algorithm" | defined |
| Lemma 12 (Integer kernel) | existence only: `Master.exists_primitive_dependency`, `Master.primitiveKernel_spec` | proved, without the Smith normal form |
| Lemma 13 (Extraction) | `Master.trial_sound`; `Master.card_isUnit_sum_mul` (`φ(r) r^{K-1}` unit values) | proved |
| Lemma 14 (Trial success) | `Master.trial_success` | proved |
| Lemma 15 (Trial cost) | calls `Master.trialNet_queries_le`, `Master.dlogProg_queries_le`; networks `Master.trialNet_query_spec`, `Master.dlogProg_query_spec` | proved without time |
| Theorem 2 (Master theorem) | `Master.dlog_spec` | proved without time |
| Corollary 2 (Elliptic curves) | `EC.dlog_spec`; point addition `EC.addLang_hasParsimoniousEncoding`, `EC.groupOpLang_pointWord_hasEncoding`; `EC.pointBits_injective`, `EC.muxv_eq` | proved without time |
| Definition 5 (Arithmetic circuit), Corollary 3 (Circuit evaluation), Theorem 4 (Master theorem for arithmetic circuits), Corollary 4 (Computing the group operation), Corollary 5 (Hyperelliptic curves) | — | not formalized |
| Theorem 1 (Theorem D.1 of the OpenAI document) | — | out of scope (running time) |

No declaration uses `sorry`. The main results depend only on `propext`, `Classical.choice`
and `Quot.sound` (checked during the build by `ECDLog/Verify.lean`).
