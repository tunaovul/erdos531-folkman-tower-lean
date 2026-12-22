# A tower bound for Folkman numbers (Erdős #531) in Lean 4

The Folkman number $F(k)$ is the least $N$ such that every 2-colouring of $\lbrace 1, \dots, N\rbrace$
contains a set of $k$ distinct positive integers whose nonempty subset sums are all at most $N$
and all of one colour. [Erdős problem #531](https://www.erdosproblems.com/531) asks to estimate
$F(k)$. The known lower bounds are double exponential in $k$. The upper bound we found in the
literature is A. D. Taylor's of 1981, a tower of height $4k - 3$.

This repository contains a complete Lean 4 proof, checked by Lean's kernel, of the upper bound

$$F(k) \le \mathrm{tw}_{2k-2}(2k+2) \qquad (k \ge 2),$$

where $`\mathrm{tw}_0(x) = x`$ and $`\mathrm{tw}_{h+1}(x) = 2^{\mathrm{tw}_h(x)}`$: a tower of
$`2k - 2`$ twos topped by $`2k + 2`$. This roughly halves the height of Taylor's tower, the only upper
bound we found stated in the literature. It is probably not the best that published methods give: a
2020 argument of T. Sanders seems to yield more for $`k \ge 5`$ (see
[below](#what-is-known-and-what-is-new-here)). No human expert has checked the proof, and every
ingredient of it is published. The problem itself (is $`F(k)`$ double exponential, or
does it grow like a tower?) remains open, and this repository does not answer it.

## The theorem

**Theorem.** For every $k \ge 2$ and every 2-colouring of the positive integers there is a set
$A$ of $k$ distinct positive integers with $\sum_{a \in A} a \le \mathrm{tw}_{2k-2}(2k+2)$ all
of whose nonempty subset sums have the same colour.

    def statement : Prop :=
      ∀ k : ℕ, 2 ≤ k → Forces k (tw (2 * k - 2) (2 * k + 2))

with

    def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
      ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

    def Forces (k N : ℕ) : Prop :=
      ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
        SubsetSumsMonochromatic χ A

    def tw (h x : ℕ) : ℕ := (fun y => 2 ^ y)^[h] x

`SubsetSumsMonochromatic` and `Forces` are copied verbatim from the open formal-conjectures pull
request [#8743](https://github.com/google-deepmind/formal-conjectures/pull/8743) by liuhua3251
(head commit `f87a6256f9f9506ac851503c2c37daae326514de`, file
`FormalConjectures/ErdosProblems/531.lean`), moved into the namespace `Erdos531FolkmanTower`.
They use Mathlib only.

Points to note:

- **Why `Forces` and not `F k ≤ …`.** The pull request defines `F k = sInf {N | Forces k N}`.
  In Lean, `sInf` of an empty set of natural numbers is `0`, so a statement `F k ≤ X` alone
  would hold trivially if no `N` worked, and would be weaker. `Forces k X` says directly that
  $X$ works. It implies `F k ≤ X`, and `Erdos531FolkmanTower.F_le` in
  `Erdos531FolkmanTower/Proof.lean` derives this in one line, with `F` copied from the pull
  request.
- Only the colours of $1, \dots, N$ matter, because every nonempty subset sum is positive and at
  most the total, so a colouring of all of ℕ is the same as a colouring of $\lbrace 1, \dots, N\rbrace$.
- `2 * k - 2` is natural subtraction, harmless for $k \ge 2$. The cases $k = 0, 1$ are excluded.
- The bound is useless for small $k$: for $k = 2$ it is $2^{64}$, while $F(2) = 9$. Only the
  height of the tower matters.

## What is known, and what is new here

- **Upper bound, stated.** A. D. Taylor, *Bounds for the disjoint unions theorem*, J. Combin. Theory
  Ser. A 30 (1981) 339–344, Corollary 3.4: $F(k)$ is at most a stack of $4k - 3$ threes. His
  Theorem 3.1 bounds the $r$-colour disjoint unions theorem with $t$ sets by a stack of height
  $2r(t-1)$.
- **Upper bound, implicit.** T. Sanders, *Bootstrapping partition regularity of linear systems*
  (Proc. Edinb. Math. Soc. 2020, [arXiv:1904.07581](https://arxiv.org/abs/1904.07581)), proves a
  bound $\exp\exp(r^{O(1)})$ for $r$ colours and any fixed partition regular system, Folkman's
  included. He does not state how the constant depends on $k$. By our own unrefereed reading,
  tracking it through his proof should give $F(k)$ at most a tower of bounded height, about five
  exponentials. For $k \ge 5$ that would be smaller than the bound proved here. We noticed this on
  2026-12-18, after this repository was published, and learned on 2026-12-21 that experts already
  knew that his paper gives a tower of bounded height. We have also been told that stronger bounds
  are known. We have no written source for them. So for large $k$ the bound here is not the best
  known one.
- **Lower bounds.** P. Erdős and J. Spencer (1989) proved $F(k) \ge 2^{ck^2/\log k}$, and
  J. Balogh, S. Eberhard, B. Narayanan, A. Treglown and A. Z. Wagner (2017,
  [arXiv:1703.02473](https://arxiv.org/abs/1703.02473)) proved $F(k) \ge 2^{2^{k-1}/k}$.

**Comparison.** A tower of height $`h`$ whose entries are all at least 2 is at least
$`\mathrm{tw}_h(1)`$. Since $`2k + 2 < \mathrm{tw}_{2k-1}(1)`$ for $`k \ge 2`$,

$$\mathrm{tw}_{2k-2}(2k+2) < \mathrm{tw}_{2k-2}\big(\mathrm{tw}_{2k-1}(1)\big) = \mathrm{tw}_{4k-3}(1),$$

so the bound here is smaller than Taylor's for every $k \ge 2$. In terms of height it is a tower of twos
of height $2k + O(\log^* k)$ against $4k - 3$. The gap between a double exponential and a tower is
untouched.

**Novelty.** A literature search on 2026-12-16 (arXiv, OpenAlex, Semantic Scholar, MathOverflow,
zbMATH, GitHub code, repositories and issues, erdosproblems.com, and the works citing Taylor 1981,
Johnston–Lu–Milans 2015, Gunderson–Rödl–Sidorenko 1999, Balogh et al. 2017 and
Frederickson–Yepremyan 2025) found no stated improvement of Taylor's upper bound. The value of
the result is an elementary proof that is checked in Lean. It is probably not the best bound that
published methods give (see Sanders above). It has not been checked by a human expert. Every ingredient is published, and
the argument combines them in a short way that an expert may well consider routine:

- the off-diagonal induction of Frederickson and Yepremyan (2025, Theorem 5.1), which they use for
  colourings of projective spaces over $\mathbb F_2$ and $\mathbb F_3$: build only one colour,
  find the other colour directly when the first is sparse, and otherwise find a dense cube and
  recurse inside its generators;
- density lemmas for Boolean-algebra and Hilbert cubes: T. Johnston, L. Lu and K. G. Milans,
  *Boolean algebras and Lubell functions* (J. Combin. Theory Ser. A 2015,
  [arXiv:1307.3312](https://arxiv.org/abs/1307.3312)), D. S. Gunderson, V. Rödl and
  A. Sidorenko (1999), and Szemerédi's cube lemma in the density form of Gunderson and Rödl
  (1998).

Earlier references and corrections are welcome. In particular, if Taylor's paper or later work
already contains a bound of this height, please tell us.

## The proof

The informal proof that led to the result (a Lubell-mass version of the Boolean-algebra lemma of
Johnston, Lu and Milans inside the Frederickson–Yepremyan induction, with the last step done in
the integers) and the Lean proof follow the same off-diagonal plan. The Lean proof, written
independently from the statement alone, replaces the Lubell mass by a greedy choice on a grid and
proves its own cube lemma. It goes as follows (red is `true`, blue is `false`).

1. **Configurations** (`Cfg.lean`). `Q a b n`: for every 2-colouring of the finite subsets of
   ℕ there are $`a`$ pairwise disjoint nonempty subsets of $`\lbrace 0, \dots, n-1\rbrace`$ all of whose
   nonempty unions are red, or $`b`$ such sets all of whose nonempty unions are blue. `Q_base`:
   `Q 1 b b` (either some nonempty subset of $`\lbrace 0, \dots, b-1\rbrace`$ is red, or all of them are
   blue and the $`b`$ singletons form a blue configuration).
2. **Greedy dichotomy** (`Dich.lean`). Choose $`b`$ "positions" $`p_0, \dots, p_{b-1}`$ in
   $`\lbrace 0, \dots, L-1\rbrace`$ one at a time. Either some choice makes every nonempty combination of
   positions good (blue), or at some step $`j`$ a single slice is dense: for some $`I \subseteq \{0, \dots, j-1\}`$ and earlier positions, at least $`L/2^{b-1}`$ values $`y`$ of $`p_j`$ make the
   combination $`I \cup \lbrace j\rbrace`$ bad (red).
3. **Density box lemma** (`Box.lean`). On a mixed-radix grid $`\lbrace 0, \dots, W(D, e) - 1\rbrace`$, a
   relation that holds on at least a $`2^{-e}`$ fraction of the points holds on a whole
   $`D`$-dimensional box $`u + \sum_{c \in J} s_c`$, $`J \subseteq \lbrace 0, \dots, D-1\rbrace`$, with
   superincreasing steps $`s_c`$. Each dimension costs one pair-counting step (`kst`), which turns
   density $`2^{-e}`$ into $`2^{-(2e+1)}`$, so $`W(D, e) = 2^{(e+1) 2^D - (e+1)}`$.
4. **Recursion step** (`QStep.lean`). `Q a b d → Q (a+1) b n` with
   $`n = (b + (d + W(d, b-1) + 1)^2)^2`$. A grid point is read as a set: a fixed anchor plus an
   initial segment of each of $`d`$ chains, one block of chains per position. In the sparse case
   the $`b`$ blocks are a blue configuration. In the dense case the box lemma gives a red cube: a
   base set $`B`$ and $`d`$ disjoint generators $`E_c`$ (the differences of the chain segments) with
   $`B \cup \bigcup_{c \in J} E_c`$ red for every $`J`$. Applying `Q a b d` to the colouring
   $`J \mapsto \chi(\bigcup_{c \in J} E_c)`$ gives a blue $`b`$-configuration, or a red
   $`a`$-configuration, which together with $`B`$ is a red $`(a+1)`$-configuration. This is the
   Frederickson–Yepremyan step for finite unions.
5. **Last step in the integers** (`Top.lean`). The same dichotomy is run on the $`k`$ digits of
   numbers $`\sum_i (p_i + 1)\thinspace \Omega^i`$ in base $`\Omega = W(d+1, k-1) + 1`$. Sparse case: $`k`$
   blue integers $`(p_i + 1)\Omega^i`$. Dense case: the box lemma in one digit gives
   superincreasing $`s_0, \dots, s_d`$ and a red integer cube; `Q (k-1) k d` applied to
   $`J \mapsto \chi\big((\sum_{c \in J} s_c)\thinspace \Omega^j\big)`$ gives $`k`$ blue integers, or $`k - 1`$
   red ones that together with the base of the cube are $`k`$ red integers. Superincreasing steps
   make the integers distinct. The total is at most $`(W(d+1, k-1) + 1)^k`$. Doing this step in
   the integers, rather than encoding sets as binary numbers, saves one exponential.
6. **Arithmetic** (`Tower.lean`, `Proof.lean`). Each recursion step costs two exponentials
   (`budgetQ`: the new $`n`$ plus $`k + 2`$ is at most $`2^{2^{d + k + 2}}`$), and so does the last
   step (`budgetTop`). Starting from `Q 1 k k` and taking $`k - 2`$ steps to reach
   `Q (k-1) k d` gives $`F(k) \le \mathrm{tw}_{2k-2}(2k+2)`$.

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean v4.33.1 and Mathlib
(tag `v4.33.1`).

    lake exe cache get
    lake build
    lake env lean Check.lean

`Check.lean` prints the axioms of the proof: exactly `propext`, `Classical.choice` and
`Quot.sound`. CI runs the same steps.

A port to Lean v4.35.0 and Mathlib v4.35.0, in the layout of the
[Palomar registry](https://palomar-registry.org/), is in
[erdos531-folkman-tower-palomar](https://github.com/tunaovul/erdos531-folkman-tower-palomar).

Layout: `Erdos531FolkmanTower/Statement.lean` (the statement), `Erdos531FolkmanTower/Proof.lean`
(assembly and the `F_le` corollary), and the proof development `Box.lean`, `Dich.lean`,
`Cfg.lean`, `QStep.lean`, `Top.lean`, `Tower.lean` in `Erdos531FolkmanTower/` (about 1,000 lines
in all).

## How it was made

All the work was done by AI agents (Claude models, Anthropic) in Claude Code, inside a research
harness for Erdős problems. A literature check of #531 found the upper bound unchanged since 1981
and set "a tower of smaller height" as a target. An AI agent (Claude Fable 5.2), without web
access, then found the informal proof. A separate AI session that had not written it refereed it
step by step and judged it correct, and a third session ran the novelty search above. An AI agent
drafted the Lean statement, which I approved before any proving. An AI agent (Claude Fable 5.2)
then wrote the Lean proof in about 45 minutes, given only the statement file, with the informal
proof removed from its workspace. It found its own route (the statement's comment named the
target bound and the published ingredients to credit, not the proof). Claude Opus 5.5 prepared this repository. No
human wrote the mathematics or the Lean proof. The workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public sources are searched for earlier results before anything is published.

## Credits

- B. Frederickson and L. Yepremyan, for the off-diagonal induction this transfers to finite
  unions and Folkman's theorem.
- T. Johnston, L. Lu and K. G. Milans, and D. S. Gunderson, V. Rödl and A. Sidorenko, for the
  Boolean-algebra density lemmas; E. Szemerédi and D. S. Gunderson and V. Rödl for the cube
  lemma.
- A. D. Taylor, for the previous upper bound.
- liuhua3251, for the definitions `SubsetSumsMonochromatic`, `Forces` and `F` in
  formal-conjectures pull request #8743, and
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
- Mathlib.

## References

- J. Balogh, S. Eberhard, B. Narayanan, A. Treglown, A. Z. Wagner, *An improved lower bound for
  Folkman's theorem*, Bull. Lond. Math. Soc. 49 (2017) 745–747. arXiv:1703.02473.
- J. Balogh, M. Lavrov, G. Shakan, A. Z. Wagner, *Monochromatic Hilbert cubes and arithmetic
  progressions*, Electron. J. Combin. 26(2) (2019). arXiv:1805.08938.
- P. Erdős, J. Spencer, *Monochromatic sumsets*, J. Combin. Theory Ser. A 50 (1989) 162–163.
- B. Frederickson, L. Yepremyan, *Vector space Ramsey numbers and weakly Sidorenko affine
  configurations*, Q. J. Math. 76 (2025) 77–94. arXiv:2308.13489.
- D. S. Gunderson, V. Rödl, *Extremal problems for affine cubes of integers*, Combin. Probab.
  Comput. 7 (1998) 65–79.
- D. S. Gunderson, V. Rödl, A. Sidorenko, *Extremal problems for sets forming Boolean algebras
  and complete partite hypergraphs*, J. Combin. Theory Ser. A 88 (1999) 342–367.
- T. Johnston, L. Lu, K. G. Milans, *Boolean algebras and Lubell functions*, J. Combin. Theory
  Ser. A 136 (2015) 174–183. arXiv:1307.3312.
- E. Szemerédi, *On sets of integers containing no four elements in arithmetic progression*, Acta
  Math. Acad. Sci. Hungar. 20 (1969) 89–104.
- A. D. Taylor, *Bounds for the disjoint unions theorem*, J. Combin. Theory Ser. A 30 (1981)
  339–344.
- [Erdős problem #531](https://www.erdosproblems.com/531)

## License

Apache-2.0 (`LICENSE`). The definitions `SubsetSumsMonochromatic`, `Forces` and `F` are copied
from formal-conjectures pull request #8743 (Apache-2.0, copyright The Formal Conjectures Authors).
