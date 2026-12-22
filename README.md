# Ax–Schanuel for the Carlitz Exponential

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25477399.svg)](https://doi.org/10.5281/zenodo.25477399)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000106.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000106&version=1)

This repository contains a Lean 4 / Mathlib formalization of a formal Ax–Schanuel theorem
for the Carlitz exponential. It also covers the exponentials of the rank-one Drinfeld
modules $\theta X + X^{q^r}$ for several values of $r$ at once, together with their
hyperderivatives in $\theta$.

All proofs are unconditional and contain no `sorry`. Each main theorem depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`. The function-field Chebotarev
estimate that the proof needs is also proved here.

> **Status.** Version 0.1 (the ordinary Carlitz exponential) was machine-verified at commit
> `cf6b83a` and registered in Palomar as
> [entry PALOMAR-2026-12-20-000106, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000106&version=1).
> Version 0.2 adds the theorem for mixed ranks and hyperderivatives, and has not yet been
> registered.

## Background

Schanuel's conjecture predicts that for $\mathbb{Q}$-linearly independent complex numbers
$z_1, \ldots, z_n$,

$$
\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}\bigl(z_1, \ldots, z_n, e^{z_1}, \ldots, e^{z_n}\bigr) \geq n.
$$

Ax (1971) proved the analogue for power series. If $f_1, \ldots, f_n \in \mathbb{C}[[t_1, \ldots, t_m]]$
have no constant term and are $\mathbb{Q}$-linearly independent, then

$$
\mathrm{trdeg}_{\mathbb{C}} \mathbb{C}\bigl(f_1, \ldots, f_n, e^{f_1}, \ldots, e^{f_n}\bigr) \geq n + \mathrm{rank}\bigl(\partial f_i / \partial t_j\bigr).
$$

Statements of this type are now available for many uniformizing maps in characteristic zero,
and they are a central input to the o-minimal approach to unlikely intersections.

In positive characteristic, the exponential function is replaced by the exponential of a
Drinfeld module. For a prime power $q$, let $\mathbb{F}_q$ be the field with $q$ elements, and put
$A = \mathbb{F}_q[\theta]$ and $k = \mathbb{F}_q(\theta)$. The **Carlitz exponential** is the
power series over $k$

$$
e_C(z) = \sum_{h \geq 0} \frac{z^{q^h}}{D_h}, \qquad D_0 = 1, \qquad
D_h = \prod_{j=0}^{h-1} \bigl(\theta^{q^h} - \theta^{q^j}\bigr) \quad (h \geq 1).
$$

It is additive and $\mathbb{F}_q$-linear, and $e_C'(z) = 1$. The second property is why Ax's
differential method does not apply directly: the derivative of the exponential carries no
information. Kowalski (2024, §3) surveys what is known for Drinfeld exponentials and notes
that no full Ax–Schanuel theorem for them was available. Binyamini, Novikov and Saettone
(2026) prove Ax–Schanuel for the Drinfeld modular $j$-function in odd characteristic. They
name the case of the Drinfeld exponential as a step towards Zilber–Pink for powers of the
Carlitz module. Brownawell and Masser (2022) study unlikely intersections for curves in such
powers.

## Main results

Throughout, $C \supseteq k$ is an algebraically closed field, $\mathfrak{p}$ is a prime
ideal of $C[[X_1, \ldots, X_N]]$, and

$$
S = C[[X_1, \ldots, X_N]] / \mathfrak{p}, \qquad x_i = X_i \bmod \mathfrak{p}.
$$

The power series $e_C(X_i)$ has coefficients in $k \subseteq C$, and $e_C(x_i)$ denotes its
image in $S$. The prime $\mathfrak{p}$ may define a singular germ, and $q$ may be a power of
any prime.

### The Carlitz exponential

**Theorem 1.** If $x_1, \ldots, x_n$ are linearly independent over $k$, then

$$
\mathrm{trdeg}_C\, C\bigl(x_1, \ldots, x_n, e_C(x_1), \ldots, e_C(x_n)\bigr) \geq n + \dim S.
$$

For $n = 1$ and $\mathfrak{p} = (0)$, this says that $X_1$ and $e_C(X_1)$ are algebraically
independent over $C$.

### Several ranks and hyperderivatives

For $r \geq 1$ put $q_r = q^r$, and let

$$
D_{r,a} = \prod_{j=0}^{a-1} \bigl(\theta^{q_r^a} - \theta^{q_r^j}\bigr),
\qquad
e_r(z) = \sum_{a \geq 0} \frac{z^{q_r^a}}{D_{r,a}}.
$$

This is the exponential of the Drinfeld module $\theta X + X^{q^r}$ over $\mathbb{F}_{q^r}(\theta)$,
and $e_1 = e_C$. For $j \geq 0$, let $\partial^{[j]}$ be the $j$-th hyperderivative in
$\theta$: $\partial^{[j]} c$ is the coefficient of $Z^j$ in $c(\theta + Z)$. Put

$$
E_{r,j}(z) = \sum_{a \geq 0} \partial^{[j]}\bigl(D_{r,a}^{-1}\bigr)\, z^{q_r^a},
$$

so that $E_{r,0} = e_r$. Write $k_r = \mathbb{F}_{q^r}(\theta)$, viewed inside the fraction
field of $S$.

**Theorem 2.** Let $r_1, \ldots, r_m$ be distinct positive integers. For each $i$, let
$J_i \geq 0$ and let $x_{i,1}, \ldots, x_{i,n_i}$ be a block of the coordinates of $S$
(the blocks together use each $x_\ell$ exactly once). Let $\rho_i$ be the dimension of the
$k_{r_i}$-span of $x_{i,1}, \ldots, x_{i,n_i}$. Then

$$
\mathrm{trdeg}_C\, C\bigl(x_{i,\nu},\ E_{r_i,j}(x_{i,\nu}) : 1 \leq i \leq m,\ 1 \leq \nu \leq n_i,\ 0 \leq j \leq J_i\bigr)
\geq \dim S + \sum_{i=1}^{m} (J_i + 1)\, \rho_i .
$$

Theorem 1 is the case $m = 1$, $r_1 = 1$, $J_1 = 0$. Lean states and proves it separately,
with the classical definition of $e_C$.

### Lean statements

Each theorem is stated in a finite-subset form: for every $h \leq \dim S$, some $h + (\cdots)$
of the graph coordinates are algebraically independent over $C$ in the fraction field of $S$.
Taking $h = \dim S$ gives the transcendence-degree bounds above.

| Result | Lean declaration | File |
|---|---|---|
| Theorem 1 | `CarlitzAxSchanuel.carlitz_ax_schanuel` | [`Main.lean`](CarlitzAxSchanuel/Main.lean) |
| Theorem 2 | `CarlitzAxSchanuel.carlitz_ax_schanuel_mixed` | [`MixedRank/Main.lean`](CarlitzAxSchanuel/MixedRank/Main.lean) |
| Theorem 2, blocks independent over $k_{r_i}$ (so $\rho_i = n_i$) | `CarlitzAxSchanuel.carlitz_ax_schanuel_mixed_of_linearIndependent` | [`MixedRank/Main.lean`](CarlitzAxSchanuel/MixedRank/Main.lean) |

[`Challenge.lean`](Challenge.lean) restates the three theorems and every definition they use,
importing only Mathlib.

## Outline of the proof

1. **Reduction to a rank condition.** An additive power series $f$ acts as a skew series
   $\sum_t c_t \tau^t$ in the Frobenius $\tau$. A differential argument, applied to the
   initial forms of the coordinates, shows that the transcendence bound follows once the
   operator matrix of the exponentials satisfies a rank condition over the skew Laurent
   series field $C((\tau))$. See [`Core/Forward.lean`](CarlitzAxSchanuel/Core/Forward.lean),
   [`Bridge/`](CarlitzAxSchanuel/Bridge) and
   [`MixedRank/Components.lean`](CarlitzAxSchanuel/MixedRank/Components.lean).
2. **Separation of principal parts.** The rank condition is verified arithmetically. A
   relation among the exponentials yields, at primes of $A$ of large degree, principal
   parts that would have to cancel. For a single rank the pole comes from the factorial
   $D_h$. For mixed ranks and hyperderivatives, local jets of the coefficients separate
   the contributions of different ranks and orders. See
   [`Arithmetic/`](CarlitzAxSchanuel/Arithmetic) and
   [`MixedRank/Arithmetic/`](CarlitzAxSchanuel/MixedRank/Arithmetic).
3. **Counting primes.** The cancellation can only happen at a set of primes that is too
   small. This is shown with a lower bound for primes of degree $N$ with prescribed
   Frobenius in a finite Galois extension of $k$, along infinitely many $N$. The bound is
   proved in [`Chebotarev/`](CarlitzAxSchanuel/Chebotarev) by twisting and counting points
   on curves via their zeta functions
   ([`FrobeniusCountCofinal.lean`](CarlitzAxSchanuel/Chebotarev/FrobeniusCountCofinal.lean)).

## Repository layout

| Path | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json) | Self-contained statements and the configuration for Comparator |
| [`CarlitzAxSchanuel/Defs.lean`](CarlitzAxSchanuel/Defs.lean), [`Main.lean`](CarlitzAxSchanuel/Main.lean) | Definitions and statement of Theorem 1 |
| [`CarlitzAxSchanuel/Foundations/`](CarlitzAxSchanuel/Foundations) | Carlitz factorials |
| [`CarlitzAxSchanuel/Skew/`](CarlitzAxSchanuel/Skew) | Skew power series in the Frobenius |
| [`CarlitzAxSchanuel/Core/`](CarlitzAxSchanuel/Core), [`Bridge/`](CarlitzAxSchanuel/Bridge), [`Field/`](CarlitzAxSchanuel/Field), [`Specialization/`](CarlitzAxSchanuel/Specialization) | Reduction of the transcendence bound to the rank condition |
| [`CarlitzAxSchanuel/Arithmetic/`](CarlitzAxSchanuel/Arithmetic) | Rank condition for the Carlitz exponential |
| [`CarlitzAxSchanuel/Chebotarev/`](CarlitzAxSchanuel/Chebotarev) | Prime counts with prescribed Frobenius |
| [`CarlitzAxSchanuel/MixedRank/`](CarlitzAxSchanuel/MixedRank) | Definitions, reduction and rank condition for Theorem 2 |
| [`scripts/`](scripts) | Axiom printout and a local Challenge/Solution check |

The development has about 71,000 lines of Lean: about 33,000 in `MixedRank/` and
17,000 in `Chebotarev/`.

## Verification

The toolchain (Lean v4.36.0) and dependencies (Mathlib and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti)) are pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).
Run from the repository root:

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command prints, for each main theorem,

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check that the development proves exactly the statements in `Challenge.lean`:

```bash
lake build Challenge Solution
scripts/check-challenge.sh
```

This script is a quick local stand-in for Comparator. The authoritative sandboxed
Comparator run is in the [Palomar workflow](.github/workflows/palomar.yml).

## References

- Ax, J. (1971). On Schanuel's conjectures. *Annals of Mathematics, 93*(2), 252–268. [doi:10.2307/1970774](https://doi.org/10.2307/1970774)
- Binyamini, G., Novikov, D., & Saettone, F. M. (2026). *Ax–Schanuel for the Drinfeld $j$-function* [Preprint]. [arXiv:2609.37595](https://arxiv.org/abs/2609.37595)
- Brownawell, W. D., & Masser, D. (2022). Unlikely intersections for curves in products of Carlitz modules. *Mathematische Zeitschrift, 302*(1), 1–45. [doi:10.1007/s00209-022-03039-y](https://doi.org/10.1007/s00209-022-03039-y)
- Kowalski, P. (2024). Positive characteristic Ax–Schanuel. *Model Theory, 3*(2), 685–700. [doi:10.2140/mt.2024.3.685](https://doi.org/10.2140/mt.2024.3.685)
- Rosen, M. (2002). *Number Theory in Function Fields*. Graduate Texts in Mathematics 210, Springer. [doi:10.1007/978-1-4757-6046-0](https://doi.org/10.1007/978-1-4757-6046-0)

## Citation and license

Citation metadata are in [`CITATION.cff`](CITATION.cff).

```bibtex
@software{todorov2026carlitzaxschanuel,
  author = {Todorov, Aleksandar},
  title  = {Ax-Schanuel for the {Carlitz} Exponential},
  year   = {2026},
  url    = {https://github.com/atodorov284/carlitz-ax-schanuel}
}
```

The project is licensed under [Apache-2.0](LICENSE).
AI agents wrote the Lean code under human direction. The author reviewed the
development and takes responsibility for it. The review history and provenance are
recorded in [`formalization.yaml`](formalization.yaml).
