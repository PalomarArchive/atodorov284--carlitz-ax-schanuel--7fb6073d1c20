# Ax-Schanuel for the Carlitz Exponential

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25477399.svg)](https://doi.org/10.5281/zenodo.25477399)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000106.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000106&version=1)

This repository contains a Lean 4 / Mathlib formalization of the Ax-Schanuel
inequality for the ordinary Carlitz exponential.

The proof is unconditional under the hypotheses below. Lean verifies the main theorem
using only `propext`, `Classical.choice`, and `Quot.sound`. The proof development
contains no `sorry`.

The formalization was machine-verified at commit `cf6b83a` and registered in
[Palomar as entry PALOMAR-2026-12-20-000106, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000106&version=1).

## Motivation

Ax (1971) proved a functional version of Schanuel's conjecture in characteristic
zero. It bounds the transcendence degree of functions together with their
exponentials, limiting the algebraic relations that can persist along a family.

For a prime power $q$, let $\mathbb{F}_q$ be the finite field with $q$ elements, and put
$A = \mathbb{F}_q[\theta]$ and $k = \mathbb{F}_q(\theta)$. The **Carlitz
exponential** is the formal power series over $k$

$$
e_C(z) = \sum_{h \geq 0} \frac{z^{q^h}}{D_h}, \qquad D_0 = 1, \qquad
D_h = \prod_{j=0}^{h-1} \bigl(\theta^{q^h} - \theta^{q^j}\bigr) \quad (h \geq 1),
$$

where $D_h \in A$ are the Carlitz factorials. The Carlitz module is the simplest
Drinfeld module. Kowalski (2024, §3) surveys earlier transcendence results for
Drinfeld exponentials and notes the absence of a full Ax-Schanuel theorem for
them at the time. Binyamini et al. (2026) prove an Ax-Schanuel theorem for the
Drinfeld modular $j$-function in odd characteristic.

The result here gives a formal Ax-Schanuel bound for the Carlitz exponential in
every positive characteristic. It controls algebraic relations on the graph of
the exponential. Brownawell and Masser (2022) study unlikely intersections for
curves in products of the same module.

## The theorem

Let $C \supseteq k$ be algebraically closed, and let $\mathfrak{p}$ be a prime
ideal of $C[[X_1, \ldots, X_n]]$. Put

$$
S = C[[X_1, \ldots, X_n]] / \mathfrak{p},
\qquad x_i = X_i \bmod \mathfrak{p}.
$$

**Theorem.** If $x_1, \ldots, x_n$ are linearly independent over $k$, then

$$
\mathrm{trdeg}_C C\bigl(x_1, \ldots, x_n, e_C(x_1), \ldots, e_C(x_n)\bigr)
\geq n + \dim S.
$$

Equivalently, for every natural number $d \leq \dim S$, one can choose $n+d$ of the
$2n$ graph coordinates $x_i, e_C(x_i)$ that are algebraically independent over $C$ in
the fraction field of $S$. Taking $d = \dim S$ gives the displayed inequality.
For $n=1$ and $\mathfrak{p}=(0)$, it says that $X_1$ and $e_C(X_1)$ are algebraically
independent over $C$.

The prime ideal $\mathfrak{p}$ can define a singular germ, and $q$ can be a power of
any prime. Here $e_C(x_i)$ is the image in $S$ of the formal series $e_C(X_i)$,
which Lean constructs coefficient by coefficient before taking the quotient.

Lean proves the finite-subset formulation as `CarlitzAxSchanuel.carlitz_ax_schanuel`
in [`Main.lean`](CarlitzAxSchanuel/Main.lean).
The proof combines a differential bound with an arithmetic rank condition on the
Carlitz exponential. The development proves the prime-count estimate it needs
by a function-field Chebotarev argument in
[`FrobeniusCountCofinal.lean`](CarlitzAxSchanuel/Chebotarev/FrobeniusCountCofinal.lean).

## Verification

Run the following from the repository root. The toolchain and dependencies are
pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

## References

- Ax, J. (1971). On Schanuel’s conjectures. *Annals of Mathematics, 93*(2), 252-268. [doi:10.2307/1970774](https://doi.org/10.2307/1970774)
- Binyamini, G., Novikov, D., & Saettone, F. M. (2026). *Ax-Schanuel for the Drinfeld $j$-function* [Preprint]. arXiv. [arXiv:2609.37595](https://arxiv.org/abs/2609.37595)
- Brownawell, W. D., & Masser, D. (2022). Unlikely intersections for curves in products of Carlitz modules. *Mathematische Zeitschrift, 302*(1), 1-45. [doi:10.1007/s00209-022-03039-y](https://doi.org/10.1007/s00209-022-03039-y)
- Kowalski, P. (2024). Positive characteristic Ax-Schanuel. *Model Theory, 3*(2), 685-700. [doi:10.2140/mt.2024.3.685](https://doi.org/10.2140/mt.2024.3.685)

## Citation and license

Citation metadata are available in [`CITATION.cff`](CITATION.cff).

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
development and takes responsibility for it. The review and provenance are recorded
in [`formalization.yaml`](formalization.yaml).
