module

public import Mathlib

@[expose] public section

/-!
# Challenge: formal Ax–Schanuel for the Carlitz exponential

This file is the statement a reader should audit. It imports only Mathlib, restates verbatim
every definition that the main theorem mentions, and states the main theorem with `sorry`.
`Solution.lean` imports the full development; Comparator checks that it defines these objects
identically and proves exactly this statement, using only the standard axioms.

Objects, for a finite field `Fq` with `q` elements and `k = RatFunc Fq`:
* `Carlitz.D`: the Carlitz factorials `D_0 = 1`, `D_{h+1} = [h+1] D_h^q`, where
  `[h] = θ^{q^h} − θ`.
* `Dk a`: `D_a` as an element of `k`.
* `expCoeff m`: `D_a⁻¹` when `m = q^a`, and zero otherwise.
* `expX i`: the formal series `E(X_i) = ∑_a D_a⁻¹ X_i^{q^a}` in `C⟦X₁,…,Xₙ⟧`.
* `S 𝔭 = C⟦X₁,…,Xₙ⟧ ⧸ 𝔭`, the inputs `x 𝔭 i = X_i mod 𝔭` and outputs
  `Ex 𝔭 i = E(X_i) mod 𝔭`, and the graph `graph 𝔭 : Fin n ⊕ Fin n → Frac(S 𝔭)`.

Main theorem:
* `carlitz_ax_schanuel`: for algebraically closed `C ⊇ k` and a prime `𝔭` of
  `C⟦X₁,…,Xₙ⟧`, if the inputs `x₁,…,xₙ` are linearly independent over `k`, then for every
  `h ≤ dim S` there are `n + h` of the `2n` graph coordinates `xᵢ, E(xᵢ)` that are
  algebraically independent over `C` in `Frac(S)`.

Each section below reproduces the needed declarations of one module of the development. Lean
caches the auxiliary lemmas it creates for proofs nested in declarations, and each module starts
with an empty cache; the `run_cmd` line at the start of each section clears this cache (it adds no
declarations), so every declaration here elaborates exactly as in the development.
-/

-- Foundations.Factorial
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

namespace Carlitz

open Polynomial BigOperators

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `q` is the cardinality of the finite base field. -/
noncomputable def q (Fq : Type*) [Fintype Fq] : ℕ := Fintype.card Fq

/-- The Carlitz bracket `[h] = X^(q^h) - X` in `Fq[X]` (θ = X). -/
noncomputable def bracket (Fq : Type*) [Field Fq] [Fintype Fq] (h : ℕ) : Polynomial Fq :=
  Polynomial.X ^ (q Fq ^ h) - Polynomial.X

/-- Carlitz factorial denominator `D_0 = 1`, `D_h = [h] * D_{h-1}^q`. -/
noncomputable def D : (h : ℕ) → Polynomial Fq
  | 0 => 1
  | h + 1 => bracket Fq (h + 1) * (D h) ^ (q Fq)

end Carlitz

-- Defs
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

namespace CarlitzAxSchanuel

open Classical

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- D1. The Carlitz factorial `D_a` as an element of `k = RatFunc Fq`
(`Carlitz.D` is the polynomial version from the verified Carlitz library). -/
noncomputable def Dk (a : ℕ) : RatFunc Fq :=
  algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.D (Fq := Fq) a)

/-- D2. The coefficients of the Carlitz exponential: `D_a⁻¹` in degree `q^a`, zero otherwise.
Since `q ≥ 2`, the exponent `a` is unique; `Nat.find` picks it. -/
noncomputable def expCoeff (m : ℕ) : RatFunc Fq :=
  if h : ∃ a : ℕ, m = Fintype.card Fq ^ a then (Dk Fq (Nat.find h))⁻¹ else 0

/-- D2'. The one-variable Carlitz exponential as a formal power series over `k`. -/
noncomputable def carlitzExp : PowerSeries (RatFunc Fq) := PowerSeries.mk (expCoeff Fq)

variable {Fq}
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- D3. `E(Xᵢ) ∈ C⟦X₁,…,Xₙ⟧`, defined by coefficients: the coefficient of the monomial
`m` is `expCoeff (m i)` when `m` is supported on `{i}`, and zero otherwise. -/
noncomputable def expX {n : ℕ} (i : Fin n) : MvPowerSeries (Fin n) C := fun m =>
  if m = Finsupp.single i (m i) then algebraMap (RatFunc Fq) C (expCoeff Fq (m i)) else 0

variable (Fq) in
/-- D4. The formal family `S = C⟦X⟧ ⧸ 𝔭`. -/
abbrev S {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) := MvPowerSeries (Fin n) C ⧸ 𝔭

/-- The inputs `xᵢ = Xᵢ mod 𝔭`. -/
noncomputable def x {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (i : Fin n) :
    MvPowerSeries (Fin n) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i)

/-- The outputs `E(xᵢ) = E(Xᵢ) mod 𝔭`. -/
noncomputable def Ex {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (i : Fin n) :
    MvPowerSeries (Fin n) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭 (expX (Fq := Fq) i)

/-- D5. The graph of the family: inputs on the left, outputs on the right, viewed in
`Frac(S)` (requires `𝔭` prime). -/
noncomputable def graph {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] :
    Fin n ⊕ Fin n → FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)
  | Sum.inl i => algebraMap _ _ (x 𝔭 i)
  | Sum.inr i => algebraMap _ _ (Ex (Fq := Fq) 𝔭 i)

end CarlitzAxSchanuel

-- Main
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

namespace CarlitzAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Formal Ax–Schanuel for the Carlitz exponential.**

Let `C ⊇ k` be algebraically closed and `𝔭` a prime of `C⟦X₁,…,Xₙ⟧`, with `S = C⟦X⟧ ⧸ 𝔭`.
If the inputs `x₁,…,xₙ` are linearly independent over `k` and `h ≤ dim S`, then among the
`2n` graph coordinates `xᵢ, E(xᵢ)` there are `n + h` that are algebraically independent over `C`
in `Frac(S)`. In other words, `trdeg_C C(x, E(x)) ≥ n + dim S`. -/
theorem carlitz_ax_schanuel
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (hx : LinearIndependent (RatFunc Fq) (x 𝔭))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸ 𝔭)) :
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n + h ∧
      AlgebraicIndependent C (fun i : s => graph (Fq := Fq) 𝔭 i.1) := by
  sorry

end CarlitzAxSchanuel
