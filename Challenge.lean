module

public import Mathlib

@[expose] public section

/-!
# Challenge: formal Ax–Schanuel for the Carlitz exponential

This file is the statement a reader should audit. It imports only Mathlib, restates verbatim
every definition that the main theorems mention, and states the main theorems with `sorry`.
`Solution.lean` imports the full development; Comparator checks that it defines these objects
identically and proves exactly these statements, using only the standard axioms.

Objects for the ordinary Carlitz exponential, for a finite field `Fq` with `q` elements and
`k = RatFunc Fq`:
* `Carlitz.D`: the Carlitz factorials `D_0 = 1`, `D_{h+1} = [h+1] D_h^q`, where
  `[h] = θ^{q^h} − θ`.
* `Dk a`: `D_a` as an element of `k`.
* `expCoeff m`: `D_a⁻¹` when `m = q^a`, and zero otherwise.
* `expX i`: the formal series `E(X_i) = ∑_a D_a⁻¹ X_i^{q^a}` in `C⟦X₁,…,Xₙ⟧`.
* `S 𝔭 = C⟦X₁,…,Xₙ⟧ ⧸ 𝔭`, the inputs `x 𝔭 i = X_i mod 𝔭` and outputs
  `Ex 𝔭 i = E(X_i) mod 𝔭`, and the graph `graph 𝔭 : Fin n ⊕ Fin n → Frac(S 𝔭)`.

Objects for mixed ranks and coefficient hyperderivatives (section `MixedRank.Defs`):
* `Drank r a`: the Carlitz factorials for `q_r = q^r`.
* `hasseDerivRat j`: the `j`-th hyperderivative in `θ`, via the Taylor substitution `θ ↦ θ + Z`.
* `expRankCoeff r j`: the coefficients of `E_{r,j}(X) = ∑_a ∂^{[j]}(D_{r,a}⁻¹) X^{q_r^a}`.
* `Blocks`: distinct positive ranks `r_i`, widths `n_i` and maximal orders `J_i`.
* `kBlock L r`: the subfield `k_r = 𝔽_{q^r}(θ)` of `L`.
* `graphBlock B 𝔭`: inputs `x_{i,ν}` and outputs `E_{r_i,j}(x_{i,ν})` in `Frac(C⟦X⟧ ⧸ 𝔭)`.
* `blockRank B 𝔭 i`: the `k_{r_i}`-dimension of the span of the inputs of block `i`.

Main theorems:
* `carlitz_ax_schanuel`: for algebraically closed `C ⊇ k` and a prime `𝔭` of
  `C⟦X₁,…,Xₙ⟧`, if the inputs `x₁,…,xₙ` are linearly independent over `k`, then for every
  `h ≤ dim S` there are `n + h` of the `2n` graph coordinates `xᵢ, E(xᵢ)` that are
  algebraically independent over `C` in `Frac(S)`.
* `carlitz_ax_schanuel_mixed_of_linearIndependent`: for blocks whose inputs are linearly
  independent over `k_{r_i}`, there are `h + ∑_i (J_i+1) n_i` algebraically independent graph
  coordinates.
* `carlitz_ax_schanuel_mixed`: in general, there are `h + ∑_i (J_i+1) ρ_i` of them, where
  `ρ_i` is the `k_{r_i}`-rank of block `i`.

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

-- MixedRank.Defs
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `q_r = q^r`, where `q = |Fq|`. -/
def qRank (r : ℕ) : ℕ := Fintype.card Fq ^ r

/-- `D_{r,a} = ∏_{i<a} (θ^{q_r^a} - θ^{q_r^i})`, the Carlitz factorial for `q_r = q^r`,
as a polynomial over `Fq` (its coefficients lie in the prime field). -/
noncomputable def Drank : ℕ → ℕ → Polynomial Fq
  | _, 0 => 1
  | r, a + 1 => (X ^ (qRank (Fq := Fq) r ^ (a + 1)) - X) * (Drank r a) ^ qRank (Fq := Fq) r

/-- `D_{r,a}` as a rational function over `Fq(θ)`. -/
noncomputable def DrankRat (r a : ℕ) : RatFunc Fq :=
  algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a)

/-- The Taylor substitution `θ ↦ θ + Z` on polynomials, as a ring map into `RatFunc Fq⟦Z⟧`. -/
noncomputable def taylorPoly : Polynomial Fq →+* PowerSeries (RatFunc Fq) :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap Fq (RatFunc Fq)))
    (PowerSeries.C (RatFunc.X) + PowerSeries.X)

omit [Fintype Fq] in
@[simp] theorem taylorPoly_apply (P : Polynomial Fq) :
    taylorPoly (Fq := Fq) P =
      Polynomial.eval₂ (PowerSeries.C.comp (algebraMap Fq (RatFunc Fq)))
        (PowerSeries.C (RatFunc.X) + PowerSeries.X) P := rfl

omit [Fintype Fq] in
/-- Every nonzero polynomial maps to a unit of `RatFunc Fq⟦Z⟧` under `taylorPoly`
(its constant term is the nonzero rational function `P(θ)`). -/
theorem taylorPoly_isUnit {P : Polynomial Fq} (hP : P ≠ 0) : IsUnit (taylorPoly (Fq := Fq) P) := by
  classical
  have h2 : ∀ Q : Polynomial Fq,
      Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X Q =
        algebraMap (Polynomial Fq) (RatFunc Fq) Q := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
    | monomial n a => simp
  have h1 : ∀ Q : Polynomial Fq,
      PowerSeries.constantCoeff (taylorPoly (Fq := Fq) Q) =
        Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X Q := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a => simp [taylorPoly]
    | add p q hp hq =>
        calc PowerSeries.constantCoeff (taylorPoly (Fq := Fq) (p + q))
            = PowerSeries.constantCoeff (taylorPoly (Fq := Fq) p) +
                PowerSeries.constantCoeff (taylorPoly (Fq := Fq) q) := by
                rw [map_add, map_add]
          _ = Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X p +
                Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X q := by rw [hp, hq]
          _ = Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X (p + q) := by
                rw [Polynomial.eval₂_add]
    | monomial n a => simp [taylorPoly]
  rw [PowerSeries.isUnit_iff_constantCoeff, h1 P, h2 P]
  exact isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hP)

/-- The Taylor substitution `θ ↦ θ + Z` on rational functions. -/
noncomputable def taylorHom : RatFunc Fq →+* PowerSeries (RatFunc Fq) := by
  classical
  letI : Algebra (Polynomial Fq) (PowerSeries (RatFunc Fq)) :=
    (taylorPoly (Fq := Fq)).toAlgebra
  exact IsLocalization.lift (M := nonZeroDivisors (Polynomial Fq))
    (S := RatFunc Fq) (g := taylorPoly (Fq := Fq))
    (fun y => taylorPoly_isUnit (nonZeroDivisors.ne_zero y.2))

/-- The `j`-th coefficient hyperderivative `∂^{[j]} c`: the coefficient of `Z^j` in
`c(θ + Z)`. -/
noncomputable def hasseDerivRat (j : ℕ) (c : RatFunc Fq) : RatFunc Fq :=
  (taylorHom (Fq := Fq) c).coeff j

/-- The coefficient of `X^m` in `E_{r,j}(X) = ∑_{a≥0} (∂^{[j]} D_{r,a}^{-1}) X^{q_r^a}`. -/
noncomputable def expRankCoeff (r j m : ℕ) : RatFunc Fq := by
  classical
  exact if h : ∃ a : ℕ, m = qRank (Fq := Fq) r ^ a then
    hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (Nat.find h))⁻¹
  else 0

/-- The one-variable exponential series `E_{r,j}(X)`. -/
noncomputable def expRankSeries (r j : ℕ) : PowerSeries (RatFunc Fq) :=
  PowerSeries.mk (expRankCoeff (Fq := Fq) r j)

/-- Data of finitely many blocks: positive distinct ranks `r`, tuple widths `n_r`, and maximal
derivative orders `J_r`. -/
structure Blocks where
  num : ℕ
  num_pos : 0 < num
  rank : Fin num → ℕ
  rank_pos : ∀ i, 0 < rank i
  rank_injective : Function.Injective rank
  width : Fin num → ℕ
  order : Fin num → ℕ

namespace Blocks

variable (B : Blocks)

/-- Input coordinates: `(i, ν)` for block `i` and `ν < n_i`. -/
abbrev InputIdx : Type := Σ i : Fin B.num, Fin (B.width i)

/-- Output coordinates: `(i, j, ν)` with `j ≤ J_i`. -/
abbrev OutputIdx : Type := Σ i : Fin B.num, Fin (B.order i + 1) × Fin (B.width i)

/-- Total number of input coordinates. -/
def totalInputs : ℕ := ∑ i : Fin B.num, B.width i

/-- Total number of output coordinates. -/
def totalOutputs : ℕ := ∑ i : Fin B.num, (B.order i + 1) * B.width i

/-- Weight `w_i = J_i + 1` of block `i`. -/
def weight (i : Fin B.num) : ℕ := B.order i + 1

theorem card_inputIdx : Fintype.card (InputIdx B) = B.totalInputs := by
  simp [InputIdx, totalInputs, Fintype.card_sigma]

theorem card_outputIdx : Fintype.card (OutputIdx B) = B.totalOutputs := by
  simp [OutputIdx, totalOutputs, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    mul_comm]

/-- A fixed equivalence between input coordinates and `Fin (totalInputs B)`. -/
noncomputable def inputEquiv : InputIdx B ≃ Fin B.totalInputs :=
  Fintype.equivFinOfCardEq B.card_inputIdx

/-- A fixed equivalence between output coordinates and `Fin (totalOutputs B)`. -/
noncomputable def outputEquiv : OutputIdx B ≃ Fin B.totalOutputs :=
  Fintype.equivFinOfCardEq B.card_outputIdx

end Blocks

/-- The subfield `k_r = F_{q^r}(θ)` of any field `L ⊇ k`, realized as the subfield generated
by the image of `k = F_q(θ)` and the roots of `X^{q^r} - X`. -/
noncomputable def kBlock (L : Type*) [Field L] [Algebra (RatFunc Fq) L] (r : ℕ) : Subfield L :=
  Subfield.closure (Set.range (algebraMap (RatFunc Fq) L) ∪
    {y : L | y ^ (qRank (Fq := Fq) r) = y})

/-- A single variable's `E_{r,j}` series in the multivariate power series ring. -/
noncomputable def expXRank (C : Type*) [Field C] [Algebra (RatFunc Fq) C] {N : ℕ}
    (v : Fin N) (r j : ℕ) : MvPowerSeries (Fin N) C := fun m =>
  if m = Finsupp.single v (m v) then
    algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (m v))
  else 0

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The input coordinate in `S = C⟦X⟧/𝔭` attached to `a : InputIdx B`. -/
noncomputable def xBlock (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    (a : Blocks.InputIdx B) : MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭 (MvPowerSeries.X (B.inputEquiv a))

/-- The output coordinate in `S = C⟦X⟧/𝔭` attached to `o = (i, j, ν)`. -/
noncomputable def outputBlock (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    (o : Blocks.OutputIdx B) : MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭
    (expXRank (Fq := Fq) C (B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B)) (B.rank o.1) o.2.1)

/-- The block graph in `Frac(S)`. -/
noncomputable def graphBlock (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    [𝔭.IsPrime] :
    (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  | Sum.inl a => algebraMap _ _ (xBlock B 𝔭 a)
  | Sum.inr o => algebraMap _ _ (outputBlock (Fq := Fq) B 𝔭 o)

/-- The rank `ρ_i` of block `i`: the dimension over `k_{r_i}` of the span of its inputs. -/
noncomputable def blockRank (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    [𝔭.IsPrime] (i : Fin B.num) : ℕ := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let k := kBlock (Fq := Fq) L (B.rank i)
  let v : Fin (B.width i) → L := fun ν => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)
  let S : Submodule k L := Submodule.span k (Set.range v)
  haveI : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range v)
  exact Module.finrank k S

end CarlitzAxSchanuel

-- MixedRank.Main
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}

namespace CarlitzAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Formal Ax–Schanuel, mixed ranks, independent blocks.**

Let `C ⊇ k = 𝔽_q(θ)` be algebraically closed, `𝔭` a prime of `C⟦X₁,…,X_N⟧` (one variable for
each input coordinate of the blocks `B`) and `S = C⟦X⟧ ⧸ 𝔭`. If the inputs of every block `i`
are linearly independent over `k_{r_i} = 𝔽_{q^{r_i}}(θ)`, then for every `h ≤ dim S` there are
`h + ∑_i (J_i+1) n_i` graph coordinates among `x_{i,ν}` and `E_{r_i,j}(x_{i,ν})` (`0 ≤ j ≤ J_i`)
that are algebraically independent over `C` in `Frac(S)`. -/
theorem carlitz_ax_schanuel_mixed_of_linearIndependent
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (hx : ∀ i : Fin B.num,
      LinearIndependent (kBlock (Fq := Fq)
        (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) (B.rank i))
        (fun ν : Fin (B.width i) => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.OutputIdx B),
      s.card = h + B.totalOutputs ∧
      AlgebraicIndependent C (fun j : s => graphBlock (Fq := Fq) B 𝔭 j.1) := by
  sorry

/-- **Formal Ax–Schanuel, mixed ranks and coefficient hyperderivatives.**

The same setting with no independence hypothesis. With the block ranks
`ρ_i = dim_{k_{r_i}} Span_{k_{r_i}}(x_{i,1},…,x_{i,n_i})`, for every `h ≤ dim S` there are
`h + ∑_i (J_i+1) ρ_i` graph coordinates that are algebraically independent over `C` in `Frac(S)`.
In other words, `trdeg_C C(graph) ≥ dim S + ∑_i (J_i+1) ρ_i`. -/
theorem carlitz_ax_schanuel_mixed
    (B : Blocks)
    {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.OutputIdx B),
      s.card = h + ∑ i : Fin B.num, B.weight i * blockRank (Fq := Fq) B 𝔭 i ∧
      AlgebraicIndependent C (fun j : s => graphBlock (Fq := Fq) B 𝔭 j.1) := by
  sorry

end CarlitzAxSchanuel
