module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.GaloisModel

@[expose] public section

set_option warningAsError false

/-!
#: Galois-model setup and root data

Given finitely many algebraic coefficient families `a, c` in the algebraically closed field
`K ⊇ k = F_q(θ)`, finitely many positive ranks `R`, derivative orders `I`, and derivative
bounds `bmax`, we build a single finite Galois model `E/k` inside `K` which

* contains all `q^r`-fixed constants for `r ∈ R`,
* contains all sufficiently high Frobenius powers of the coefficients, and
* is equipped with root data `a', c'` in `E` whose images in `K` are
  `a^(p^(m-i))` and `c^(p^m)` respectively.

The exponent `m` is chosen large enough that `m - i ≥ m₀` for every `i ∈ I`, so that
`a^(p^(m-i)) ∈ E` follows from the Galois-model property.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [IsAlgClosed K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-! ### Canonical `F_q[θ]`-algebra structure on intermediate fields -/

/-- The canonical `F_q[θ]`-algebra structure on an intermediate field `E ⊆ K` of a field
`K ⊇ k = F_q(θ)`. -/
noncomputable instance instAlgebraFqXIntermediateField
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (E : IntermediateField (RatFunc Fq) K) : Algebra Fq[X] E :=
  ((algebraMap (RatFunc Fq) E).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra

/-- The canonical algebra structures form a scalar tower `F_q[θ] → k → E`. -/
noncomputable instance instIsScalarTowerIntermediateField
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (E : IntermediateField (RatFunc Fq) K) : IsScalarTower Fq[X] (RatFunc Fq) E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Existence of a finite Galois model with root data for two algebraic coefficient
families. -/
theorem exists_galois_model_with_roots
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r)
    (n : ℕ → ℕ) (I : Finset ℕ) (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IsAlgebraic (RatFunc Fq) (a r i b ν))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IsAlgebraic (RatFunc Fq) (c r i b ν)) :
    ∃ (m : ℕ) (E : IntermediateField (RatFunc Fq) K)
      (a' c' : (r : ℕ) → ℕ → ℕ → Fin (n r) → E),
      FiniteDimensional (RatFunc Fq) E ∧ IsGalois (RatFunc Fq) E ∧
      (∀ r ∈ R, ∀ x : K, x ^ qRank (Fq := Fq) r = x → x ∈ E) ∧
      (∀ r ∈ R, ∀ i ∈ I, i ≤ m) ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
        (E.val : E →ₐ[RatFunc Fq] K) (a' r i b ν) =
          (a r i b ν) ^ (p ^ (m - i))) ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
        (E.val : E →ₐ[RatFunc Fq] K) (c' r i b ν) =
          (c r i b ν) ^ (p ^ m)) := by
  classical
  let S : Finset K :=
    (R.biUnion fun r => I.biUnion fun i =>
      (Finset.range (bmax r + 1)).biUnion fun b =>
        (Finset.univ : Finset (Fin (n r))).image fun ν => a r i b ν) ∪
    (R.biUnion fun r => I.biUnion fun i =>
      (Finset.range (bmax r + 1)).biUnion fun b =>
        (Finset.univ : Finset (Fin (n r))).image fun ν => c r i b ν)
  have haS : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, a r i b ν ∈ S := by
    intro r hr i hi b hb ν
    dsimp only [S]
    refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨r, hr, i, hi, b, Nat.lt_succ_of_le hb, ν, rfl⟩
  have hcS : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, c r i b ν ∈ S := by
    intro r hr i hi b hb ν
    dsimp only [S]
    refine Finset.mem_union_right _ ?_
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨r, hr, i, hi, b, Nat.lt_succ_of_le hb, ν, rfl⟩
  have hS : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨r, hr, i, hi, b, hb, ν, rfl⟩ := by
        simpa only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_univ, true_and] using h
      exact ha r hr i hi b (by omega) ν
    · obtain ⟨r, hr, i, hi, b, hb, ν, rfl⟩ := by
        simpa only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_univ, true_and] using h
      exact hc r hr i hi b (by omega) ν
  obtain ⟨m₀, E, hEfin, hEgal, hEpow, hEconst⟩ :=
    exists_galois_model_with_rank_constants (Fq := Fq) (K := K) R hRpos S hS
  -- Choose `m` above both `m₀` and all derivative orders in `I`.
  let m : ℕ := m₀ + I.sup id
  have hIle : ∀ r ∈ R, ∀ i ∈ I, i ≤ m := by
    intro r _ i hi
    have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
    dsimp only [m]
    omega
  have hm₀_le : m₀ ≤ m := by
    dsimp only [m]
    omega
  have hsub : ∀ i ∈ I, m₀ ≤ m - i := by
    intro i hi
    have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
    dsimp only [m]
    omega
  let a' : (r : ℕ) → ℕ → ℕ → Fin (n r) → E := fun r i b ν =>
    if h : r ∈ R ∧ i ∈ I ∧ b ≤ bmax r then
      ⟨(a r i b ν) ^ (p ^ (m - i)),
        hEpow (a r i b ν) (haS r h.1 i h.2.1 b h.2.2 ν)
          (m - i) (hsub i h.2.1)⟩
    else 0
  let c' : (r : ℕ) → ℕ → ℕ → Fin (n r) → E := fun r i b ν =>
    if h : r ∈ R ∧ i ∈ I ∧ b ≤ bmax r then
      ⟨(c r i b ν) ^ (p ^ m),
        hEpow (c r i b ν) (hcS r h.1 i h.2.1 b h.2.2 ν) m hm₀_le⟩
    else 0
  refine ⟨m, E, a', c', hEfin, hEgal, hEconst, hIle, ?_, ?_⟩
  · intro r hr i hi b hb ν
    have hcond : r ∈ R ∧ i ∈ I ∧ b ≤ bmax r := ⟨hr, hi, hb⟩
    change (E.val : E →ₐ[RatFunc Fq] K)
      (if h : r ∈ R ∧ i ∈ I ∧ b ≤ bmax r then
        (⟨(a r i b ν) ^ (p ^ (m - i)),
          hEpow (a r i b ν) (haS r h.1 i h.2.1 b h.2.2 ν)
            (m - i) (hsub i h.2.1)⟩ : E)
      else 0) = (a r i b ν) ^ (p ^ (m - i))
    rw [dif_pos hcond]
    rfl
  · intro r hr i hi b hb ν
    have hcond : r ∈ R ∧ i ∈ I ∧ b ≤ bmax r := ⟨hr, hi, hb⟩
    change (E.val : E →ₐ[RatFunc Fq] K)
      (if h : r ∈ R ∧ i ∈ I ∧ b ≤ bmax r then
        (⟨(c r i b ν) ^ (p ^ m),
          hEpow (c r i b ν) (hcS r h.1 i h.2.1 b h.2.2 ν) m hm₀_le⟩ : E)
      else 0) = (c r i b ν) ^ (p ^ m)
    rw [dif_pos hcond]
    rfl

end CarlitzAxSchanuel
