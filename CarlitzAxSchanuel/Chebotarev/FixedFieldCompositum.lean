module

public import CarlitzAxSchanuel.Chebotarev.FixedFieldConstants
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

set_option linter.style.haveILetI false

/-! # The compositum of the fixed field `T` with `D(θ)` (T03b)

Let `L = K · D(θ)` be the twist compositum with `D = F_{q^n}`, and let `Δ` be an
`F_q(θ)`-automorphism of `L` whose restriction to `D` is the `q^a`-Frobenius (with `a ∣ n`)
and whose order is `n / a`. Let `T = L ^ <Δ>` and let `Dθ` be the image of `D(θ)` in `L`.
This file proves:

- the restriction of `Gal(L/T)` to `D(θ)` has trivial kernel, i.e.
  `fixingSubgroup T ⊓ fixingSubgroup Dθ = ⊥` (T03b-1);
- `T ⊔ Dθ = ⊤`, i.e. `L = T · D` (T03b-2).
-/

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **T03b-1.** The kernel of the restriction `Gal(L/T) → Gal(D(θ)/F_q(θ))` is trivial.
Here `T = L ^ <Δ>` and `Dθ = D(θ)` inside `L`; any `F_q(θ)`-automorphism of `L` fixing both
`T` and `Dθ` is the identity, because its action on `D` is an integral power of the
`q^a`-Frobenius, whose order is `n / a = order(Δ)`. -/
theorem fixingSubgroup_fixedField_inf_twistRational_eq_bot
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    let Dθ : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange
    (IntermediateField.fixingSubgroup T) ⊓ (IntermediateField.fixingSubgroup Dθ) = ⊥ := by
  classical
  intro T Dθ
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  let k := RatFunc Fq
  let g : Gal(D/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq D
  let h : Gal(D/Fq) := g ^ a
  have hpos : ∀ e : ℕ, ∀ d : D,
      (Δ ^ e) (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K ((h ^ e) d) := by
    intro e
    induction e with
    | zero => intro d; simp
    | succ e ih =>
      intro d
      rw [pow_succ, AlgEquiv.mul_apply]
      have hΔd : Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
          twistConstantsToCompositum (Fq := Fq) p n K (h d) := by
        simpa [h, g] using hΔD d
      rw [hΔd, ih (h d)]
      rw [pow_succ, AlgEquiv.mul_apply]
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have ha_ne : a ≠ 0 := Nat.ne_of_gt ha_pos
  have hord_g : orderOf g = n := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, finrank_twistConstants]
  have hord_h : orderOf h = n / a := by
    rw [orderOf_pow_of_dvd ha_ne (by rw [hord_g]; exact hdvd), hord_g]
  have hm_pos : 0 < n / a :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hdvd) ha_pos
  apply le_antisymm ?_ bot_le
  intro σ hσ
  rw [Subgroup.mem_inf] at hσ
  obtain ⟨hσT, hσD⟩ := hσ
  have hfixT : IntermediateField.fixingSubgroup T = Subgroup.zpowers Δ := by
    simpa [T] using IntermediateField.fixingSubgroup_fixedField
      (F := k) (E := L) (H := Subgroup.zpowers Δ)
  rw [hfixT] at hσT
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσT
  have hfixD : ∀ d : D,
      (twistConstantsToCompositum (Fq := Fq) p n K d) ∈
        (Dθ : Set L) := by
    intro d
    exact ⟨algebraMap D (twistRational (Fq := Fq) p n) d, rfl⟩
  have hDθfix : ∀ d : D,
      (Δ ^ z) (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K d := by
    intro d
    have hmem := hσD
    rw [IntermediateField.mem_fixingSubgroup_iff] at hmem
    exact hmem _ (hfixD d)
  let r : ℤ := z % (orderOf Δ : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hr_lt : r < orderOf Δ := Int.emod_lt_of_pos z (by omega)
  let e : ℕ := r.toNat
  have he_cast : (e : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have he_lt : e < n / a := by
    have : r < (n / a : ℤ) := by simpa [hord] using hr_lt
    omega
  have hΔz : Δ ^ z = Δ ^ e := by
    rw [← zpow_mod_orderOf Δ z]
    change Δ ^ r = Δ ^ e
    rw [← he_cast, zpow_natCast]
  have hpowfix : ∀ d : D, (h ^ e) d = d := by
    intro d
    have h1 : (Δ ^ z) (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K d := hDθfix d
    rw [hΔz, hpos e d] at h1
    exact twistConstantsToCompositum_injective (Fq := Fq) p n K h1
  have hhpow : h ^ e = 1 := by
    ext d
    exact hpowfix d
  have hdvd_e : n / a ∣ e := by
    rw [← hord_h]
    exact orderOf_dvd_iff_pow_eq_one.mpr hhpow
  have he_zero : e = 0 := by
    by_contra hne
    have hle : n / a ≤ e := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_e
    omega
  have hΔz1 : Δ ^ z = 1 := by
    rw [hΔz, he_zero]
    simp
  exact hΔz1

/-- **T03b-2.** The fixed field `T = L ^ <Δ>` together with the constant extension `D(θ)`
generates the full twist compositum `L = K · D(θ)`:
`T ⊔ Dθ = ⊤`. -/
theorem fixedField_sup_twistRational_eq_top
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (a : ℕ) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a) d))
    (hord : orderOf Δ = n / a) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    let Dθ : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange
    T ⊔ Dθ = ⊤ := by
  classical
  intro T Dθ
  let L := twistCompositum (Fq := Fq) p n K
  let k := RatFunc Fq
  haveI : IsGalois k L := isGalois_twistCompositum (Fq := Fq) p n K
  have hker : T.fixingSubgroup ⊓ Dθ.fixingSubgroup = ⊥ :=
    fixingSubgroup_fixedField_inf_twistRational_eq_bot (Fq := Fq) p n K a hdvd Δ hΔD hord
  have hfix : (T ⊔ Dθ).fixingSubgroup = ⊥ := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact hker
  have htop := IsGalois.fixedField_fixingSubgroup (F := k) (E := L) (T ⊔ Dθ)
  rw [hfix, IntermediateField.fixedField_bot] at htop
  exact htop.symm

end CarlitzAxSchanuel.Chebotarev
