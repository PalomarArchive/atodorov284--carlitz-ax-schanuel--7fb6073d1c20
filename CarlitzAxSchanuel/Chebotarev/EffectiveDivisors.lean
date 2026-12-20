module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-! # Counting effective divisors in a divisor class -/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Scaling the argument of a principal divisor by a nonzero constant does not change the
principal divisor. -/
lemma principal_mk0_eq_of_eq_algebraMap_mul (hF : IsFunctionField k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) {c : k} (h : a = algebraMap k F c * b) :
    Divisor.principal hF (Units.mk0 a ha) = Divisor.principal hF (Units.mk0 b hb) := by
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, map_zero, zero_mul] at h
    exact ha h
  have hcF : algebraMap k F c ≠ 0 := by
    intro hzero
    exact hc ((algebraMap k F).injective (by simpa using hzero))
  ext P
  rw [Divisor.coeff_principal, Divisor.coeff_principal]
  simp only [Units.val_mk0]
  rw [h, P.ord_mul hcF hb, P.ord_algebraMap, zero_add]

/-- The effective divisor `div z + D` attached to a nonzero function `z` in the Riemann–Roch
space `L(D)`. -/
noncomputable def effectiveDivisorOfMem (hF : IsFunctionField k F) (D : Divisor k F)
    (v : {v : riemannRochSpace D // v ≠ 0}) :
    {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D} :=
  let x : F := (v.1 : F)
  have hx0 : x ≠ 0 := by
    intro h
    exact v.2 (Subtype.ext h)
  let z : Fˣ := Units.mk0 x hx0
  ⟨Divisor.principal hF z + D, by
    constructor
    · rw [WeilDivisor.nonneg_iff]
      intro P
      rw [WeilDivisor.coeff_add, Divisor.coeff_principal]
      simp only [z, Units.val_mk0]
      have hmem := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp v.1.2 P
      omega
    · rw [Divisor.linearlyEquivalent_iff]
      exact ⟨z, by simp [z]⟩⟩

/-- The map from the projectivization of `L(D)` to effective divisors in the class of `D`,
descending the construction `div z + D` along scalar multiples. -/
noncomputable def projToEffectiveClass (hF : IsFunctionField k F) (D : Divisor k F) :
    Projectivization k (riemannRochSpace D) →
      {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D} :=
  Projectivization.lift (effectiveDivisorOfMem hF D) (by
    intro a b t hab
    apply Subtype.ext
    have ha0 : (a.1 : F) ≠ 0 := by
      intro h
      exact a.2 (Subtype.ext h)
    have hb0 : (b.1 : F) ≠ 0 := by
      intro h
      exact b.2 (Subtype.ext h)
    have ht0 : t ≠ 0 := by
      intro ht
      apply a.2
      have h : (a.1 : F) = 0 := by
        have := congrArg (fun w : riemannRochSpace D => (w : F)) hab
        simp only [ht, zero_smul, ZeroMemClass.coe_zero] at this
        exact this
      exact Subtype.ext h
    have hmul : (a.1 : F) = algebraMap k F t * (b.1 : F) := by
      have h := congrArg (fun w : riemannRochSpace D => (w : F)) hab
      simp only [Submodule.coe_smul] at h
      rw [h, Algebra.smul_def]
    show Divisor.principal hF (Units.mk0 (a.1 : F) ha0) + D =
      Divisor.principal hF (Units.mk0 (b.1 : F) hb0) + D
    rw [principal_mk0_eq_of_eq_algebraMap_mul hF ha0 hb0 hmul])

/-- A chosen witness for the linear equivalence of an effective divisor to `D`. -/
noncomputable def classWitness (hF : IsFunctionField k F) (D : Divisor k F)
    (A : {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}) : Fˣ :=
  Classical.choose ((Divisor.linearlyEquivalent_iff hF).mp A.2.2)

lemma classWitness_spec (hF : IsFunctionField k F) (D : Divisor k F)
    (A : {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}) :
    Divisor.principal hF (classWitness hF D A) = (A : Divisor k F) - D :=
  Classical.choose_spec ((Divisor.linearlyEquivalent_iff hF).mp A.2.2)

/-- An effective divisor in the class of `D` determines a point of `ℙ L(D)` through its
witnessing function. -/
noncomputable def effectiveClassToProj (hF : IsFunctionField k F) (D : Divisor k F)
    (A : {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}) :
    Projectivization k (riemannRochSpace D) := by
  classical
  let z := classWitness hF D A
  have hz0 : (z : F) ≠ 0 := Units.ne_zero z
  have hmem : (z : F) ∈ riemannRochSpace D := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
    intro P
    have hc := congrArg (fun E : Divisor k F => E.coeff P) (classWitness_spec hF D A)
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub] at hc
    have hA : 0 ≤ (A : Divisor k F).coeff P :=
      WeilDivisor.coeff_le_coeff A.2.1 P
    change -D.coeff P ≤ P.ord (classWitness hF D A : F)
    omega
  exact Projectivization.mk k ⟨(z : F), hmem⟩ (by
    intro h
    exact hz0 (congrArg (fun w : riemannRochSpace D => (w : F)) h))

lemma projToEffectiveClass_effectiveClassToProj (hF : IsFunctionField k F)
    (D : Divisor k F)
    (A : {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}) :
    projToEffectiveClass hF D (effectiveClassToProj hF D A) = A := by
  rw [projToEffectiveClass, effectiveClassToProj, Projectivization.lift_mk]
  apply Subtype.ext
  change Divisor.principal hF (Units.mk0 ((classWitness hF D A : F)) _) + D = _
  rw [Units.mk0_val]
  exact eq_sub_iff_add_eq.mp (classWitness_spec hF D A)

lemma effectiveClassToProj_projToEffectiveClass (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F)
    (p : Projectivization k (riemannRochSpace D)) :
    effectiveClassToProj hF D (projToEffectiveClass hF D p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [projToEffectiveClass, Projectivization.lift_mk]
    set x : F := (v : F)
    have hx0 : x ≠ 0 := by
      intro h
      exact hv (Subtype.ext h)
    set z : Fˣ := Units.mk0 x hx0
    set A : {A : Divisor k F // 0 ≤ A ∧
        (Place.orderSystem hF).LinearlyEquivalent A D} :=
      effectiveDivisorOfMem hF D ⟨v, hv⟩ with hAdef
    set w : Fˣ := classWitness hF D A with hwdef
    have hA : (A : Divisor k F) = Divisor.principal hF z + D := rfl
    have hspec : Divisor.principal hF w = (A : Divisor k F) - D :=
      classWitness_spec hF D A
    have hw : Divisor.principal hF w = Divisor.principal hF z := by
      rw [hspec, hA, add_sub_cancel_right]
    have hzero : Divisor.principal hF (w * z⁻¹) = 0 := by
      rw [Divisor.principal_mul, Divisor.principal_inv, hw]
      abel
    obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF hex (w * z⁻¹)).mp hzero
    rw [effectiveClassToProj]
    have hw0 : (w : F) ≠ 0 := Units.ne_zero w
    have hmem : (w : F) ∈ riemannRochSpace D := by
      rw [mem_riemannRochSpace_iff_neg_le_ord hw0]
      intro P
      have hc' := congrArg (fun E : Divisor k F => E.coeff P) hspec
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub] at hc'
      have hAn : 0 ≤ (A : Divisor k F).coeff P :=
        WeilDivisor.coeff_le_coeff A.2.1 P
      change -D.coeff P ≤ P.ord (w : F)
      omega
    have hv' : (⟨(w : F), hmem⟩ : riemannRochSpace D) ≠ 0 := by
      intro h
      exact hw0 (congrArg (fun u : riemannRochSpace D => (u : F)) h)
    refine (Projectivization.mk_eq_mk_iff' k ⟨(w : F), hmem⟩ v hv' hv).mpr ?_
    refine ⟨c, Subtype.ext ?_⟩
    simp only [Submodule.coe_smul]
    have hc' : algebraMap k F c = (w : F) * x⁻¹ := by
      simpa [z, Units.val_mul, Units.val_inv_eq_inv_val] using hc
    rw [Algebra.smul_def, hc']
    change (w : F) * x⁻¹ * x = (w : F)
    rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]

/-- **The projective-space count in one divisor class.** Over a finite field `k` with exact
constant field in a function field `F`, the effective divisors linearly equivalent to a
divisor `D` are in bijection with the points of `ℙ L(D)`, hence their number is
`∑_{i < ℓ(D)} |k|^i`. -/
theorem ncard_effectiveDivisors_linearlyEquivalent (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}.ncard =
      ∑ i ∈ Finset.range (Divisor.dim D), Nat.card k ^ i := by
  classical
  let S := {A : Divisor k F // 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}
  let e : Projectivization k (riemannRochSpace D) ≃ S :=
    { toFun := projToEffectiveClass hF D
      invFun := effectiveClassToProj hF D
      left_inv := effectiveClassToProj_projToEffectiveClass hF hex D
      right_inv := projToEffectiveClass_effectiveClassToProj hF D }
  rw [Set.ncard_ofPred]
  change Nat.card S = _
  rw [Nat.card_congr e.symm]
  rw [Projectivization.card_of_finrank k (riemannRochSpace D) rfl, Divisor.dim_def]

/-- **The Riemann–Roch count in one divisor class, closed form.** -/
theorem ncard_effectiveDivisors_linearlyEquivalent_eq_div (hF : IsFunctionField k F) [Finite k]
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}.ncard =
      (Nat.card k ^ Divisor.dim D - 1) / (Nat.card k - 1) := by
  rw [ncard_effectiveDivisors_linearlyEquivalent hF hex D]
  exact Nat.geomSum_eq (Finite.one_lt_card) (Divisor.dim D)

/-- **Riemann–Roch count in large degree.** For divisors of sufficiently large degree, the
number of effective divisors linearly equivalent to `D` is `∑_{i < deg D + 1 - g} |k|^i`,
where `g` is the genus. -/
theorem exists_forall_ncard_effectiveDivisors_linearlyEquivalent
    (hF : IsFunctionField k F) [Finite k] (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ D : Divisor k F, c ≤ Divisor.degree D →
      {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}.ncard =
        ∑ i ∈ Finset.range (Divisor.degree D + 1 - (genus k F : ℤ)).toNat,
          Nat.card k ^ i := by
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  refine ⟨c, fun D hD => ?_⟩
  rw [ncard_effectiveDivisors_linearlyEquivalent hF hex D]
  have hdim : (Divisor.dim D : ℤ) = Divisor.degree D + 1 - (genus k F : ℤ) := hc D hD
  have hdimNat : Divisor.dim D =
      (Divisor.degree D + 1 - (genus k F : ℤ)).toNat := by
    rw [← hdim, Int.toNat_natCast]
  rw [hdimNat]

/-- **Riemann–Roch count in large degree, closed form.** -/
theorem exists_forall_ncard_effectiveDivisors_linearlyEquivalent_eq_div
    (hF : IsFunctionField k F) [Finite k] (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ D : Divisor k F, c ≤ Divisor.degree D →
      {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}.ncard =
        (Nat.card k ^ (Divisor.degree D + 1 - (genus k F : ℤ)).toNat - 1) /
          (Nat.card k - 1) := by
  obtain ⟨c, hc⟩ := exists_forall_ncard_effectiveDivisors_linearlyEquivalent hF hex
  refine ⟨c, fun D hD => ?_⟩
  rw [hc D hD]
  exact Nat.geomSum_eq (Finite.one_lt_card) _

end CarlitzAxSchanuel.Chebotarev
