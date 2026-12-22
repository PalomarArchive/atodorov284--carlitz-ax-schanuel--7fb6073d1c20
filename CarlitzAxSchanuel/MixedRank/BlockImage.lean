module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Image of `kBlock` under a constant-field extension
-/

namespace CarlitzAxSchanuel

open Polynomial
open scoped IntermediateField

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The algebra map from a constant field to an extension field is injective. -/
theorem algebraMap_C_L_injective {C L : Type*} [Field C] [Field L] [Algebra C L] :
    Function.Injective (algebraMap C L) :=
  RingHom.injective _

/-- For an algebraically closed constant field `C` and `0 < r`, the image of
`kBlock C r` under `C → L` equals `kBlock L r`. -/
theorem kBlock_image_eq {C L : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    [Field L] [Algebra (RatFunc Fq) L] [Algebra C L]
    [IsScalarTower (RatFunc Fq) C L]
    (r : ℕ) (hr : 0 < r) :
    (kBlock (Fq := Fq) C r).map (algebraMap C L) = kBlock (Fq := Fq) L r := by
  classical
  have hq2 : 1 < qRank (Fq := Fq) r := by
    have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := hcard
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
      _ = qRank (Fq := Fq) r := rfl
  apply le_antisymm
  · intro y hy
    rw [Subfield.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine Subfield.closure_induction
      (s := Set.range (algebraMap (RatFunc Fq) C) ∪
        {z : C | z ^ (qRank (Fq := Fq) r) = z})
      (motive := fun x _ => algebraMap C L x ∈ kBlock (Fq := Fq) L r)
      ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro x hx
      rcases hx with ⟨z, rfl⟩ | hfix
      · rw [← IsScalarTower.algebraMap_apply (RatFunc Fq) C L z]
        exact Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
      · apply Subfield.subset_closure
        right
        change x ^ (qRank (Fq := Fq) r) = x at hfix
        change (algebraMap C L x) ^ (qRank (Fq := Fq) r) = algebraMap C L x
        rw [← map_pow, hfix]
    · simp
    · intro x y hx hy hx' hy'
      rw [map_add]
      exact (kBlock (Fq := Fq) L r).add_mem hx' hy'
    · intro x hx hx'
      rw [map_neg]
      exact (kBlock (Fq := Fq) L r).neg_mem hx'
    · intro x hx hx'
      rw [map_inv₀]
      exact (kBlock (Fq := Fq) L r).inv_mem hx'
    · intro x y hx hy hx' hy'
      rw [map_mul]
      exact (kBlock (Fq := Fq) L r).mul_mem hx' hy'
  · refine Subfield.closure_le.mpr ?_
    rintro x (⟨z, rfl⟩ | hfix)
    · refine ⟨algebraMap (RatFunc Fq) C z, ?_, ?_⟩
      · exact Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
      · exact (IsScalarTower.algebraMap_apply (RatFunc Fq) C L z).symm
    · change x ^ (qRank (Fq := Fq) r) = x at hfix
      have hdegX : (Polynomial.X : Polynomial C).degree < (qRank (Fq := Fq) r : WithBot ℕ) := by
        rw [Polynomial.degree_X]
        exact_mod_cast hq2
      have hx_int : IsIntegral C x := by
        refine ⟨Polynomial.X ^ (qRank (Fq := Fq) r) - Polynomial.X,
          Polynomial.monic_X_pow_sub hdegX, ?_⟩
        simp [Polynomial.eval₂_sub, hfix]
      haveI : Algebra.IsAlgebraic C (C⟮x⟯ : IntermediateField C L) :=
        IntermediateField.isAlgebraic_adjoin_simple hx_int
      have hxmem : x ∈ (C⟮x⟯ : IntermediateField C L) := IntermediateField.mem_adjoin_simple_self C x
      have hbot : (C⟮x⟯ : IntermediateField C L) = ⊥ :=
        IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (C⟮x⟯ : IntermediateField C L)
      have hxbot : x ∈ (⊥ : IntermediateField C L) := by
        rw [← hbot]
        exact hxmem
      rw [IntermediateField.mem_bot] at hxbot
      obtain ⟨c, rfl⟩ := hxbot
      refine ⟨c, ?_, rfl⟩
      have hφinj : Function.Injective (algebraMap C L) := RingHom.injective _
      have hcn : c ^ (qRank (Fq := Fq) r) = c := by
        apply hφinj
        rw [map_pow]
        exact hfix
      exact Subfield.subset_closure (Or.inr hcn)

end CarlitzAxSchanuel
