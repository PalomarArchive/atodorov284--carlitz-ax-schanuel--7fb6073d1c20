module

public import CarlitzAxSchanuel.Chebotarev.TwistFixedConstants
public import CarlitzAxSchanuel.Chebotarev.FixedFieldThetaDegree

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-! # `B` is algebraically closed in `T` (G03b-1)

For the compatible lift `Δ` on `L = K · D(θ)` with `n = a * orderOf σ`, let
`T = L ^ <Δ>` and let `B` be the image in `L` of the fixed field of `Frob_q^a` in
`D = F_{q^n}`. The full-constants statement (T03a) implies `B` is algebraically closed
in `T`: `algebraicClosure B T = ⊥`. -/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial IntermediateField

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Every element of the fixed constants field `B` lies in the fixed field `T = L ^ <Δ>`. -/
theorem mem_fixedField_of_mem_twistFixedConstantsField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d))
    {x : twistCompositum (Fq := Fq) p n K}
    (hx : x ∈ twistFixedConstantsField (Fq := Fq) p n K a) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers Δ) := by
  have hxθ : x ∈ twistFixedConstantsThetaField (Fq := Fq) p n K a := by
    unfold twistFixedConstantsThetaField
    exact IntermediateField.subset_adjoin _ _ hx
  exact (fixedField_le_of_fixed Δ (twistFixedConstantsThetaField (Fq := Fq) p n K a)
    (fixedField_fixes_twistConstantsThetaField (Fq := Fq) p n K a Δ hΔD)) hxθ

/-- The ring homomorphism `B → T` induced by the inclusion of the fixed constants field. -/
noncomputable def twistFixedConstantsFieldToFixedField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    twistFixedConstantsField (Fq := Fq) p n K a →+*
      IntermediateField.fixedField (Subgroup.zpowers Δ) :=
  { toFun := fun b => ⟨(b : twistCompositum (Fq := Fq) p n K),
      mem_fixedField_of_mem_twistFixedConstantsField (Fq := Fq) p n K a Δ hΔD b.2⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext rfl
    map_zero' := Subtype.ext rfl
    map_add' := fun _ _ => Subtype.ext rfl }

/-- **G03b-1.** `B` is algebraically closed in `T`: `algebraicClosure B T = ⊥`. -/
theorem algebraicClosure_fixedField_over_twistFixedConstants_eq_bot
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a))
    [NeZero (a * orderOf σ)]
    (Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p (a * orderOf σ) K)
    (hΔD : ∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
      Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
        twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq
            (twistConstants (Fq := Fq) p (a * orderOf σ))) ^ a) c)) :
    let T : IntermediateField (RatFunc Fq)
        (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    let B : IntermediateField Fq (twistCompositum (Fq := Fq) p (a * orderOf σ) K) :=
      twistFixedConstantsField (Fq := Fq) p (a * orderOf σ) K a
    letI : Algebra B T :=
      (twistFixedConstantsFieldToFixedField (Fq := Fq) p (a * orderOf σ) K a Δ hΔD).toAlgebra
    algebraicClosure B T = ⊥ := by
  classical
  let L := twistCompositum (Fq := Fq) p (a * orderOf σ) K
  let T : IntermediateField (RatFunc Fq) L :=
    IntermediateField.fixedField (Subgroup.zpowers Δ)
  let B : IntermediateField Fq L :=
    twistFixedConstantsField (Fq := Fq) p (a * orderOf σ) K a
  letI : Algebra B T :=
    (twistFixedConstantsFieldToFixedField (Fq := Fq) p (a * orderOf σ) K a Δ hΔD).toAlgebra
  have hTower : IsScalarTower Fq B T := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    apply Subtype.ext
    change ((algebraMap Fq B c : B) : L) = (algebraMap Fq T c : L)
    rfl
  have hdvd : a ∣ a * orderOf σ := dvd_mul_right a (orderOf σ)
  have hBfinrank : Module.finrank Fq B = a :=
    finrank_twistFixedConstantsField (Fq := Fq) p (a * orderOf σ) K a hdvd
  have hBfinite : Module.Finite Fq B :=
    Module.finite_of_finrank_pos (by rw [hBfinrank]; exact ha)
  haveI : Module.Finite Fq B := hBfinite
  have hBalg : Algebra.IsAlgebraic Fq B := Algebra.IsAlgebraic.of_finite Fq B
  have hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ a * orderOf σ :=
    finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat
  have hmap : (algebraicClosure Fq T).map ((IntermediateField.val T).restrictScalars Fq) = B :=
    map_algebraicClosure_fixedField_eq (Fq := Fq) p (a * orderOf σ) K a hdiv Δ hΔD
  refine le_antisymm ?_ bot_le
  intro x hx
  have hxalgB : IsAlgebraic B x :=
    (mem_algebraicClosure_iff (F := B) (E := T)).mp hx
  have hxalgFq : IsAlgebraic Fq x :=
    IsAlgebraic.restrictScalars (R := Fq) (S := B) (A := T) hxalgB
  have hxcl : x ∈ algebraicClosure Fq T :=
    (mem_algebraicClosure_iff (F := Fq) (E := T)).mpr hxalgFq
  have hxmap : ((IntermediateField.val T).restrictScalars Fq) x ∈
      (algebraicClosure Fq T).map ((IntermediateField.val T).restrictScalars Fq) :=
    (IntermediateField.mem_map (S := algebraicClosure Fq T)
      (f := (IntermediateField.val T).restrictScalars Fq)).mpr ⟨x, hxcl, rfl⟩
  rw [hmap] at hxmap
  rw [IntermediateField.mem_bot]
  refine ⟨⟨(x : L), hxmap⟩, ?_⟩
  apply Subtype.ext
  rfl

end CarlitzAxSchanuel.Chebotarev
