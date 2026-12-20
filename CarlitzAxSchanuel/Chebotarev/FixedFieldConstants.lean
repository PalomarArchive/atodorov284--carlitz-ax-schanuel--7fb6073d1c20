module

public import CarlitzAxSchanuel.Chebotarev.TwistFullConstants
public import CarlitzAxSchanuel.Chebotarev.TwistConstantsFixed
public import CarlitzAxSchanuel.Chebotarev.FixedFieldDegree
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section

/-! # Constants of the fixed field `T = L ^ <Δ>` (T03a)

Let `L = K · D(θ)` be the twist compositum with `D = F_{q^n}`, and let `Δ` be an
`F_q(θ)`-automorphism of `L` whose restriction to `D` is the `q^a`-Frobenius (with `a ∣ n`).
The fixed field `T = L ^ <Δ>` has full constants equal to the image in `L` of the fixed field
of `Frob_q^a` in `D`, which has `F_q`-rank `a` and cardinality `q^a`. 
-/

set_option linter.style.haveILetI false

namespace CarlitzAxSchanuel.Chebotarev

open IntermediateField Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

noncomputable def twistConstantsToCompositumAlgHom
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    twistConstants (Fq := Fq) p n →ₐ[Fq] twistCompositum (Fq := Fq) p n K :=
  { twistConstantsToCompositum (Fq := Fq) p n K with
    commutes' := fun c => by
      apply Subtype.ext
      change ((twistConstantsToCompositum (Fq := Fq) p n K
          (algebraMap Fq (twistConstants (Fq := Fq) p n) c) :
            twistCompositum (Fq := Fq) p n K) :
          commonAlgebraicClosure Fq) = _
      rw [val_twistConstantsToCompositum]
      rw [embedTwistConstants_algebraMap_fq]
      rfl }

noncomputable instance twistCompositumIsScalarTower_fq_constants
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    IsScalarTower Fq (twistConstants (Fq := Fq) p n)
      (twistCompositum (Fq := Fq) p n K) :=
  IsScalarTower.of_algebraMap_eq fun c =>
    ((twistConstantsToCompositumAlgHom (Fq := Fq) p n K).commutes c).symm

noncomputable def twistFixedConstantsField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) : IntermediateField Fq (twistCompositum (Fq := Fq) p n K) :=
  (IntermediateField.fixedField
    (Subgroup.zpowers
      ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a))).map
    (twistConstantsToCompositumAlgHom (Fq := Fq) p n K)

theorem mem_twistFixedConstantsField_iff
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (x : twistCompositum (Fq := Fq) p n K) :
    x ∈ twistFixedConstantsField (Fq := Fq) p n K a ↔
      ∃ d : twistConstants (Fq := Fq) p n,
        d ^ (Fintype.card Fq ^ a) = d ∧ twistConstantsToCompositum (Fq := Fq) p n K d = x := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let g : Gal(D/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq D
  have hset : (IntermediateField.fixedField (Subgroup.zpowers (g ^ a)) : Set D) =
      {x : D | x ^ (Fintype.card Fq ^ a) = x} := by
    simpa [g] using fixedField_frobenius_pow_eq_set (Fq := Fq) p n a
  constructor
  · intro hx
    rw [twistFixedConstantsField, IntermediateField.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    have hd' : d ∈ (IntermediateField.fixedField (Subgroup.zpowers (g ^ a)) : Set D) := hd
    rw [hset] at hd'
    exact ⟨d, hd', rfl⟩
  · rintro ⟨d, hd, rfl⟩
    rw [twistFixedConstantsField, IntermediateField.mem_map]
    refine ⟨d, ?_, rfl⟩
    have hd' : d ∈ (IntermediateField.fixedField (Subgroup.zpowers (g ^ a)) : Set D) := by
      rw [hset]
      exact hd
    exact hd'

theorem isAlgebraic_fixedField_iff_mem
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a) d))
    (x : twistCompositum (Fq := Fq) p n K)
    (hxT : x ∈ (IntermediateField.fixedField (Subgroup.zpowers Δ) :
      IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K))) :
    IsAlgebraic Fq x ↔ x ∈ twistFixedConstantsField (Fq := Fq) p n K a := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let L := twistCompositum (Fq := Fq) p n K
  let g : Gal(D/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq D
  constructor
  · intro hxalg
    have hDalg : IsAlgebraic D x := IsAlgebraic.tower_top D hxalg
    have hmem : x ∈ algebraicClosure D L := by
      rw [mem_algebraicClosure_iff']
      exact hDalg.isIntegral
    have hbot := algebraicClosure_twistCompositum_eq_bot (Fq := Fq) p n K hdiv
    rw [hbot] at hmem
    rw [IntermediateField.mem_bot] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hxd : x = twistConstantsToCompositum (Fq := Fq) p n K d := hd.symm
    have hΔfix : Δ x = x := by
      rw [IntermediateField.mem_fixedField_iff] at hxT
      exact hxT Δ (Subgroup.mem_zpowers Δ)
    have hdx : twistConstantsToCompositum (Fq := Fq) p n K ((g ^ a) d) =
        twistConstantsToCompositum (Fq := Fq) p n K d := by
      calc twistConstantsToCompositum (Fq := Fq) p n K ((g ^ a) d)
          = Δ (twistConstantsToCompositum (Fq := Fq) p n K d) := (hΔD d).symm
        _ = Δ x := by rw [← hxd]
        _ = x := hΔfix
        _ = twistConstantsToCompositum (Fq := Fq) p n K d := hxd
    have hfix : (g ^ a) d = d :=
      twistConstantsToCompositum_injective (Fq := Fq) p n K hdx
    rw [twistFixedConstantsField, IntermediateField.mem_map]
    refine ⟨d, ?_, hxd.symm⟩
    have hset : (IntermediateField.fixedField (Subgroup.zpowers (g ^ a)) : Set D) =
        {x : D | x ^ (Fintype.card Fq ^ a) = x} := by
      simpa [g] using fixedField_frobenius_pow_eq_set (Fq := Fq) p n a
    have hfix' : d ^ (Fintype.card Fq ^ a) = d := by
      rw [AlgEquiv.coe_pow] at hfix
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at hfix
      exact hfix
    have hmemSet : d ∈ (IntermediateField.fixedField (Subgroup.zpowers (g ^ a)) : Set D) := by
      rw [hset]
      exact hfix'
    exact hmemSet
  · intro hx
    rw [twistFixedConstantsField, IntermediateField.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    have hdalg : IsAlgebraic Fq d := IsAlgebraic.of_finite Fq d
    exact IsAlgebraic.algHom (twistConstantsToCompositumAlgHom (Fq := Fq) p n K) hdalg

theorem map_algebraicClosure_fixedField_eq
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    (algebraicClosure Fq T).map ((IntermediateField.val T).restrictScalars Fq) =
      twistFixedConstantsField (Fq := Fq) p n K a := by
  classical
  intro T
  let L := twistCompositum (Fq := Fq) p n K
  ext x
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyalg : IsAlgebraic Fq y := by
      rw [mem_algebraicClosure_iff'] at hy
      exact isAlgebraic_iff_isIntegral.mpr hy
    have hxalg : IsAlgebraic Fq ((IntermediateField.val T).restrictScalars Fq y) := by
      exact IsAlgebraic.algHom ((IntermediateField.val T).restrictScalars Fq) hyalg
    have hxT : ((IntermediateField.val T).restrictScalars Fq y) ∈ T := y.2
    exact (isAlgebraic_fixedField_iff_mem (Fq := Fq) p n K a hdiv Δ hΔD _ hxT).mp hxalg
  · intro hx
    have hxT : x ∈ T := by
      -- need extract from twistFixedConstantsField membership -> fixed by Δ
      rw [twistFixedConstantsField, IntermediateField.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      have hset : (IntermediateField.fixedField (Subgroup.zpowers
          ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a)) :
            Set (twistConstants (Fq := Fq) p n)) =
          {x : twistConstants (Fq := Fq) p n | x ^ (Fintype.card Fq ^ a) = x} :=
        fixedField_frobenius_pow_eq_set (Fq := Fq) p n a
      have hfix : d ^ (Fintype.card Fq ^ a) = d := by
        have hd' : d ∈ (IntermediateField.fixedField (Subgroup.zpowers
            ((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a)) :
              Set (twistConstants (Fq := Fq) p n)) := hd
        rw [hset] at hd'
        exact hd'
      have hΔfix : Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
          twistConstantsToCompositum (Fq := Fq) p n K d := by
        rw [hΔD d]
        congr 1
        simpa [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using hfix
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
      have hinv : Δ⁻¹ (twistConstantsToCompositum (Fq := Fq) p n K d) =
          twistConstantsToCompositum (Fq := Fq) p n K d := by
        apply Δ.injective
        simp [hΔfix]
      refine zpow_induction_right (g := Δ)
        (P := fun f => f (twistConstantsToCompositum (Fq := Fq) p n K d) =
          twistConstantsToCompositum (Fq := Fq) p n K d) ?_ ?_ ?_ k
      · simp
      · intro f hf'
        rw [AlgEquiv.mul_apply, hΔfix, hf']
      · intro f hf'
        rw [AlgEquiv.mul_apply, hinv, hf']
    have hxalg : IsAlgebraic Fq x :=
      (isAlgebraic_fixedField_iff_mem (Fq := Fq) p n K a hdiv Δ hΔD x hxT).mpr hx
    refine ⟨⟨x, hxT⟩, ?_, rfl⟩
    have hinc : ((IntermediateField.val T).restrictScalars Fq) ⟨x, hxT⟩ = x := rfl
    have hxalgT : IsAlgebraic Fq (⟨x, hxT⟩ : T) := by
      rw [← isAlgebraic_algHom_iff ((IntermediateField.val T).restrictScalars Fq)
        (fun a b h => Subtype.ext h)]
      exact hxalg
    rw [mem_algebraicClosure_iff']
    exact isAlgebraic_iff_isIntegral.mp hxalgT

theorem finrank_twistFixedConstantsField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (hdvd : a ∣ n) :
    Module.finrank Fq (twistFixedConstantsField (Fq := Fq) p n K a) = a := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let g : Gal(D/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq D
  let B : IntermediateField Fq D := IntermediateField.fixedField (Subgroup.zpowers (g ^ a))
  let f : D →ₐ[Fq] twistCompositum (Fq := Fq) p n K :=
    twistConstantsToCompositumAlgHom (Fq := Fq) p n K
  have hB : twistFixedConstantsField (Fq := Fq) p n K a = B.map f := rfl
  have e : B ≃ₐ[Fq] B.map f := IntermediateField.equivMap B f
  have hfin : Module.finrank Fq (B.map f) = Module.finrank Fq B :=
    e.toLinearEquiv.finrank_eq.symm
  rw [hB, hfin]
  have h := finrank_fixedField_frobenius_pow (Fq := Fq) p n a hdvd
  simpa [B, g, D] using h

theorem natCard_twistFixedConstantsField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (hdvd : a ∣ n) :
    Nat.card (twistFixedConstantsField (Fq := Fq) p n K a) =
      Fintype.card Fq ^ a := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let g : Gal(D/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq D
  let B : IntermediateField Fq D := IntermediateField.fixedField (Subgroup.zpowers (g ^ a))
  let f : D →ₐ[Fq] twistCompositum (Fq := Fq) p n K :=
    twistConstantsToCompositumAlgHom (Fq := Fq) p n K
  have hB : twistFixedConstantsField (Fq := Fq) p n K a = B.map f := rfl
  have e : B ≃ₐ[Fq] B.map f := IntermediateField.equivMap B f
  have hcard : Nat.card (B.map f) = Nat.card B := Nat.card_congr e.toEquiv.symm
  rw [hB, hcard]
  have h := natCard_fixedField_frobenius_pow (Fq := Fq) p n a hdvd
  simpa [B, g, D] using h

theorem finrank_algebraicClosure_fixedField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    Module.finrank Fq (algebraicClosure Fq T) = a := by
  classical
  intro T
  let C : IntermediateField Fq T := algebraicClosure Fq T
  let f : T →ₐ[Fq] twistCompositum (Fq := Fq) p n K :=
    (IntermediateField.val T).restrictScalars Fq
  have e : C ≃ₐ[Fq] C.map f := IntermediateField.equivMap C f
  have hmap : C.map f = twistFixedConstantsField (Fq := Fq) p n K a :=
    map_algebraicClosure_fixedField_eq (Fq := Fq) p n K a hdiv Δ hΔD
  have hfin : Module.finrank Fq C = Module.finrank Fq (C.map f) :=
    e.toLinearEquiv.finrank_eq
  rw [hmap] at hfin
  rw [hfin]
  exact finrank_twistFixedConstantsField (Fq := Fq) p n K a hdvd

theorem natCard_algebraicClosure_fixedField
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (a : ℕ) (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) (hdvd : a ∣ n)
    (Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
      twistCompositum (Fq := Fq) p n K)
    (hΔD : ∀ d : twistConstants (Fq := Fq) p n,
      Δ (twistConstantsToCompositum (Fq := Fq) p n K d) =
        twistConstantsToCompositum (Fq := Fq) p n K
          (((FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a) d)) :
    let T : IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
      IntermediateField.fixedField (Subgroup.zpowers Δ)
    Nat.card (algebraicClosure Fq T) = Fintype.card Fq ^ a := by
  classical
  intro T
  let C : IntermediateField Fq T := algebraicClosure Fq T
  let f : T →ₐ[Fq] twistCompositum (Fq := Fq) p n K :=
    (IntermediateField.val T).restrictScalars Fq
  have e : C ≃ₐ[Fq] C.map f := IntermediateField.equivMap C f
  have hmap : C.map f = twistFixedConstantsField (Fq := Fq) p n K a :=
    map_algebraicClosure_fixedField_eq (Fq := Fq) p n K a hdiv Δ hΔD
  have hcard : Nat.card C = Nat.card (C.map f) := Nat.card_congr e.toEquiv
  rw [hmap] at hcard
  rw [hcard]
  exact natCard_twistFixedConstantsField (Fq := Fq) p n K a hdvd

end CarlitzAxSchanuel.Chebotarev
