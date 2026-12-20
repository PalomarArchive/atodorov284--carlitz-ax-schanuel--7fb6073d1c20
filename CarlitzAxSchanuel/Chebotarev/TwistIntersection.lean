module

public import CarlitzAxSchanuel.Chebotarev.Compositum
public import CarlitzAxSchanuel.Chebotarev.TwistFullConstants
public import CarlitzAxSchanuel.Chebotarev.DegreeCount
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import Mathlib.FieldTheory.Relrank

@[expose] public section

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
attribute [-instance] IntermediateField.instSMulSubtypeMem

/-! # Intersection of `K` with `D(theta)` (T02a-2a)

Inside the common algebraic closure of `Fq(theta)`, the constant extension `D(theta)` meets a
finite Galois extension `K / Fq(theta)` in the constant extension `C(theta)` of its full
constant field `C`.  This file proves the constants inclusion `C ⊆ D` in the common closure
and the intersection comparison.
-/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

lemma pow_card_pow_mul_of_pow_eq {L : Type*} [Field L] {q c : ℕ} {a : L}
    (h : a ^ (q ^ c) = a) (r : ℕ) : a ^ (q ^ (c * r)) = a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

/-- The full constant field of `K` embeds into the twist constants `D` in the common algebraic
closure whenever the constant degree divides `n`. -/
theorem image_constantField_le_image_twistConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    Set.range (fun c : algebraicClosure Fq K => embedK (Fq := Fq) K (c : K)) ⊆
      Set.range (embedTwistConstants (Fq := Fq) p n) := by
  classical
  have : Finite (algebraicClosure Fq K) := finite_constantField (Fq := Fq) (K := K)
  let C := algebraicClosure Fq K
  let D := twistConstants (Fq := Fq) p n
  let N := Fintype.card Fq ^ n
  have hN : 1 < N := Nat.one_lt_pow (NeZero.ne n) Fintype.one_lt_card
  let S : Set (commonAlgebraicClosure Fq) := {y | y ^ N = y}
  have hS : S.ncard ≤ N := ncard_pow_eq_self_le (commonAlgebraicClosure Fq) N hN
  -- Every element of the embedded twist constants satisfies `y ^ N = y`.
  have hDsub : Set.range (embedTwistConstants (Fq := Fq) p n) ⊆ S := by
    rintro _ ⟨d, rfl⟩
    let : Fintype D := Fintype.ofFinite D
    have hcard : Fintype.card D = N := by
      rw [Fintype.card_eq_nat_card, card_twistConstants (Fq := Fq) p n]
    have hd : d ^ N = d := by
      rw [← hcard]
      exact FiniteField.pow_card d
    change embedTwistConstants (Fq := Fq) p n d ^ N = embedTwistConstants (Fq := Fq) p n d
    rw [← map_pow, hd]
  have hDncard : (Set.range (embedTwistConstants (Fq := Fq) p n)).ncard = N := by
    let : Fintype D := Fintype.ofFinite D
    rw [Set.ncard_range_of_injective (embedTwistConstants_injective p n),
      Nat.card_eq_fintype_card, Fintype.card_eq_nat_card,
      card_twistConstants (Fq := Fq) p n]
  have hSfin : S.Finite := by
    have hroot : S = (X ^ N - X : (commonAlgebraicClosure Fq)[X]).rootSet
        (commonAlgebraicClosure Fq) := by
      ext y
      rw [show y ∈ S ↔ y ^ N = y from Iff.rfl,
        Polynomial.mem_rootSet_of_ne (X_pow_sub_X_ne_zero hN)]
      simp [sub_eq_zero]
    rw [hroot]
    exact Polynomial.rootSet_finite _ _
  have hrange_eq : Set.range (embedTwistConstants (Fq := Fq) p n) = S :=
    Set.eq_of_subset_of_ncard_le hDsub (by rw [hDncard]; exact hS) hSfin
  rintro _ ⟨c, rfl⟩
  have hpowC : (c : K) ^ (Fintype.card Fq ^ Module.finrank Fq C) = (c : K) := by
    let : Fintype C := Fintype.ofFinite C
    have hc : (c : C) ^ (Fintype.card C) = c := FiniteField.pow_card c
    have hcard : Fintype.card C = Fintype.card Fq ^ Module.finrank Fq C :=
      Module.card_eq_pow_finrank (K := Fq) (V := C)
    have hc' : (c : C) ^ (Fintype.card Fq ^ Module.finrank Fq C) = c := by
      rwa [← hcard]
    have hmap := congrArg (algebraMap C K) hc'
    simpa using hmap
  have hpowN : (c : K) ^ N = (c : K) := by
    obtain ⟨r, hr⟩ := hdiv
    dsimp [N]
    rw [show n = Module.finrank Fq C * r from hr]
    have := pow_card_pow_mul_of_pow_eq (q := Fintype.card Fq)
      (c := Module.finrank Fq C) hpowC r
    simpa [Nat.mul_comm] using this
  have hmem : embedK (Fq := Fq) K (c : K) ∈ S := by
    change embedK (Fq := Fq) K (c : K) ^ N = embedK (Fq := Fq) K (c : K)
    rw [← map_pow, hpowN]
  rw [← hrange_eq] at hmem
  exact hmem

/-- The chosen compatible embedding of the constant field `C = algebraicClosure Fq K` into the
twist constants `D`, matching their images in the common algebraic closure. -/
noncomputable def constantEmbeddingFun (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (c : algebraicClosure Fq K) : twistConstants (Fq := Fq) p n :=
  Classical.choose <| Set.mem_range.mp <|
    image_constantField_le_image_twistConstants (Fq := Fq) p n K hdiv
      (Set.mem_range_self (f := fun c : algebraicClosure Fq K =>
        embedK (Fq := Fq) K (c : K)) c)

theorem embedTwistConstants_constantEmbeddingFun (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (c : algebraicClosure Fq K) :
    embedTwistConstants (Fq := Fq) p n
        (constantEmbeddingFun (Fq := Fq) p n K hdiv c) =
      embedK (Fq := Fq) K (c : K) :=
  Classical.choose_spec <| Set.mem_range.mp <|
    image_constantField_le_image_twistConstants (Fq := Fq) p n K hdiv
      (Set.mem_range_self (f := fun c : algebraicClosure Fq K =>
        embedK (Fq := Fq) K (c : K)) c)

/-- Compatible field embedding `C → D` matching the two embeddings into the common closure. -/
noncomputable def constantEmbedding (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    algebraicClosure Fq K →+* twistConstants (Fq := Fq) p n where
  toFun := constantEmbeddingFun (Fq := Fq) p n K hdiv
  map_zero' := by
    apply embedTwistConstants_injective (Fq := Fq) p n
    rw [map_zero, embedTwistConstants_constantEmbeddingFun]
    simp
  map_one' := by
    apply embedTwistConstants_injective (Fq := Fq) p n
    rw [map_one, embedTwistConstants_constantEmbeddingFun]
    simp
  map_add' x y := by
    apply embedTwistConstants_injective (Fq := Fq) p n
    rw [map_add, embedTwistConstants_constantEmbeddingFun,
      embedTwistConstants_constantEmbeddingFun, embedTwistConstants_constantEmbeddingFun]
    simp [map_add]
  map_mul' x y := by
    apply embedTwistConstants_injective (Fq := Fq) p n
    rw [map_mul, embedTwistConstants_constantEmbeddingFun,
      embedTwistConstants_constantEmbeddingFun, embedTwistConstants_constantEmbeddingFun]
    simp [map_mul]

/-- Inside `D(theta) = RatFunc D`, the subfield generated over `Fq(theta)` by the constants `D` is
everything. -/
theorem adjoin_twistConstants_eq_top (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    IntermediateField.adjoin (RatFunc Fq)
      (Set.range (algebraMap (twistConstants (Fq := Fq) p n)
        (twistRational (Fq := Fq) p n))) = ⊤ := by
  classical
  let D := twistConstants (Fq := Fq) p n
  let R := twistRational (Fq := Fq) p n
  let E : IntermediateField (RatFunc Fq) R :=
    IntermediateField.adjoin (RatFunc Fq) (Set.range (algebraMap D R))
  have hX : algebraMap D[X] R Polynomial.X ∈ E := by
    have hpoly := ratFuncMapTwist_algebraMap_poly (Fq := Fq) p n Polynomial.X
    have hXmap : algebraMap Fq[X] D[X] Polynomial.X = Polynomial.X := by
      simp [Polynomial.algebraMap_def]
    rw [hXmap] at hpoly
    have hmap : (algebraMap (RatFunc Fq) R : RatFunc Fq → R) =
        (ratFuncMapTwist (Fq := Fq) p n : RatFunc Fq → R) :=
      twistRational_algebraMap_eq_mapRat (Fq := Fq) p n
    change algebraMap D[X] R Polynomial.X ∈ E
    rw [← hpoly, ← hmap]
    exact IntermediateField.algebraMap_mem E (algebraMap Fq[X] (RatFunc Fq) Polynomial.X)
  have hCa : ∀ a : D, algebraMap D[X] R (Polynomial.C a) ∈ E := by
    intro a
    have h := IntermediateField.subset_adjoin (RatFunc Fq)
      (Set.range (algebraMap D R)) ⟨a, rfl⟩
    -- show algebraMap D[X] R (C a) = algebraMap D R a
    have hC : algebraMap D[X] R (Polynomial.C a) = algebraMap D R a := by
      rw [IsScalarTower.algebraMap_apply D D[X] R a]
      rfl
    rwa [hC]
  have hmemb : ∀ x : R, x ∈ E := by
    intro x
    induction x using RatFunc.induction_on' with
    | _ p q hq =>
      rw [RatFunc.mk_eq_div]
      have hmemPoly : ∀ r : D[X], algebraMap D[X] R r ∈ E := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r1 r2 h1 h2 =>
          rw [map_add]
          exact E.add_mem h1 h2
        | monomial k a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          exact E.mul_mem (hCa a) (E.pow_mem hX k)
      have hp := hmemPoly p
      have hq' := hmemPoly q
      have hqne : algebraMap D[X] R q ≠ 0 := by
        intro hzero
        apply hq
        apply (RatFunc.algebraMap_injective D).eq_iff.mp
        simpa using hzero
      have : algebraMap D[X] R p / algebraMap D[X] R q =
          algebraMap D[X] R p * (algebraMap D[X] R q)⁻¹ := div_eq_mul_inv _ _
      rw [this]
      exact E.mul_mem hp (E.inv_mem hq')
  rw [eq_top_iff]
  intro x _
  exact hmemb x



section DegreeInequality

open IntermediateField

/-- For intermediate fields `A, B` with `(B ⊓ A).relfinrank A > 0`, adjoining `B` to `A`
multiplies the degree by at most `[B : B ⊓ A]`: `[B · A : A] ≤ [B : B ⊓ A]`. -/
lemma relfinrank_sup_le_inf_of_pos {F L : Type*} [Field F] [Field L] [Algebra F L]
    (A B : IntermediateField F L) (hpos : 0 < (B ⊓ A).relfinrank A) :
    A.relfinrank (B ⊔ A) ≤ (B ⊓ A).relfinrank B := by
  classical
  let I : IntermediateField F L := B ⊓ A
  let : Field (↥I) := inferInstance
  have hIB : I ≤ B := inf_le_left
  have hIA : I ≤ A := inf_le_right
  have hI_le_BsupA : I ≤ B ⊔ A := hIB.trans le_sup_left
  let B' : IntermediateField (↥I) L := IntermediateField.extendScalars hIB
  let A' : IntermediateField (↥I) L := IntermediateField.extendScalars hIA
  have hsup : B' ⊔ A' = IntermediateField.extendScalars hI_le_BsupA := by
    dsimp [B', A']
    rw [IntermediateField.extendScalars_sup hIB hIA]
  have hfin_I_sup : Module.finrank (↥I)
      (B' ⊔ A' : IntermediateField (↥I) L) = I.relfinrank (B ⊔ A) := by
    rw [hsup, ← IntermediateField.relfinrank_eq_finrank_of_le hI_le_BsupA]
  have hB' : Module.finrank (↥I) B' = I.relfinrank B :=
    (IntermediateField.relfinrank_eq_finrank_of_le hIB).symm
  have hA' : Module.finrank (↥I) A' = I.relfinrank A :=
    (IntermediateField.relfinrank_eq_finrank_of_le hIA).symm
  have hle : I.relfinrank (B ⊔ A) ≤ I.relfinrank B * I.relfinrank A := by
    rw [← hfin_I_sup, ← hB', ← hA']
    exact IntermediateField.finrank_sup_le B' A'
  have hmul : I.relfinrank A * A.relfinrank (B ⊔ A) = I.relfinrank (B ⊔ A) :=
    IntermediateField.relfinrank_mul_relfinrank hIA le_sup_right
  have hcancel : A.relfinrank (B ⊔ A) ≤ I.relfinrank B := by
    rw [← hmul] at hle
    rw [Nat.mul_comm (I.relfinrank B)] at hle
    exact Nat.le_of_mul_le_mul_left hle hpos
  simpa [I] using hcancel

end DegreeInequality

/-- The constant extension `C(theta)` of the full constants `C` inside `K`. -/
noncomputable def constantThetaField (K : Type*) [Field K] [Algebra Fq K]
    [Algebra (RatFunc Fq) K] :
    IntermediateField (RatFunc Fq) K :=
  IntermediateField.adjoin (RatFunc Fq) (algebraicClosure Fq K : Set K)

/-- **T02a-2a.** In the common algebraic closure of `Fq(theta)`, the intersection of a finite
Galois extension `K / Fq(theta)` with the constant extension `D(theta)` is the constant
extension `C(theta)` of the full constants `C` of `K`, provided `[C : Fq] ∣ n`. -/
theorem fieldRange_inter_twistRational_eq_constantTheta
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    (embedK (Fq := Fq) K).fieldRange ⊓
        (embedTwistRational (Fq := Fq) p n).fieldRange =
      (constantThetaField (Fq := Fq) K).map (embedK (Fq := Fq) K) := by
  classical
  have hfinC : Finite (algebraicClosure Fq K) := finite_constantField (Fq := Fq) (K := K)
  let C := algebraicClosure Fq K
  let D := twistConstants (Fq := Fq) p n
  let Ω := commonAlgebraicClosure Fq
  let e := constantEmbedding (Fq := Fq) p n K hdiv
  letI algCK : Algebra C K := inferInstance
  letI algCD : Algebra C D := e.toAlgebra
  letI algKΩ : Algebra K Ω := (embedK (Fq := Fq) K).toRingHom.toAlgebra
  letI algDΩ : Algebra D Ω := (embedTwistConstants (Fq := Fq) p n).toAlgebra
  letI algCΩ : Algebra C Ω := ((embedK (Fq := Fq) K).toRingHom.comp (algebraMap C K)).toAlgebra
  letI hCKΩ : IsScalarTower C K Ω := IsScalarTower.of_algebraMap_eq' rfl
  letI hCDΩ : IsScalarTower C D Ω :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => by
      change embedK (Fq := Fq) K (c : K) =
        embedTwistConstants (Fq := Fq) p n (e c)
      exact (embedTwistConstants_constantEmbeddingFun (Fq := Fq) p n K hdiv c).symm)
  let hex : IsIntegrallyClosedIn C K := IsIntegrallyClosedIn.of_isIntegralClosure (R := Fq)
  haveI : Module.Finite C D := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic C D := Algebra.IsAlgebraic.of_finite C D
  haveI : PerfectField C := inferInstance
  letI sep : Algebra.IsSeparable C D := inferInstance
  let fD : D →ₐ[C] Ω := @IsScalarTower.toAlgHom C D Ω _ _ _ algCD algDΩ algCΩ hCDΩ
  let fK : K →ₐ[C] Ω := @IsScalarTower.toAlgHom C K Ω _ _ _ algCK algKΩ algCΩ hCKΩ
  let Dfield : IntermediateField C Ω := fD.fieldRange
  let Kfield : IntermediateField C Ω := fK.fieldRange
  let CθK : IntermediateField C K :=
    IntermediateField.adjoin C (Set.range (algebraMap (RatFunc Fq) K))
  let Cθfield : IntermediateField C Ω := CθK.map fK
  have hCθK_le : Cθfield ≤ Kfield := by
    rintro x ⟨y, hy, rfl⟩
    exact fK.mem_fieldRange.mpr ⟨y, rfl⟩
  have hld : Dfield.LinearDisjoint K :=
    @TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn C K Ω _ _ algCK _ algCΩ algKΩ hCKΩ D _ algCD algDΩ hCDΩ hex sep
  have hld_range := (IntermediateField.linearDisjoint_iff Dfield K).mp hld
  have hldK : Dfield.LinearDisjoint ↥Kfield := by
    convert hld_range using 1
    ext x
    simp [Kfield, fK, AlgHom.mem_fieldRange]
  let C0 : IntermediateField C Ω := Dfield ⊔ Cθfield
  have hCθ_le_C0 : Cθfield ≤ C0 := le_sup_right
  have hsup_eq : Dfield ⊔ Kfield = C0 ⊔ Kfield := by
    dsimp [C0]
    rw [sup_assoc, sup_eq_right.mpr hCθK_le]
  haveI hDfin : Finite D := inferInstance
  haveI hDfieldFin : Finite Dfield :=
    Finite.of_equiv D (AlgHom.equivFieldRange fD).toEquiv
  haveI hDfieldModFin : Module.Finite C Dfield := Module.Finite.of_finite
  haveI hDfieldAlg : Algebra.IsAlgebraic C Dfield := Algebra.IsAlgebraic.of_finite C Dfield
  have hfK_apply : ∀ x : K, fK x = embedK (Fq := Fq) K x := fun x => rfl
  have hEq1 : C0.relfinrank (C0 ⊔ Kfield) = Cθfield.relfinrank Kfield := by
    have h := Dfield.relfinrank_sup_sup_eq_relfinrank_of_linearDisjoint
      Kfield Cθfield hCθK_le hldK
    rwa [show Dfield ⊔ Cθfield = C0 from rfl, hsup_eq] at h
  let I : IntermediateField C Ω := Kfield ⊓ C0
  have hCθ_le_I : Cθfield ≤ I := le_inf hCθK_le hCθ_le_C0
  have hposA : 0 < (Kfield ⊓ C0).relfinrank C0 := by
    have hposC0 : 0 < Cθfield.relfinrank C0 := by
      letI : Algebra (↥C) (↥Cθfield) := inferInstance
      letI : IsScalarTower (↥C) (↥Cθfield) Ω := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower (↥C) (↥C) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
      letI : IsScalarTower (↥C) (↥C) D := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let bD := Module.finBasis C D
      let T0 : Set Ω := Set.range (fun i => fD (bD i))
      have hT0fin : T0.Finite := Set.finite_range _
      have hT0int : ∀ x ∈ T0, IsIntegral (↥Cθfield) x := by
        rintro _ ⟨i, rfl⟩
        have hb : IsIntegral C (bD i) := IsIntegral.of_finite C (bD i)
        have htΩ : IsIntegral C (fD (bD i)) := hb.map fD
        exact @IsIntegral.tower_top C (↥Cθfield) Ω _ _ _ _ _ _ _ _ htΩ
      let C0ext : IntermediateField (↥Cθfield) Ω := IntermediateField.extendScalars hCθ_le_C0
      have hadj_eq : IntermediateField.adjoin (↥Cθfield) T0 = C0ext := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          rintro x ⟨i, rfl⟩
          change fD (bD i) ∈ C0
          have hmemD : fD (bD i) ∈ Dfield := fD.mem_fieldRange.mpr ⟨bD i, rfl⟩
          exact (le_sup_left : Dfield ≤ Dfield ⊔ Cθfield) hmemD
        · intro x hx
          have hx0 : x ∈ C0 := hx
          have hx' : x ∈ IntermediateField.adjoin C ((Dfield : Set Ω) ∪ (Cθfield : Set Ω)) := by
            simpa [C0, IntermediateField.sup_def] using hx0
          have hDfield_mem : (Dfield : Set Ω) ⊆
              (IntermediateField.adjoin (↥Cθfield) T0 : Set Ω) := by
            intro z hz
            obtain ⟨d, rfl⟩ := fD.mem_fieldRange.mp hz
            have hd : d = ∑ i, bD.repr d i • bD i := by
              conv_lhs => rw [← bD.sum_repr d]
            have hfd : fD d = ∑ i, algebraMap C Ω (bD.repr d i) * fD (bD i) := by
              conv_lhs => rw [hd]
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Algebra.smul_def]
              change fD (algebraMap C D (bD.repr d i) * bD i) = _
              rw [map_mul, fD.commutes]
            rw [hfd]
            refine IntermediateField.sum_mem _ fun i _ => ?_
            refine IntermediateField.mul_mem _ ?_ ?_
            · have hmemCθ : algebraMap C Ω (bD.repr d i) ∈ Cθfield :=
                IntermediateField.algebraMap_mem Cθfield (bD.repr d i)
              have hmem := IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥Cθfield) T0)
                (⟨algebraMap C Ω (bD.repr d i), hmemCθ⟩ : Cθfield)
              exact (IntermediateField.mem_toSubfield _ _).mpr (by simpa using hmem)
            · exact IntermediateField.subset_adjoin _ T0 ⟨i, rfl⟩
          have hle := IntermediateField.adjoin_le_subfield C
            ((Dfield : Set Ω) ∪ (Cθfield : Set Ω))
            (K := (IntermediateField.adjoin (↥Cθfield) T0).toSubfield)
            (by
              rintro _ ⟨c, rfl⟩
              show algebraMap C Ω c ∈ IntermediateField.adjoin (↥Cθfield) T0
              let cθ : Cθfield := ⟨algebraMap C Ω c, IntermediateField.algebraMap_mem Cθfield c⟩
              have hbase : algebraMap C Ω c = algebraMap (↥Cθfield) Ω cθ := rfl
              rw [hbase]
              exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥Cθfield) T0) cθ)
            (by
              rintro z (hz | hz)
              · exact hDfield_mem hz
              · have hz' : z ∈ Cθfield := hz
                have hmem := IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥Cθfield) T0)
                  (⟨z, hz'⟩ : Cθfield)
                exact (IntermediateField.mem_toSubfield _ _).mpr (by simpa using hmem))
          exact hle hx'
      have hfin : FiniteDimensional (↥Cθfield) C0ext := by
        haveI : Finite T0 := hT0fin.to_subtype
        have h := IntermediateField.finiteDimensional_adjoin (K := ↥Cθfield) (L := Ω)
          (S := T0) hT0int
        rwa [hadj_eq] at h
      rw [IntermediateField.relfinrank_eq_finrank_of_le hCθ_le_C0]
      exact Module.finrank_pos
    have hmulC := IntermediateField.relfinrank_mul_relfinrank hCθ_le_I
      (inf_le_right : I ≤ C0)
    rcases Nat.eq_zero_or_pos (I.relfinrank C0) with h0 | hp
    · rw [h0, mul_zero] at hmulC
      have : Cθfield.relfinrank C0 = 0 := hmulC.symm
      omega
    · simpa [I] using hp
  have hineq : C0.relfinrank (C0 ⊔ Kfield) ≤ I.relfinrank Kfield := by
    have h := relfinrank_sup_le_inf_of_pos C0 Kfield hposA
    rw [sup_comm] at h
    simpa [I] using h
  have hposK : 0 < Cθfield.relfinrank Kfield := by
    -- view Cθfield as a RatFunc Fq-algebra by embedding its base image
    let embRat : RatFunc Fq →+* (↥Cθfield) :=
      RingHom.codRestrict (algebraMap (RatFunc Fq) Ω) Cθfield.toSubfield fun r => by
        rw [IntermediateField.mem_toSubfield]
        have hmemK : algebraMap (RatFunc Fq) K r ∈ CθK :=
          IntermediateField.subset_adjoin C (Set.range (algebraMap (RatFunc Fq) K)) ⟨r, rfl⟩
        have hmem : fK (algebraMap (RatFunc Fq) K r) ∈ Cθfield :=
          (IntermediateField.mem_map CθK).mpr
            ⟨algebraMap (RatFunc Fq) K r, hmemK, rfl⟩
        have hcomp : fK (algebraMap (RatFunc Fq) K r) = algebraMap (RatFunc Fq) Ω r := by
          change embedK (Fq := Fq) K (algebraMap (RatFunc Fq) K r) = _
          exact (embedK (Fq := Fq) K).commutes r
        rwa [hcomp] at hmem
    letI : Algebra (RatFunc Fq) (↥Cθfield) := embRat.toAlgebra
    letI : IsScalarTower (RatFunc Fq) (↥Cθfield) Ω :=
      IsScalarTower.of_algebraMap_eq fun r => rfl
    let bK := Module.finBasis (RatFunc Fq) K
    let T : Set Ω := Set.range (fun i => fK (bK i))
    have hTfin : T.Finite := Set.finite_range _
    have hTint : ∀ x ∈ T, IsIntegral (↥Cθfield) x := by
      rintro _ ⟨i, rfl⟩
      have hb : IsIntegral (RatFunc Fq) (bK i) := IsIntegral.of_finite (RatFunc Fq) (bK i)
      have ht : IsIntegral (RatFunc Fq) (fK (bK i)) := by
        have hmap : IsIntegral (RatFunc Fq) (embedK (Fq := Fq) K (bK i)) :=
          hb.map (embedK (Fq := Fq) K)
        simpa [hfK_apply] using hmap
      exact @IsIntegral.tower_top (RatFunc Fq) (↥Cθfield) Ω _ _ _ _ _ _ _ _ ht
    let Kext : IntermediateField (↥Cθfield) Ω := IntermediateField.extendScalars hCθK_le
    have hadj_eq : IntermediateField.adjoin (↥Cθfield) T = Kext := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro x ⟨i, rfl⟩
        change fK (bK i) ∈ Kfield
        exact fK.mem_fieldRange.mpr ⟨bK i, rfl⟩
      · intro x hx
        have hxK : x ∈ Kfield := hx
        obtain ⟨y, rfl⟩ := fK.mem_fieldRange.mp hxK
        have hy : y = ∑ i, algebraMap (RatFunc Fq) K (bK.repr y i) * bK i := by
          conv_lhs => rw [← bK.sum_repr y]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def]
        rw [hy, map_sum]
        refine IntermediateField.sum_mem _ fun i _ => ?_
        rw [map_mul]
        refine IntermediateField.mul_mem _ ?_ ?_
        · have hbase : fK (algebraMap (RatFunc Fq) K (bK.repr y i)) =
              algebraMap (RatFunc Fq) Ω (bK.repr y i) := by
            change embedK (Fq := Fq) K (algebraMap (RatFunc Fq) K (bK.repr y i)) = _
            exact (embedK (Fq := Fq) K).commutes (bK.repr y i)
          rw [hbase]
          have hmem := IntermediateField.algebraMap_mem (IntermediateField.adjoin (↥Cθfield) T)
            (algebraMap (RatFunc Fq) (↥Cθfield) (bK.repr y i))
          have hcast : ((algebraMap (RatFunc Fq) (↥Cθfield) (bK.repr y i) : ↥Cθfield) : Ω) =
              algebraMap (RatFunc Fq) Ω (bK.repr y i) := by
            rfl
          rw [← hcast]
          exact hmem
        · exact IntermediateField.subset_adjoin _ T ⟨i, rfl⟩
    have hfin : FiniteDimensional (↥Cθfield) Kext := by
      haveI : Finite T := hTfin.to_subtype
      have h := IntermediateField.finiteDimensional_adjoin (K := ↥Cθfield) (L := Ω)
        (S := T) hTint
      rwa [hadj_eq] at h
    rw [IntermediateField.relfinrank_eq_finrank_of_le hCθK_le]
    exact Module.finrank_pos
  have hmul : Cθfield.relfinrank I * I.relfinrank Kfield = Cθfield.relfinrank Kfield :=
    IntermediateField.relfinrank_mul_relfinrank hCθ_le_I inf_le_left
  have hIpos : 0 < I.relfinrank Kfield := by
    rcases Nat.eq_zero_or_pos (I.relfinrank Kfield) with h0 | hp
    · rw [h0, mul_zero] at hmul
      have : Cθfield.relfinrank Kfield = 0 := hmul.symm
      omega
    · exact hp
  have hone : Cθfield.relfinrank I = 1 := by
    have hle' : Cθfield.relfinrank I * I.relfinrank Kfield ≤ 1 * I.relfinrank Kfield := by
      have hc := hineq
      rw [hEq1] at hc
      rw [hmul]
      simpa using hc
    have hle1 : Cθfield.relfinrank I ≤ 1 := Nat.le_of_mul_le_mul_right hle' hIpos
    have hpos' : 0 < Cθfield.relfinrank I := by
      rcases Nat.eq_zero_or_pos (Cθfield.relfinrank I) with h0 | hp
      · rw [h0, zero_mul] at hmul; omega
      · exact hp
    omega
  have hI_eq : I = Cθfield := by
    apply le_antisymm _ hCθ_le_I
    exact IntermediateField.relfinrank_eq_one_iff.mp hone
  have hset_inter : (Kfield : Set Ω) ∩ (C0 : Set Ω) = (Cθfield : Set Ω) := by
    have := congrArg (fun S : IntermediateField C Ω => (S : Set Ω)) hI_eq
    simpa [I] using this
  -- compare with the stated images
  have hKrange : (Kfield : Set Ω) = ((embedK (Fq := Fq) K).fieldRange : Set Ω) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := fK.mem_fieldRange.mp hx
      exact (embedK (Fq := Fq) K).mem_fieldRange.mpr
        ⟨y, (hfK_apply y).symm.trans hy⟩
    · intro hx
      obtain ⟨y, hy⟩ := (embedK (Fq := Fq) K).mem_fieldRange.mp hx
      exact fK.mem_fieldRange.mpr ⟨y, (hfK_apply y).trans hy⟩
  have hC0range : (C0 : Set Ω) = ((embedTwistRational (Fq := Fq) p n).fieldRange : Set Ω) := by
    let f := embedTwistRational (Fq := Fq) p n
    let DθRange : IntermediateField (RatFunc Fq) Ω := f.fieldRange
    have hDfield_range : (Dfield : Set Ω) ⊆ (DθRange : Set Ω) := by
      intro x hx
      obtain ⟨d, rfl⟩ := fD.mem_fieldRange.mp hx
      have hfd : fD d = embedTwistConstants (Fq := Fq) p n d := rfl
      rw [hfd]
      exact f.mem_fieldRange.mpr
        ⟨algebraMap D (twistRational (Fq := Fq) p n) d, rfl⟩
    have hCθ_range : (Cθfield : Set Ω) ⊆ (DθRange : Set Ω) := by
      have hle := IntermediateField.adjoin_le_subfield C
        (Set.range (algebraMap (RatFunc Fq) K))
        (K := Subfield.comap fK.toRingHom DθRange.toSubfield)
        (by
          rintro _ ⟨c, rfl⟩
          have hmem := image_constantField_le_image_twistConstants (Fq := Fq) p n K hdiv
            (Set.mem_range_self (f := fun c : algebraicClosure Fq K =>
              embedK (Fq := Fq) K (c : K)) c)
          obtain ⟨d, hd⟩ := Set.mem_range.mp hmem
          show fK (algebraMap C K c) ∈ DθRange.toSubfield
          have hfkc : fK (algebraMap C K c) = embedK (Fq := Fq) K (c : K) := rfl
          rw [hfkc, ← hd]
          exact f.mem_fieldRange.mpr
            ⟨algebraMap D (twistRational (Fq := Fq) p n) d, rfl⟩)
        (by
          intro x hx
          obtain ⟨r, rfl⟩ := hx
          show fK (algebraMap (RatFunc Fq) K r) ∈ DθRange.toSubfield
          have hfkc : fK (algebraMap (RatFunc Fq) K r) = algebraMap (RatFunc Fq) Ω r := by
            change embedK (Fq := Fq) K (algebraMap (RatFunc Fq) K r) = _
            exact (embedK (Fq := Fq) K).commutes r
          rw [hfkc]
          exact f.mem_fieldRange.mpr
            ⟨algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n) r, f.commutes r⟩)
      intro x hx
      have hx' : x ∈ CθK.map fK := hx
      rw [IntermediateField.mem_map CθK] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      exact hle hy
    have hDθ_le_C0 : (DθRange : Set Ω) ⊆ (C0 : Set Ω) := by
      have hadj : DθRange = IntermediateField.adjoin (RatFunc Fq)
          (Set.range (embedTwistConstants (Fq := Fq) p n)) := by
        change f.fieldRange = _
        rw [AlgHom.fieldRange_eq_map, ← adjoin_twistConstants_eq_top (Fq := Fq) p n,
          IntermediateField.adjoin_map]
        congr 1
        ext y
        constructor
        · rintro ⟨z, ⟨d, rfl⟩, rfl⟩
          exact ⟨d, rfl⟩
        · rintro ⟨d, rfl⟩
          exact ⟨algebraMap D (twistRational (Fq := Fq) p n) d, ⟨d, rfl⟩, rfl⟩
      have hle := IntermediateField.adjoin_le_subfield (RatFunc Fq)
        (Set.range (embedTwistConstants (Fq := Fq) p n))
        (K := C0.toSubfield)
        (by
          intro x hx
          obtain ⟨r, rfl⟩ := hx
          change algebraMap (RatFunc Fq) Ω r ∈ C0
          have hmemCθK : algebraMap (RatFunc Fq) K r ∈ CθK :=
            IntermediateField.subset_adjoin C (Set.range (algebraMap (RatFunc Fq) K))
              ⟨r, rfl⟩
          have hmemCθ : fK (algebraMap (RatFunc Fq) K r) ∈ Cθfield :=
            (IntermediateField.mem_map CθK).mpr
              ⟨algebraMap (RatFunc Fq) K r, hmemCθK, rfl⟩
          have hcomp : fK (algebraMap (RatFunc Fq) K r) = algebraMap (RatFunc Fq) Ω r := by
            change embedK (Fq := Fq) K (algebraMap (RatFunc Fq) K r) = _
            exact (embedK (Fq := Fq) K).commutes r
          rw [hcomp] at hmemCθ
          exact hCθ_le_C0 hmemCθ)
        (by
          intro x hx
          obtain ⟨d, rfl⟩ := hx
          show embedTwistConstants (Fq := Fq) p n d ∈ C0.toSubfield
          have hmemD : fD d ∈ Dfield := fD.mem_fieldRange.mpr ⟨d, rfl⟩
          have hfd : fD d = embedTwistConstants (Fq := Fq) p n d := rfl
          rw [← hfd]
          exact (le_sup_left : Dfield ≤ Dfield ⊔ Cθfield) hmemD)
      intro x hx
      rw [hadj] at hx
      exact hle hx
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ IntermediateField.adjoin C ((Dfield : Set Ω) ∪ (Cθfield : Set Ω)) := by
        simpa [C0, IntermediateField.sup_def] using hx
      have hle := IntermediateField.adjoin_le_subfield C
        ((Dfield : Set Ω) ∪ (Cθfield : Set Ω)) (K := DθRange.toSubfield)
        (by
          rintro _ ⟨c, rfl⟩
          show algebraMap C Ω c ∈ DθRange.toSubfield
          have hspec := embedTwistConstants_constantEmbeddingFun (Fq := Fq) p n K hdiv c
          have hΩ : algebraMap C Ω c = embedK (Fq := Fq) K (c : K) := rfl
          rw [hΩ, ← hspec]
          exact f.mem_fieldRange.mpr
            ⟨algebraMap D (twistRational (Fq := Fq) p n) (e c), rfl⟩)
        (by
          rintro x (hx | hx)
          · exact hDfield_range hx
          · exact hCθ_range hx)
      exact hle hx'
    · exact hDθ_le_C0
  have hCθK_eq : (CθK : Set K) = (constantThetaField (Fq := Fq) K : Set K) := by
    apply Set.Subset.antisymm
    · have hle := IntermediateField.adjoin_le_subfield C
        (Set.range (algebraMap (RatFunc Fq) K))
        (K := (constantThetaField (Fq := Fq) K).toSubfield)
        (by
          rintro _ ⟨c, rfl⟩
          change (c : K) ∈ constantThetaField (Fq := Fq) K
          exact IntermediateField.subset_adjoin (RatFunc Fq)
            (algebraicClosure Fq K : Set K) c.2)
        (by
          intro x hx
          obtain ⟨r, rfl⟩ := hx
          exact IntermediateField.algebraMap_mem
            (constantThetaField (Fq := Fq) K) r)
      intro x hx
      exact hle hx
    · have hle := IntermediateField.adjoin_le_subfield (RatFunc Fq)
        (algebraicClosure Fq K : Set K) (K := CθK.toSubfield)
        (by
          intro x hx
          obtain ⟨r, rfl⟩ := hx
          exact IntermediateField.subset_adjoin C
            (Set.range (algebraMap (RatFunc Fq) K)) ⟨r, rfl⟩)
        (by
          intro x hx
          have hmem := IntermediateField.algebraMap_mem CθK (⟨x, hx⟩ : C)
          simpa using hmem)
      intro x hx
      exact hle hx
  have hCθrange : (Cθfield : Set Ω) =
      (((constantThetaField (Fq := Fq) K).map (embedK (Fq := Fq) K) :
        IntermediateField (RatFunc Fq) Ω) : Set Ω) := by
    rw [show (Cθfield : Set Ω) = fK '' (CθK : Set K) from by
      rw [show Cθfield = CθK.map fK from rfl, IntermediateField.coe_map]]
    rw [IntermediateField.coe_map, hCθK_eq]
    ext x
    constructor <;> rintro ⟨y, hy, rfl⟩
    · exact ⟨y, hy, (hfK_apply y).symm⟩
    · exact ⟨y, hy, hfK_apply y⟩
  have hfin : (((embedK (Fq := Fq) K).fieldRange ⊓
        (embedTwistRational (Fq := Fq) p n).fieldRange :
          IntermediateField (RatFunc Fq) Ω) : Set Ω) =
      (((constantThetaField (Fq := Fq) K).map (embedK (Fq := Fq) K) :
        IntermediateField (RatFunc Fq) Ω) : Set Ω) := by
    change ((embedK (Fq := Fq) K).fieldRange : Set Ω) ∩
        ((embedTwistRational (Fq := Fq) p n).fieldRange : Set Ω) =
      (((constantThetaField (Fq := Fq) K).map (embedK (Fq := Fq) K) :
        IntermediateField (RatFunc Fq) Ω) : Set Ω)
    rw [← hKrange, ← hC0range, ← hCθrange]
    exact hset_inter
  exact SetLike.coe_injective hfin


/-- **T02a-2a**, twist form: for the twist degree `n = a * order σ`, the intersection of `K`
and `D(theta)` in the common closure is `C(theta)`. -/
theorem fieldRange_inter_twistRational_eq_constantTheta_of_twist
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    (embedK (Fq := Fq) K).fieldRange ⊓
        (embedTwistRational (Fq := Fq) p (a * orderOf σ)).fieldRange =
      (constantThetaField (Fq := Fq) K).map (embedK (Fq := Fq) K) := by
  have : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  have hdiv := finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat
  exact fieldRange_inter_twistRational_eq_constantTheta (Fq := Fq) p
    (a * orderOf σ) K hdiv


attribute [instance] IntermediateField.instSMulSubtypeMem

end CarlitzAxSchanuel.Chebotarev
