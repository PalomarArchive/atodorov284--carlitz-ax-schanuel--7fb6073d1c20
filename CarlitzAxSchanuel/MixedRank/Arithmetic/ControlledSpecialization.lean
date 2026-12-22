module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.TopSpecialization

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Controlled specialization for top-operator pair vanishing

We assemble `pairVanishes_of_controlled_block_of_cofinalCount`: for algebraic closed `C`,
controlled kernel matrices of `M = P + Q·blockOp` have vanishing top-operator pair tensors over
`kBlock C r`.  The proof specializes over the finite constant-field base `RatFunc Fql`
constructed from the `q^r`-fixed constants (`RatConstEmbedding`), keeping the base block field
`kBlock C r` fixed; supplies the pair-tensor-preserving kernel/truncation transport and
gives vanishing for the mapped algebraic/truncated matrices.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct RatFunc nonZeroDivisors

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {D : Type*} [Field D] [Fintype D] [Algebra Fq D]

/-- The coefficient map `RatFunc Fq →+* RatFunc D` induced by a field extension `Fq → D`. -/
noncomputable def ratFuncMapRing (Fq D : Type*) [Field Fq] [Field D] [Algebra Fq D] :
    RatFunc Fq →+* RatFunc D :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap Fq D))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap Fq D).injective))

lemma ratFuncMapRing_X :
    ratFuncMapRing Fq D RatFunc.X = RatFunc.X := by
  unfold ratFuncMapRing
  rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply]
  simp [RatFunc.num_X, RatFunc.denom_X]

lemma ratFuncMapRing_C (c : Fq) :
    ratFuncMapRing Fq D (RatFunc.C c) = RatFunc.C (algebraMap Fq D c) := by
  unfold ratFuncMapRing
  rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply]
  simp [RatFunc.num_C, RatFunc.denom_C]

lemma ratFuncMapRing_poly_apply (p : Fq[X]) :
    ratFuncMapRing Fq D (algebraMap Fq[X] (RatFunc Fq) p) =
      algebraMap D[X] (RatFunc D) (p.map (algebraMap Fq D)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
      rw [show Polynomial.monomial n a =
          Polynomial.C a * Polynomial.X ^ n from
        Polynomial.C_mul_X_pow_eq_monomial.symm]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow]
      have hC : ratFuncMapRing Fq D (algebraMap Fq[X] (RatFunc Fq) (Polynomial.C a)) =
          algebraMap D[X] (RatFunc D) (Polynomial.C (algebraMap Fq D a)) := by
        have h1 : algebraMap Fq[X] (RatFunc Fq) (Polynomial.C a) = RatFunc.C a := by
          change ((algebraMap Fq[X] (RatFunc Fq)).comp (Polynomial.C : Fq →+* Fq[X])) a = RatFunc.C a
          rw [RatFunc.algebraMap_comp_C]
        rw [h1, ratFuncMapRing_C]
        simp [RatFunc.algebraMap_eq_C]
      have hX : ratFuncMapRing Fq D (algebraMap Fq[X] (RatFunc Fq) Polynomial.X) =
          algebraMap D[X] (RatFunc D) Polynomial.X := by
        rw [RatFunc.algebraMap_X, ratFuncMapRing_X, ← RatFunc.algebraMap_X (K := D)]
      rw [hC, hX]

noncomputable def ratFuncMapAlg (Fq D : Type*) [Field Fq] [Field D] [Algebra Fq D] :
    Algebra (RatFunc Fq) (RatFunc D) :=
  (ratFuncMapRing Fq D).toAlgebra

lemma ratFuncMapAlg_isScalarTower :
    letI : Algebra (RatFunc Fq) (RatFunc D) := ratFuncMapAlg Fq D
    IsScalarTower Fq (RatFunc Fq) (RatFunc D) := by
  letI : Algebra (RatFunc Fq) (RatFunc D) := ratFuncMapAlg Fq D
  apply IsScalarTower.of_algebraMap_eq
  intro c
  have hL : (algebraMap Fq (RatFunc Fq)) c = RatFunc.C c := by
    rw [RatFunc.algebraMap_eq_C]
  have hR : (algebraMap Fq (RatFunc D)) c = RatFunc.C (algebraMap Fq D c) := by
    rw [IsScalarTower.algebraMap_apply Fq D (RatFunc D) c, RatFunc.algebraMap_eq_C]
  rw [hL, hR]
  change RatFunc.C (algebraMap Fq D c) = ratFuncMapRing Fq D (RatFunc.C c)
  rw [ratFuncMapRing_C]

lemma ratFuncMapAlg_isAlgebraic [Fintype D] :
    letI : Algebra (RatFunc Fq) (RatFunc D) := ratFuncMapAlg Fq D
    Algebra.IsAlgebraic (RatFunc Fq) (RatFunc D) := by
  letI : Algebra (RatFunc Fq) (RatFunc D) := ratFuncMapAlg Fq D
  have hst : IsScalarTower Fq (RatFunc Fq) (RatFunc D) := ratFuncMapAlg_isScalarTower
  have hX : (algebraMap (RatFunc Fq) (RatFunc D)) RatFunc.X = RatFunc.X := ratFuncMapRing_X
  haveI : FiniteDimensional Fq D := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic Fq D := { isAlgebraic := fun x => IsAlgebraic.of_finite Fq x }
  have hgen : ∀ d : D, IsAlgebraic (RatFunc Fq) (algebraMap D (RatFunc D) d) := by
    intro d
    have hd : IsAlgebraic Fq d := IsAlgebraic.of_finite Fq d
    have hmap : IsAlgebraic Fq ((algebraMap D (RatFunc D)) d) :=
      IsAlgebraic.algHom (IsScalarTower.toAlgHom Fq D (RatFunc D)) hd
    exact IsAlgebraic.tower_top (RatFunc Fq) hmap
  let S : IntermediateField (RatFunc Fq) (RatFunc D) :=
    IntermediateField.adjoin (RatFunc Fq) (Set.range (algebraMap D (RatFunc D)))
  have htop : S = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    have hpoly : ∀ p : D[X], algebraMap D[X] (RatFunc D) p ∈ S := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          rw [map_add]
          exact S.add_mem hp hq
      | monomial n a =>
          rw [RatFunc.algebraMap_monomial]
          have ha : RatFunc.C a ∈ S := by
            have : RatFunc.C a = algebraMap D (RatFunc D) a := rfl
            rw [this]
            exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
          have hXmem : RatFunc.X ∈ S := by
            rw [← hX]
            exact S.algebraMap_mem RatFunc.X
          exact S.mul_mem ha (S.pow_mem hXmem n)
    have hnum := RatFunc.num_div_denom x
    rw [← hnum]
    exact S.div_mem (hpoly x.num) (hpoly x.denom)
  letI : Algebra (RatFunc Fq) S := S.algebra'
  have hAdjAlg : Algebra.IsAlgebraic (RatFunc Fq) S :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (RatFunc Fq) (RatFunc D)).mpr (by
      rintro x ⟨d, rfl⟩
      exact hgen d)
  refine Algebra.IsAlgebraic.mk fun x => ?_
  let x' : S := ⟨x, by rw [htop]; trivial⟩
  have hx' : IsAlgebraic (RatFunc Fq) x' := hAdjAlg.isAlgebraic x'
  exact (IntermediateField.isAlgebraic_iff (S := S) (x := x')).mp hx'

variable {C : Type v} [Field C] [Algebra Fq C] [Algebra (RatFunc Fq) C]
  [IsScalarTower Fq (RatFunc Fq) C]
  [Algebra Fq[X] C] [IsScalarTower Fq Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
variable {p : ℕ} [Fact p.Prime] [CharP C p]

/-- Strengthened constant-field embedding with `RatConstEmbedding`-style base structure plus
algebraicity of `RatFunc Fql` over `RatFunc Fq`. -/
structure StrongRatConstEmbedding
    (Fq : Type u) [Field Fq] [Fintype Fq]
    (C : Type v) [Field C] [Algebra Fq C] [Algebra (RatFunc Fq) C]
    [IsScalarTower Fq (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] (r : ℕ) where
  Fql : Type v
  [field : Field Fql]
  [fintype : Fintype Fql]
  [algebraFq : Algebra Fq Fql]
  [algebraRF : Algebra (RatFunc Fql) C]
  [algebraRFq_RF : Algebra (RatFunc Fq) (RatFunc Fql)]
  theta_compat : algebraMap (RatFunc Fql) C RatFunc.X = algebraMap (RatFunc Fq) C RatFunc.X
  ratFunc_injective : Function.Injective (algebraMap (RatFunc Fql) C)
  isScalarTower : IsScalarTower (RatFunc Fq) (RatFunc Fql) C
  kBlock_subset_range : ∀ x ∈ kBlock (Fq := Fq) C r,
    ∃ y : RatFunc Fql, algebraMap (RatFunc Fql) C y = x
  ratFunc_isAlgebraic : letI := algebraRFq_RF; Algebra.IsAlgebraic (RatFunc Fq) (RatFunc Fql)

attribute [instance] StrongRatConstEmbedding.field StrongRatConstEmbedding.fintype
  StrongRatConstEmbedding.algebraFq StrongRatConstEmbedding.algebraRF
  StrongRatConstEmbedding.algebraRFq_RF StrongRatConstEmbedding.isScalarTower

/-- Existence of a strengthened constant-field embedding for every rank `r > 0` over an
arbitrary algebraically closed field `C`. -/
theorem nonempty_strongRatConstEmbedding [IsAlgClosed C]
    (hp : p = ringChar Fq) (r : ℕ) (hr : 0 < r) :
    Nonempty (StrongRatConstEmbedding (Fq := Fq) (C := C) (p := p) r) := by
  classical
  haveI hcharFq : CharP Fq p := hp ▸ ringChar.charP Fq
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  haveI : Finite Fq := Finite.of_fintype Fq
  let f : ℕ := Module.finrank (ZMod p) Fq
  have hf : Fintype.card Fq = p ^ f := (FiniteField.pow_finrank_eq_card p Fq).symm
  let D : IntermediateField Fq C := fixedRankSubfield (Fq := Fq) (C := C) (p := p) f hf r
  haveI : Finite D := fixedRankSubfield_finite (Fq := Fq) (C := C) (p := p) f hf r hr
  haveI : Fintype D := Fintype.ofFinite D
  haveI : FiniteDimensional Fq D := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic Fq D :=
    { isAlgebraic := fun x => IsAlgebraic.of_finite Fq x }
  let θ : C := algebraMap (RatFunc Fq) C RatFunc.X
  have htrans_Fq : Transcendental Fq θ := by
    have htheta_inj : Function.Injective (algebraMap (RatFunc Fq) C) := by
      intro x y hxy
      have hzero : x - y = 0 := by
        by_contra hne
        have hmul := mul_inv_cancel₀ hne
        have hmap := congrArg (algebraMap (RatFunc Fq) C) hmul
        rw [map_mul, map_one, map_sub, hxy, sub_self, zero_mul] at hmap
        exact one_ne_zero hmap.symm
      exact sub_eq_zero.mp hzero
    have H : Transcendental Fq (RatFunc.X : RatFunc Fq) := RatFunc.transcendental_X
    refine H.ringHom_of_comp_eq (f := RingHom.id Fq) (g := algebraMap (RatFunc Fq) C)
      ?_ htheta_inj ?_
    · intro x; exact ⟨x, rfl⟩
    · ext c; exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) C c
  have htrans_D : Transcendental D θ := htrans_Fq.extendScalars D
  let φpoly : D[X] →ₐ[D] C := Polynomial.aeval (R := D) (A := C) θ
  have hφpoly_inj : Function.Injective φpoly := by
    have h := (transcendental_iff_injective (R := D) (A := C) (x := θ)).mp htrans_D
    simpa [φpoly] using h
  have hφdiv : (D[X])⁰ ≤ (C)⁰.comap φpoly :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφpoly_inj
  let ratMap : RatFunc D →ₐ[D] C := RatFunc.liftAlgHom φpoly hφdiv
  have hrat_inj : Function.Injective ratMap :=
    RatFunc.liftAlgHom_injective _ hφpoly_inj
  let instAlgRD : Algebra (RatFunc D) C := ratMap.toRingHom.toAlgebra
  letI : Algebra (RatFunc D) C := instAlgRD
  let instRFq_RD : Algebra (RatFunc Fq) (RatFunc D) := ratFuncMapAlg Fq D
  letI : Algebra (RatFunc Fq) (RatFunc D) := instRFq_RD
  have hRK_map_rh : (algebraMap (RatFunc D) C : RatFunc D →+* C) = ratMap.toRingHom :=
    RingHom.algebraMap_toAlgebra ratMap.toRingHom
  have hRK_map : ∀ x : RatFunc D, algebraMap (RatFunc D) C x = ratMap x := fun x => by
    simpa using RingHom.congr_fun hRK_map_rh x
  have hRF_RD_map_rh : (algebraMap (RatFunc Fq) (RatFunc D) : RatFunc Fq →+* RatFunc D) =
      ratFuncMapRing Fq D :=
    RingHom.algebraMap_toAlgebra (ratFuncMapRing Fq D)
  have hratMap_poly : ∀ q : D[X], ratMap (algebraMap D[X] (RatFunc D) q) = φpoly q := by
    intro q
    have h1 : algebraMap D[X] (RatFunc D) q = algebraMap D[X] (RatFunc D) q /
        algebraMap D[X] (RatFunc D) 1 := by simp
    rw [h1, RatFunc.liftAlgHom_apply_div]
    simp
  have htheta : algebraMap (RatFunc D) C RatFunc.X =
      algebraMap (RatFunc Fq) C RatFunc.X := by
    rw [hRK_map, ← RatFunc.algebraMap_X (K := D), hratMap_poly Polynomial.X]
    simp [φpoly, θ]
  have hRK_inj : Function.Injective (algebraMap (RatFunc D) C) := by
    intro x y hxy
    apply hrat_inj
    simpa [hRK_map] using hxy
  have hst : IsScalarTower (RatFunc Fq) (RatFunc D) C := by
    have hcomp : (algebraMap (RatFunc Fq) C : RatFunc Fq →+* C) =
        ((algebraMap (RatFunc D) C : RatFunc D →+* C)).comp
          (algebraMap (RatFunc Fq) (RatFunc D) : RatFunc Fq →+* RatFunc D) := by
      apply IsFractionRing.ringHom_ext (A := Fq[X]) (K := RatFunc Fq) (L := C)
      intro q
      have hL : algebraMap (RatFunc Fq) C (algebraMap Fq[X] (RatFunc Fq) q) =
          algebraMap Fq[X] C q := (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) C q).symm
      have hR : algebraMap (RatFunc D) C
          (algebraMap (RatFunc Fq) (RatFunc D) (algebraMap Fq[X] (RatFunc Fq) q)) =
          algebraMap Fq[X] C q := by
        rw [hRF_RD_map_rh, ratFuncMapRing_poly_apply]
        change ratMap (algebraMap D[X] (RatFunc D) (q.map (algebraMap Fq D))) = _
        rw [hratMap_poly]
        change Polynomial.aeval (R := D) (A := C) θ (q.map (algebraMap Fq D)) = _
        rw [Polynomial.aeval_map_algebraMap (R := Fq) (A := D) (B := C) (x := θ) q]
        exact aeval_theta_eq_algebraMap_any (Fq := Fq) (C := C) q
      change algebraMap (RatFunc Fq) C (algebraMap Fq[X] (RatFunc Fq) q) =
        algebraMap (RatFunc D) C
          (algebraMap (RatFunc Fq) (RatFunc D) (algebraMap Fq[X] (RatFunc Fq) q))
      rw [hL, hR]
    exact IsScalarTower.of_algebraMap_eq (fun x => RingHom.congr_fun hcomp x)
  have hratMap_C : ∀ d : D, ratMap (algebraMap D (RatFunc D) d) = d := by
    intro d; exact ratMap.commutes d
  have hkBlock : ∀ x ∈ kBlock (Fq := Fq) C r,
      ∃ y : RatFunc D, algebraMap (RatFunc D) C y = x := by
    intro x hx
    have hle : kBlock (Fq := Fq) C r ≤ (ratMap : RatFunc D →+* C).fieldRange := by
      refine Subfield.closure_le.mpr ?_
      rintro y (⟨s, rfl⟩ | hfix)
      · refine ⟨algebraMap (RatFunc Fq) (RatFunc D) s, ?_⟩
        exact (IsScalarTower.algebraMap_apply (RatFunc Fq) (RatFunc D) C s).symm
      · have hfix' : y^(p^(f*r)) = y := by
          change y ^ qRank (Fq := Fq) r = y at hfix
          have hcard : qRank (Fq := Fq) r = p ^ (f * r) := by
            dsimp [qRank]; rw [hf, ← pow_mul]
          rwa [← hcard]
        let yD : D := ⟨y, hfix'⟩
        refine ⟨algebraMap D (RatFunc D) yD, ?_⟩
        change ratMap (algebraMap D (RatFunc D) yD) = (yD : C)
        exact hratMap_C yD
    obtain ⟨y, hy⟩ := hle hx
    exact ⟨y, by simpa [hRK_map] using hy⟩
  have hratAlg : letI := ratFuncMapAlg Fq D; Algebra.IsAlgebraic (RatFunc Fq) (RatFunc D) :=
    ratFuncMapAlg_isAlgebraic (Fq := Fq) (D := D)
  refine ⟨{
    Fql := D
    field := inferInstance
    fintype := inferInstance
    algebraFq := inferInstance
    algebraRF := instAlgRD
    algebraRFq_RF := instRFq_RD
    theta_compat := htheta
    ratFunc_injective := hRK_inj
    isScalarTower := hst
    kBlock_subset_range := hkBlock
    ratFunc_isAlgebraic := hratAlg }⟩


/-- Controlled specialization for top-operator pair vanishing: for an
algebraically closed field `C`, kernel matrices `L, R` of `P + Q·blockOp` whose coefficients are
controlled have vanishing top-operator pair tensors over `kBlock C (B.rank i)` for every
retained block `i` of `L * Q`. -/
theorem pairVanishes_of_controlled_block_of_cofinalCount
    {C : Type*} [Field C] [IsAlgClosed C]
    [Algebra Fq C] [Algebra (RatFunc Fq) C] [IsScalarTower Fq (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
    (p : ℕ) [Fact p.Prime] [CharP C p]
    (hp : p = ringChar Fq) (B : Blocks) (f : ℕ) (hf : Fintype.card Fq = p ^ f) {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * R = 0)
    (hLc : CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) L)
    (hRc : CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B C p) R) :
    ∀ i ∈ retainedBlocks B (L * Q),
      PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := B.rank i)
        (fun α ν => UrankTop (Fq := Fq) p B (L * Q) i
          (bmaxRank B (L * Q) (B.rank i)) α ν)
        (fun ν β => R (B.inputEquiv ⟨i, ν⟩) β) := by
  classical
  haveI : PerfectRing C p := IsAlgClosed.perfectRing C p
  intro i hi
  let k : Subfield C := kBlock (Fq := Fq) C (B.rank i)
  letI : Algebra k C := Subfield.toAlgebra k
  change PairVanishesOver (C := C) (p := p) k
    (fun α ν => UrankTop (Fq := Fq) p B (L * Q) i
      (bmaxRank B (L * Q) (B.rank i)) α ν)
    (fun ν β => R (B.inputEquiv ⟨i, ν⟩) β)
  intro i0 j0 α β
  by_contra hne
  let r : ℕ := B.rank i
  have hrpos : 0 < r := B.rank_pos i
  obtain ⟨E⟩ := nonempty_strongRatConstEmbedding (Fq := Fq) (C := C) (p := p) hp r hrpos
  letI : Field E.Fql := E.field
  letI : Fintype E.Fql := E.fintype
  letI : Algebra Fq E.Fql := E.algebraFq
  letI : Algebra (RatFunc E.Fql) C := E.algebraRF
  letI : Algebra (RatFunc Fq) (RatFunc E.Fql) := E.algebraRFq_RF
  haveI hstD : IsScalarTower (RatFunc Fq) (RatFunc E.Fql) C := E.isScalarTower
  haveI hAlgD : Algebra.IsAlgebraic (RatFunc Fq) (RatFunc E.Fql) := E.ratFunc_isAlgebraic
  -- target top-operator family and its pair factors
  let A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p) := L * Q
  let U : Fin s → Fin (B.width i) → SkewSeries C p := fun α ν =>
    UrankTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i)) α ν
  let aν : Fin (B.width i) → C := fun ν =>
    (iterateFrobeniusEquiv C p i0).symm ((U α ν).coeff i0)
  let bν : Fin (B.width i) → C := fun ν =>
    (R (B.inputEquiv ⟨i, ν⟩) β).coeff j0
  have hbmax : bmaxRank B A (B.rank i) = blockLeading B A i :=
    bmaxRank_eq_of_rank B A i
  -- polynomial bounds for P and Q
  obtain ⟨cL, SL, hSL_ctrl, hctrlL⟩ := hLc
  obtain ⟨cR, SR, hSR_ctrl, hctrlR⟩ := hRc
  choose dP hdP using fun ij : Fin s × Fin B.totalInputs => hP ij.1 ij.2
  choose dQ hdQ using fun ij : Fin s × Fin B.totalOutputs => hQ ij.1 ij.2
  let DP := (Finset.univ : Finset (Fin s × Fin B.totalInputs)).sup dP
  let DQ := (Finset.univ : Finset (Fin s × Fin B.totalOutputs)).sup dQ
  have hPzero : ∀ i j t, DP ≤ t → (P i j).coeff t = 0 := by
    intro i j t ht
    exact hdP (i, j) t (le_trans (Finset.le_sup (f := dP) (Finset.mem_univ (i, j))) ht)
  have hQzero : ∀ i j t, DQ ≤ t → (Q i j).coeff t = 0 := by
    intro i j t ht
    exact hdQ (i, j) t (le_trans (Finset.le_sup (f := dQ) (Finset.mem_univ (i, j))) ht)
  let M : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p) :=
    P + Q * blockOp (Fq := Fq) B C p
  let G1 : Finset C := (Finset.univ : Finset ((Fin s × Fin B.totalInputs) × Fin DP)).image
    (fun idx => (P idx.1.1 idx.1.2).coeff (idx.2 : ℕ))
  let G2 : Finset C := (Finset.univ : Finset ((Fin s × Fin B.totalOutputs) × Fin DQ)).image
    (fun idx => (Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ))
  let G3 : Finset C := (Finset.univ : Finset (Fin (B.width i))).image aν
  let G4 : Finset C := (Finset.univ : Finset (Fin (B.width i))).image bν
  let Gtot : Finset C := G1 ∪ G2 ∪ SL ∪ SR ∪ G3 ∪ G4
  have memG1 : ∀ x ∈ G1, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memG2 : ∀ x ∈ G2, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memSL : ∀ x ∈ SL, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memSR : ∀ x ∈ SR, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memG3 : ∀ x ∈ G3, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memG4 : ∀ x ∈ G4, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  let Balg : Subalgebra (RatFunc E.Fql) C :=
    Algebra.adjoin (RatFunc E.Fql) (Gtot : Set C)
  have hG_B : ∀ x ∈ Gtot, x ∈ Balg := fun x hx =>
    Algebra.subset_adjoin (by simpa using hx)
  have hG1_B : ∀ x ∈ G1, x ∈ Balg := fun x hx => hG_B x (memG1 x hx)
  have hG2_B : ∀ x ∈ G2, x ∈ Balg := fun x hx => hG_B x (memG2 x hx)
  have hSL_B : ∀ x ∈ SL, x ∈ Balg := fun x hx => hG_B x (memSL x hx)
  have hSR_B : ∀ x ∈ SR, x ∈ Balg := fun x hx => hG_B x (memSR x hx)
  have hG3_B : ∀ x ∈ G3, x ∈ Balg := fun x hx => hG_B x (memG3 x hx)
  have hG4_B : ∀ x ∈ G4, x ∈ Balg := fun x hx => hG_B x (memG4 x hx)
  have haν_B : ∀ ν : Fin (B.width i), aν ν ∈ Balg := fun ν =>
    hG3_B _ (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)
  have hbν_B : ∀ ν : Fin (B.width i), bν ν ∈ Balg := fun ν =>
    hG4_B _ (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)
  have hP_B : ∀ i j t, (P i j).coeff t ∈ Balg := by
    intro i j t
    by_cases ht : t < DP
    · refine hG1_B _ (Finset.mem_image.mpr ⟨((i, j), (⟨t, ht⟩ : Fin DP)), Finset.mem_univ _, rfl⟩)
    · have hz : (P i j).coeff t = 0 := hPzero i j t (le_of_not_gt ht)
      rw [hz]; exact Balg.zero_mem
  have hQ_B : ∀ i j t, (Q i j).coeff t ∈ Balg := by
    intro i j t
    by_cases ht : t < DQ
    · refine hG2_B _ (Finset.mem_image.mpr ⟨((i, j), (⟨t, ht⟩ : Fin DQ)), Finset.mem_univ _, rfl⟩)
    · have hz : (Q i j).coeff t = 0 := hQzero i j t (le_of_not_gt ht)
      rw [hz]; exact Balg.zero_mem
  have hF_B : ∀ row col t, (blockOp (Fq := Fq) B C p row col).coeff t ∈ Balg := by
    intro row col t
    by_cases hcol : col = B.inputEquiv
        (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ : Blocks.InputIdx B)
    · have hcoeff : (blockOp (Fq := Fq) B C p row col).coeff t =
          algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) := by
        rw [blockOp_apply]
        simp only [hcol, if_true, expRankOp_coeff]
      rw [hcoeff]
      have hC : algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) =
          algebraMap (RatFunc E.Fql) C (algebraMap (RatFunc Fq) (RatFunc E.Fql) _) :=
        IsScalarTower.algebraMap_apply (RatFunc Fq) (RatFunc E.Fql) C _
      rw [hC]
      exact Balg.algebraMap_mem _
    · have hzero : (blockOp (Fq := Fq) B C p row col).coeff t = 0 := by
        rw [blockOp_apply]; simp only [hcol, if_false, SkewSeries.coeff_zero]
      rw [hzero]; exact Balg.zero_mem
  have hQF_B : ∀ i j t, ((Q * blockOp (Fq := Fq) B C p) i j).coeff t ∈ Balg := by
    intro i j t
    have hsum : ((Q * blockOp (Fq := Fq) B C p) i j).coeff t =
        ∑ ν : Fin B.totalOutputs, (Q i ν * (blockOp (Fq := Fq) B C p) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (blockOp (Fq := Fq) B C p) ν j) Finset.univ
    rw [hsum]
    refine Balg.sum_mem fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Balg.sum_mem fun x _ => ?_
    exact Balg.mul_mem (hQ_B i ν x.1) (Balg.pow_mem (hF_B ν j x.2) _)
  have hM_B : ∀ i j t, (M i j).coeff t ∈ Balg := by
    intro i j t
    have h : (M i j).coeff t =
        (P i j).coeff t + ((Q * blockOp (Fq := Fq) B C p) i j).coeff t := rfl
    rw [h]
    exact Balg.add_mem (hP_B i j t) (hQF_B i j t)
  let Wfin : Finset C :=
    ((Finset.univ : Finset (Fin (B.width i))).image aν) ∪
      ((Finset.univ : Finset (Fin (B.width i))).image bν)
  let V : Submodule (RatFunc E.Fql) C := Submodule.span (RatFunc E.Fql) (Wfin : Set C)
  have hW_B : ∀ y ∈ Wfin, y ∈ Balg := by
    intro y hy
    have hy' : y ∈ (Finset.univ : Finset (Fin (B.width i))).image aν ∪
        (Finset.univ : Finset (Fin (B.width i))).image bν := by simpa [Wfin] using hy
    rcases Finset.mem_union.mp hy' with h | h
    · obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp h
      exact haν_B ν
    · obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp h
      exact hbν_B ν
  have hV_B : ∀ x ∈ V, x ∈ Balg := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hW_B y hy
    | zero => exact Balg.zero_mem
    | add y z _ _ ihy ihz => exact Balg.add_mem ihy ihz
    | smul c y _ ihy =>
      have e : c • y = algebraMap (RatFunc E.Fql) C c * y := Algebra.smul_def c y
      rw [e]
      exact Balg.mul_mem (Balg.algebraMap_mem c) ihy
  let rr := Module.finrank (RatFunc E.Fql) V
  let bb : Module.Basis (Fin rr) (RatFunc E.Fql) V := Module.finBasis (RatFunc E.Fql) V
  let wK : Fin rr → C := fun t => (bb t : C)
  have hwK_B : ∀ t, wK t ∈ Balg := fun t => hV_B (wK t) (bb t).2
  let wB : Fin rr → Balg := fun t => ⟨wK t, hwK_B t⟩
  have hwK_li : LinearIndependent (RatFunc E.Fql) wK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hb := bb.linearIndependent
    rw [Fintype.linearIndependent_iff] at hb
    apply hb c
    apply Subtype.ext
    simpa [wK] using hc
  have hwB_li : LinearIndependent (RatFunc E.Fql) wB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hK : (∑ t, c t • wK t) = 0 := by
      have hval := congrArg (fun x : Balg => (x : C)) hc
      simpa [wB, wK] using hval
    exact (Fintype.linearIndependent_iff.mp hwK_li) c hK
  obtain ⟨ψB, hψB_alg, hψB_li⟩ :=
    exists_specialization_alg (Fq := E.Fql) (K := C) Gtot wB hwB_li
  let Bsub : Subring C := Balg.toSubring
  obtain ⟨Rsub, hBR, ψ', hRmem, hRagree⟩ :=
    exists_perfect_extension (K := C) (p := p) Bsub ψB.toRingHom
  let φ : C → C := fun x => if h : x ∈ Rsub then ψ' ⟨x, h⟩ else 0
  have hφ_mem : ∀ x (hx : x ∈ Rsub), φ x = ψ' ⟨x, hx⟩ := by
    intro x hx
    simp [φ, hx]
  have hφ : ∀ x : Rsub, φ x = ψ' x := by
    intro x
    exact hφ_mem x x.2
  have hRroot : ∀ x : C, x ^ p ∈ Rsub → x ∈ Rsub := by
    intro x hx
    obtain ⟨k, hk⟩ := (hRmem (x ^ p)).mp hx
    apply (hRmem x).mpr
    refine ⟨k + 1, ?_⟩
    have e : (x ^ p) ^ (p ^ k) = x ^ (p ^ (k + 1)) := by
      rw [← pow_mul, pow_succ']
    rw [← e]; exact hk
  have hRroot_iter : ∀ (k : ℕ) (x : C), x ^ (p ^ k) ∈ Rsub → x ∈ Rsub := by
    intro k
    induction k with
    | zero =>
      intro x h
      simpa using h
    | succ k ih =>
      intro x h
      have hy : (x ^ p) ^ (p ^ k) = x ^ (p ^ (k + 1)) := by
        rw [← pow_mul, pow_succ']
      exact hRroot x (ih (x ^ p) (by rw [hy]; exact h))
  have hB_R : ∀ x : C, x ∈ Balg → x ∈ Rsub := fun x hx => hBR hx
  have hP_R : ∀ i j t, (P i j).coeff t ∈ Rsub := fun i j t => hB_R _ (hP_B i j t)
  have hQ_R : ∀ i j t, (Q i j).coeff t ∈ Rsub := fun i j t => hB_R _ (hQ_B i j t)
  have hF_R : ∀ row col t, (blockOp (Fq := Fq) B C p row col).coeff t ∈ Rsub :=
    fun row col t => hB_R _ (hF_B row col t)
  have hM_R : ∀ i j t, (M i j).coeff t ∈ Rsub := fun i j t => hB_R _ (hM_B i j t)
  have hLperf : ∀ α β t, ∃ k : ℕ, ((L α β).coeff t) ^ (p ^ k) ∈
      Subring.closure ((SL : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t}) := by
    intro α β t
    let R0 : Subring C :=
      Subring.closure ((SL : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t})
    obtain ⟨Rcl, hR0R, hrootcl, hmemcl⟩ :=
      exists_rootClosureSubring (K := C) (p := p) R0
    have hSR : ∀ x ∈ SL, x ∈ Rcl := fun x hx =>
      hR0R (Subring.subset_closure (Or.inl hx))
    have hMR : ∀ i j t', (M i j).coeff t' ∈ Rcl := fun i j t' =>
      hR0R (Subring.subset_closure (Or.inr ⟨i, j, t', rfl⟩))
    have hXR : (L α β).coeff t ∈ Rcl :=
      hctrlL Rcl hrootcl hSR (t + 1) (fun i j t' _ => hMR i j t') α β t (Nat.lt_succ_self t)
    simpa [R0] using (hmemcl _).mp hXR
  have hRperf : ∀ α β t, ∃ k : ℕ, ((R α β).coeff t) ^ (p ^ k) ∈
      Subring.closure ((SR : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t}) := by
    intro α β t
    let R0 : Subring C :=
      Subring.closure ((SR : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t})
    obtain ⟨Rcl, hR0R, hrootcl, hmemcl⟩ :=
      exists_rootClosureSubring (K := C) (p := p) R0
    have hSR : ∀ x ∈ SR, x ∈ Rcl := fun x hx =>
      hR0R (Subring.subset_closure (Or.inl hx))
    have hMR : ∀ i j t', (M i j).coeff t' ∈ Rcl := fun i j t' =>
      hR0R (Subring.subset_closure (Or.inr ⟨i, j, t', rfl⟩))
    have hXR : (R α β).coeff t ∈ Rcl :=
      hctrlR Rcl hrootcl hSR (t + 1) (fun i j t' _ => hMR i j t') α β t (Nat.lt_succ_self t)
    simpa [R0] using (hmemcl _).mp hXR
  have hclL_B : ∀ x ∈ Subring.closure ((SL : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t}),
      x ∈ Balg := by
    intro x hx
    have hle : Subring.closure ((SL : Set C) ∪
        {y : C | ∃ i j t, y = (M i j).coeff t}) ≤ Balg.toSubring := by
      rw [Subring.closure_le]
      rintro y (hy | ⟨i, j, t, rfl⟩)
      · exact hSL_B y hy
      · exact hM_B i j t
    exact hle hx
  have hclR_B : ∀ x ∈ Subring.closure ((SR : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t}),
      x ∈ Balg := by
    intro x hx
    have hle : Subring.closure ((SR : Set C) ∪
        {y : C | ∃ i j t, y = (M i j).coeff t}) ≤ Balg.toSubring := by
      rw [Subring.closure_le]
      rintro y (hy | ⟨i, j, t, rfl⟩)
      · exact hSR_B y hy
      · exact hM_B i j t
    exact hle hx
  have hL_R : ∀ α β t, (L α β).coeff t ∈ Rsub := by
    intro α β t
    obtain ⟨k, hk⟩ := hLperf α β t
    exact hRroot_iter k _ (hB_R _ (hclL_B _ hk))
  have hR_R : ∀ α β t, (R α β).coeff t ∈ Rsub := by
    intro α β t
    obtain ⟨k, hk⟩ := hRperf α β t
    exact hRroot_iter k _ (hB_R _ (hclR_B _ hk))
  have hφ_zero : φ 0 = 0 := by
    have h : φ ((0 : Rsub) : C) = ψ' (0 : Rsub) := hφ 0
    rw [map_zero] at h
    simpa using h
  have hφ_add : ∀ {x y : C}, x ∈ Rsub → y ∈ Rsub → φ (x + y) = φ x + φ y := by
    intro x y hx hy
    have e : (⟨x + y, Rsub.add_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
    rw [hφ ⟨x + y, Rsub.add_mem hx hy⟩, e, map_add, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
  have hφ_mul : ∀ {x y : C}, x ∈ Rsub → y ∈ Rsub → φ (x * y) = φ x * φ y := by
    intro x y hx hy
    have e : (⟨x * y, Rsub.mul_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
    rw [hφ ⟨x * y, Rsub.mul_mem hx hy⟩, e, map_mul, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
  have hφ_pow : ∀ {x : C} (hx : x ∈ Rsub) (n : ℕ), φ (x ^ n) = φ x ^ n := by
    intro x hx n
    have e : (⟨x ^ n, Rsub.pow_mem hx n⟩ : Rsub) = ⟨x, hx⟩ ^ n := Subtype.ext rfl
    rw [hφ ⟨x ^ n, Rsub.pow_mem hx n⟩, e, map_pow, ← hφ ⟨x, hx⟩]
  have hφ_sum : ∀ {α : Type} (G : Finset α) (g : α → C), (∀ a ∈ G, g a ∈ Rsub) →
      φ (∑ a ∈ G, g a) = ∑ a ∈ G, φ (g a) := by
    intro α G g hg
    induction G using Finset.induction_on with
    | empty => simp [hφ_zero]
    | insert a s ha ih =>
      have hsum : (∑ b ∈ s, g b) ∈ Rsub :=
        Subring.sum_mem Rsub fun b hb => hg b (Finset.mem_insert_of_mem hb)
      rw [Finset.sum_insert ha, hφ_add (hg a (Finset.mem_insert_self a s)) hsum,
        Finset.sum_insert ha, ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]

  have hψ'_B : ∀ (x : C) (hxB : x ∈ Balg),
      ψ' ⟨x, hB_R x hxB⟩ = ψB ⟨x, hxB⟩ := by
    intro x hxB
    have h := hRagree (⟨x, hxB⟩ : Bsub)
    have e : (Subring.inclusion hBR ⟨x, hxB⟩ : Rsub) = ⟨x, hB_R x hxB⟩ := Subtype.ext rfl
    rw [e] at h
    exact h
  have hψ'_alg_L : ∀ x : Rsub, IsAlgebraic (RatFunc E.Fql) (ψ' x) := by
    intro x
    obtain ⟨k, hk⟩ := (hRmem x).mp x.2
    have hpow : (ψ' x) ^ (p ^ k) = ψB ⟨x ^ (p ^ k), hk⟩ := by
      rw [← map_pow ψ' x (p ^ k)]
      have hEq : (⟨x, x.2⟩ : Rsub) ^ (p ^ k) =
          Subring.inclusion hBR ⟨x ^ (p ^ k), hk⟩ := by
        apply Subtype.ext
        rfl
      rw [hEq, hRagree]
      rfl
    have hAlgPow : IsAlgebraic (RatFunc E.Fql) ((ψ' x) ^ (p ^ k)) := by
      rw [hpow]
      exact hψB_alg ⟨x ^ (p ^ k), hk⟩
    exact IsAlgebraic.of_pow (pow_pos (Fact.out : p.Prime).pos k) hAlgPow
  have halg_R : ∀ x : Rsub, IsAlgebraic (RatFunc Fq) (ψ' x) := fun x =>
    IsAlgebraic.restrictScalars (RatFunc Fq) (hψ'_alg_L x)
  have hV_R : ∀ x ∈ V, x ∈ Rsub := fun x hx => hB_R _ (hV_B x hx)
  have hkR_Fq : ∀ c : RatFunc Fq, ∃ h : algebraMap (RatFunc Fq) C c ∈ Rsub,
      ψ' ⟨algebraMap (RatFunc Fq) C c, h⟩ = algebraMap (RatFunc Fq) C c := by
    intro c
    let y : RatFunc E.Fql := algebraMap (RatFunc Fq) (RatFunc E.Fql) c
    have hEq : algebraMap (RatFunc Fq) C c = algebraMap (RatFunc E.Fql) C y :=
      IsScalarTower.algebraMap_apply (RatFunc Fq) (RatFunc E.Fql) C c
    have hBmem : algebraMap (RatFunc E.Fql) C y ∈ Balg := Balg.algebraMap_mem y
    have hmem : algebraMap (RatFunc Fq) C c ∈ Rsub := by
      rw [hEq]; exact hB_R _ hBmem
    refine ⟨hmem, ?_⟩
    have h1 : (⟨algebraMap (RatFunc Fq) C c, hmem⟩ : Rsub) =
        Subring.inclusion hBR ⟨algebraMap (RatFunc E.Fql) C y, hBmem⟩ := by
      apply Subtype.ext
      exact hEq
    rw [h1, hRagree, hEq]
    have hBeq : (⟨algebraMap (RatFunc E.Fql) C y, hBmem⟩ : Balg) =
        algebraMap (RatFunc E.Fql) Balg y := by
      apply Subtype.ext
      simp [Subalgebra.algebraMap_apply]
    rw [hBeq]
    exact ψB.commutes y
  have hkBlock_R : ∀ x, x ∈ kBlock (Fq := Fq) C (B.rank i) → x ∈ Rsub := by
    intro x hx
    obtain ⟨y, hy⟩ := E.kBlock_subset_range x hx
    have hmemB : algebraMap (RatFunc E.Fql) C y ∈ Balg := Balg.algebraMap_mem y
    rw [← hy]
    exact hB_R _ hmemB
  have hkBlock_fix : ∀ x (hx : x ∈ kBlock (Fq := Fq) C (B.rank i)),
      ψ' ⟨x, hkBlock_R x hx⟩ = x := by
    intro x hx
    obtain ⟨y, hy⟩ := E.kBlock_subset_range x hx
    have hmemB : algebraMap (RatFunc E.Fql) C y ∈ Balg := Balg.algebraMap_mem y
    have h1 : (⟨x, hkBlock_R x hx⟩ : Rsub) =
        Subring.inclusion hBR ⟨algebraMap (RatFunc E.Fql) C y, hmemB⟩ := by
      apply Subtype.ext
      exact hy.symm
    rw [h1, hRagree]
    have hBeq : (⟨algebraMap (RatFunc E.Fql) C y, hmemB⟩ : Balg) =
        algebraMap (RatFunc E.Fql) Balg y := by
      apply Subtype.ext
      simp [Subalgebra.algebraMap_apply]
    rw [hBeq]
    show ψB (algebraMap (RatFunc E.Fql) Balg y) = x
    rw [ψB.commutes, hy]
  have hφ_Rat : ∀ c : RatFunc Fq,
      φ (algebraMap (RatFunc Fq) C c) = algebraMap (RatFunc Fq) C c := by
    intro c
    obtain ⟨h, hψ⟩ := hkR_Fq c
    rw [hφ_mem _ h, hψ]
  have hφ_k : ∀ x (hx : x ∈ kBlock (Fq := Fq) C (B.rank i)), φ x = x := by
    intro x hx
    rw [hφ_mem x (hkBlock_R x hx), hkBlock_fix x hx]

  have hψB_algFq : ∀ x : Balg, IsAlgebraic (RatFunc Fq) (ψB x) := fun x =>
    IsAlgebraic.restrictScalars (RatFunc Fq) (hψB_alg x)
  have halg_φ_B : ∀ (x : C) (hx : x ∈ Balg), IsAlgebraic (RatFunc Fq) (φ x) := by
    intro x hx
    rw [hφ_mem x (hB_R x hx), hψ'_B x hx]
    exact hψB_algFq ⟨x, hx⟩
  have hFvalR : ∀ row col t (h : (blockOp (Fq := Fq) B C p row col).coeff t ∈ Rsub),
      ψ' ⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩ =
        (blockOp (Fq := Fq) B C p row col).coeff t := by
    intro row col t h
    by_cases hcol : col = B.inputEquiv
        (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ : Blocks.InputIdx B)
    · have hcoeff : (blockOp (Fq := Fq) B C p row col).coeff t =
          algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) := by
        rw [blockOp_apply]
        simp only [hcol, if_true, expRankOp_coeff]
      have hkE := hkR_Fq (expRankCoeff (Fq := Fq)
        (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t))
      have e : (⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩ : Rsub) =
          ⟨algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)),
            hkE.choose⟩ := Subtype.ext hcoeff
      calc ψ' ⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩
          = ψ' ⟨algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
              (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)),
              hkE.choose⟩ := congrArg ψ' e
        _ = algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq)
              (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) :=
              hkE.choose_spec
        _ = (blockOp (Fq := Fq) B C p row col).coeff t := hcoeff.symm
    · have hzero : (blockOp (Fq := Fq) B C p row col).coeff t = 0 := by
        rw [blockOp_apply]; simp only [hcol, if_false, SkewSeries.coeff_zero]
      have e : (⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩ : Rsub) = 0 :=
        Subtype.ext hzero
      calc ψ' ⟨(blockOp (Fq := Fq) B C p row col).coeff t, h⟩
          = ψ' (0 : Rsub) := congrArg ψ' e
        _ = 0 := map_zero ψ'
        _ = (blockOp (Fq := Fq) B C p row col).coeff t := hzero.symm
  have hφF : ∀ row col t,
      φ ((blockOp (Fq := Fq) B C p row col).coeff t) =
        (blockOp (Fq := Fq) B C p row col).coeff t := by
    intro row col t
    rw [hφ_mem _ (hF_R row col t), hFvalR row col t (hF_R row col t)]
  have hMint : ∃ cM NM : ℕ, ∀ N ≥ NM, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t (h : (M i j).coeff t ∈ Rsub), t + cM < f * N →
        IntegralAway π (ψ' ⟨(M i j).coeff t, h⟩) := by
    classical
    have hP_ev : ∀ idx : (Fin s × Fin B.totalInputs) × Fin DP, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((P idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_φ_B _ (hP_B idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NP hNP using hP_ev
    have hQ_ev : ∀ idx : (Fin s × Fin B.totalOutputs) × Fin DQ, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_φ_B _ (hQ_B idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NQ hNQ using hQ_ev
    let NPmax := (Finset.univ : Finset ((Fin s × Fin B.totalInputs) × Fin DP)).sup NP
    let NQmax := (Finset.univ : Finset ((Fin s × Fin B.totalOutputs) × Fin DQ)).sup NQ
    refine ⟨1, max NPmax NQmax, ?_⟩
    intro N hN π hm hi hdeg i j t h ht
    have hN_P : NPmax ≤ N := le_trans (le_max_left _ _) hN
    have hN_Q : NQmax ≤ N := le_trans (le_max_right _ _) hN
    obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
    have hPint : IntegralAway π (φ ((P i j).coeff t)) := by
      by_cases htP : t < DP
      · have hle : NP ((i, j), (⟨t, htP⟩ : Fin DP)) ≤ π.natDegree := by
          rw [hdeg]
          exact le_trans (Finset.le_sup (f := NP)
            (Finset.mem_univ ((i, j), (⟨t, htP⟩ : Fin DP)))) hN_P
        exact hNP ((i, j), (⟨t, htP⟩ : Fin DP)) π hi hle
      · have hz : (P i j).coeff t = 0 := hPzero i j t (le_of_not_gt htP)
        rw [hz, hφ_zero]
        exact integralAway_zero hi
    have hQint : ∀ (i : Fin s) (ν : Fin B.totalOutputs) (a : ℕ), a ≤ t →
        IntegralAway π (φ ((Q i ν).coeff a)) := by
      intro i ν a ha
      by_cases haQ : a < DQ
      · have hle : NQ ((i, ν), (⟨a, haQ⟩ : Fin DQ)) ≤ π.natDegree := by
          rw [hdeg]
          exact le_trans (Finset.le_sup (f := NQ)
            (Finset.mem_univ ((i, ν), (⟨a, haQ⟩ : Fin DQ)))) hN_Q
        exact hNQ ((i, ν), (⟨a, haQ⟩ : Fin DQ)) π hi hle
      · have hz : (Q i ν).coeff a = 0 := hQzero i ν a (le_of_not_gt haQ)
        rw [hz, hφ_zero]
        exact integralAway_zero hi
    have hFint : ∀ (ν : Fin B.totalOutputs) (j' : Fin B.totalInputs) (a : ℕ), a < f * N →
        IntegralAway π (φ ((blockOp (Fq := Fq) B C p ν j').coeff a)) := by
      intro ν j' a ha
      rw [hφF ν j' a]
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hpowlt : p ^ a < Fintype.card Fq ^ N := by
        have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, ← pow_mul]
        rw [hqN]
        exact Nat.pow_lt_pow_right hp1 ha
      have hcoeff := blockOpTrunc_coeff_of_lt (Fq := Fq) B C p N ν j' a hpowlt
      rw [← hcoeff]
      exact integralAway_coeff_blockOpTrunc (Fq := Fq) B C p f N hf hm hi hdeg ν j' a ha
    have hMformula : (M i j).coeff t =
        (P i j).coeff t + ∑ ν : Fin B.totalOutputs,
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
            (Q i ν).coeff x.1 *
              ((blockOp (Fq := Fq) B C p) ν j).coeff x.2 ^ (p ^ x.1) := by
      have h1 : (M i j).coeff t =
          (P i j).coeff t + ((Q * blockOp (Fq := Fq) B C p) i j).coeff t := rfl
      rw [h1]
      congr 1
      have hsum : ((Q * blockOp (Fq := Fq) B C p) i j).coeff t =
          ∑ ν : Fin B.totalOutputs,
            (Q i ν * (blockOp (Fq := Fq) B C p) ν j).coeff t := by
        rw [Matrix.mul_apply]
        let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
        exact map_sum cH (fun ν => Q i ν * (blockOp (Fq := Fq) B C p) ν j) Finset.univ
      rw [hsum]
      refine Finset.sum_congr rfl fun ν _ => SkewSeries.coeff_mul _ _ _
    rw [show ψ' ⟨(M i j).coeff t, h⟩ = φ ((M i j).coeff t) from (hφ_mem _ h).symm]
    rw [hMformula]
    have htermR : ∀ (ν : Fin B.totalOutputs) (x : ℕ × ℕ),
        (Q i ν).coeff x.1 * ((blockOp (Fq := Fq) B C p) ν j).coeff x.2 ^ (p ^ x.1) ∈ Rsub :=
      fun ν x => Rsub.mul_mem (hQ_R i ν x.1) (Rsub.pow_mem (hF_R ν j x.2) _)
    have hinnerR : ∀ ν : Fin B.totalOutputs,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * ((blockOp (Fq := Fq) B C p) ν j).coeff x.2 ^
            (p ^ x.1)) ∈ Rsub :=
      fun ν => Subring.sum_mem Rsub fun x _ => htermR ν x
    have hsumR : (∑ ν : Fin B.totalOutputs, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * ((blockOp (Fq := Fq) B C p) ν j).coeff x.2 ^
          (p ^ x.1)) ∈ Rsub :=
      Subring.sum_mem Rsub fun ν _ => hinnerR ν
    rw [hφ_add (hP_R i j t) hsumR]
    rw [hφ_sum (α := Fin B.totalOutputs) Finset.univ
      (fun ν : Fin B.totalOutputs => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * ((blockOp (Fq := Fq) B C p) ν j).coeff x.2 ^
          (p ^ x.1)) (fun ν _ => hinnerR ν)]
    refine (hI _).mp (I.add_mem ((hI _).mpr hPint) ?_)
    refine Subring.sum_mem I fun ν _ => ?_
    rw [hφ_sum (α := ℕ × ℕ) (Finset.HasAntidiagonal.antidiagonal t)
      (fun x => (Q i ν).coeff x.1 *
        ((blockOp (Fq := Fq) B C p) ν j).coeff x.2 ^ (p ^ x.1))
      (fun x _ => htermR ν x)]
    refine Subring.sum_mem I fun x hx => ?_
    have hxy : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hφ_mul (hQ_R i ν x.1) (Rsub.pow_mem (hF_R ν j x.2) _),
      hφ_pow (hF_R ν j x.2) _]
    refine I.mul_mem ((hI _).mpr (hQint i ν x.1 (by omega))) ?_
    exact I.pow_mem ((hI _).mpr (hFint ν j x.2 (by omega))) _

  have image_trunc : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin m) (SkewSeries C p))
      (SX : Finset C) (cX : ℕ),
      (∀ x ∈ SX, x ∈ Balg) →
      (∀ R0 : Subring C, (∀ x : C, x ^ p ∈ R0 → x ∈ R0) → (∀ x ∈ SX, x ∈ R0) →
        ∀ t : ℕ, (∀ i j t', t' < t + cX → (M i j).coeff t' ∈ R0) →
          ∀ α β t', t' < t → (X α β).coeff t' ∈ R0) →
      (∀ α β t, ∃ k : ℕ, ((X α β).coeff t) ^ (p ^ k) ∈
        Subring.closure ((SX : Set C) ∪ {y : C | ∃ i j t, y = (M i j).coeff t})) →
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix (p := p) φ X) := by
    intro m X SX cX hSX_B hctrl hperf
    obtain ⟨cM, NM, hMint'⟩ := hMint
    have hSX_alg : ∀ y : {x : C // x ∈ SX}, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (ψ' ⟨y.1, hB_R y.1 (hSX_B y.1 y.2)⟩) := by
      intro y
      refine eventually_integralAway (Fq := Fq) _ ?_
      rw [hψ'_B y.1 (hSX_B y.1 y.2)]
      exact hψB_algFq ⟨y.1, hSX_B y.1 y.2⟩
    choose NS hNS using hSX_alg
    have hcl_B : ∀ x ∈ Subring.closure ((SX : Set C) ∪
        {y : C | ∃ i j t, y = (M i j).coeff t}), x ∈ Balg := by
      intro x hx
      have hle : Subring.closure ((SX : Set C) ∪
          {y : C | ∃ i j t, y = (M i j).coeff t}) ≤ Balg.toSubring := by
        rw [Subring.closure_le]
        rintro y (hy | ⟨i, j, t, rfl⟩)
        · exact hSX_B y hy
        · exact hM_B i j t
      exact hle hx
    have hX_R : ∀ α β t, (X α β).coeff t ∈ Rsub := by
      intro α β t
      obtain ⟨k, hk⟩ := hperf α β t
      exact hRroot_iter k _ (hB_R _ (hcl_B _ hk))
    refine ⟨cX + cM + 1, max NM (SX.attach.sup NS), ?_⟩
    intro N hN π hm hi hdeg α β t ht
    have hN_M : NM ≤ N := le_trans (le_max_left _ _) hN
    have hN_S : ∀ y : {x : C // x ∈ SX}, NS y ≤ N := fun y =>
      le_trans (Finset.le_sup (f := NS) (Finset.mem_attach SX y))
        (le_trans (le_max_right _ _) hN)
    obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
    let T : Subring C :=
      { carrier := {x : C | ∃ hx : x ∈ Rsub, ψ' ⟨x, hx⟩ ∈ I}
        one_mem' := by
          refine ⟨Rsub.one_mem, ?_⟩
          have e : (⟨1, Rsub.one_mem⟩ : Rsub) = 1 := Subtype.ext rfl
          rw [e, map_one]; exact I.one_mem
        zero_mem' := by
          refine ⟨Rsub.zero_mem, ?_⟩
          have e : (⟨0, Rsub.zero_mem⟩ : Rsub) = 0 := Subtype.ext rfl
          rw [e, map_zero]; exact I.zero_mem
        mul_mem' := by
          rintro x y ⟨hx, hxI⟩ ⟨hy, hyI⟩
          refine ⟨Rsub.mul_mem hx hy, ?_⟩
          have e : (⟨x * y, Rsub.mul_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
          rw [e, map_mul]; exact I.mul_mem hxI hyI
        add_mem' := by
          rintro x y ⟨hx, hxI⟩ ⟨hy, hyI⟩
          refine ⟨Rsub.add_mem hx hy, ?_⟩
          have e : (⟨x + y, Rsub.add_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
          rw [e, map_add]; exact I.add_mem hxI hyI
        neg_mem' := by
          rintro x ⟨hx, hxI⟩
          refine ⟨Rsub.neg_mem hx, ?_⟩
          have e : (⟨-x, Rsub.neg_mem hx⟩ : Rsub) = -⟨x, hx⟩ := Subtype.ext rfl
          rw [e, map_neg]; exact I.neg_mem hxI }
    have hTroot : ∀ x : C, x ^ p ∈ T → x ∈ T := by
      rintro x ⟨hxpR, hxpI⟩
      have hxR : x ∈ Rsub := hRroot x hxpR
      refine ⟨hxR, (hI _).mpr ?_⟩
      have h1 : IntegralAway π (ψ' ⟨x ^ p, hxpR⟩) := (hI _).mp hxpI
      have e : (⟨x ^ p, hxpR⟩ : Rsub) = (⟨x, hxR⟩ : Rsub) ^ p := Subtype.ext rfl
      rw [e, map_pow] at h1
      exact IntegralAway.of_pow (Fq := Fq) (π := π) h1
    have hST : ∀ y ∈ SX, y ∈ T := by
      intro y hy
      refine ⟨hB_R y (hSX_B y hy), (hI _).mpr ?_⟩
      exact hNS ⟨y, hy⟩ π hi (by rw [hdeg]; exact hN_S ⟨y, hy⟩)
    have hMT : ∀ i j t' (ht' : t' + cM < f * N), (M i j).coeff t' ∈ T := by
      intro i j t' ht'
      refine ⟨hM_R i j t', (hI _).mpr ?_⟩
      exact hMint' N hN_M π hm hi hdeg i j t' (hM_R i j t') ht'
    have hXT : (X α β).coeff t ∈ T := by
      refine hctrl T hTroot hST (t + 1) (fun i j t' ht' => ?_) α β t (Nat.lt_succ_self t)
      exact hMT i j t' (by omega)
    obtain ⟨hxR, hxI⟩ := hXT
    have hint : IntegralAway π (ψ' ⟨(X α β).coeff t, hxR⟩) := (hI _).mp hxI
    change IntegralAway π (φ ((X α β).coeff t))
    rw [hφ_mem _ (hX_R α β t)]
    have e1 : ψ' ⟨(X α β).coeff t, hxR⟩ = ψ' ⟨(X α β).coeff t, hX_R α β t⟩ :=
      congrArg ψ' (Subtype.ext rfl)
    rw [e1] at hint
    exact hint
  have hTruncL : TruncIntegral (Fq := Fq) f (mapSeriesMatrix (p := p) φ L) :=
    image_trunc L SL cL hSL_B hctrlL hLperf
  have hTruncR : TruncIntegral (Fq := Fq) f (mapSeriesMatrix (p := p) φ R) :=
    image_trunc R SR cR hSR_B hctrlR hRperf
  let mp := fun {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries C p)) =>
    mapSeriesMatrix (p := p) φ X
  have hmp_add : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) (SkewSeries C p)),
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
      mp (X + Y) = mp X + mp Y := by
    intro a b X Y hX hY
    apply Matrix.ext
    intro i j
    apply SkewSeries.coeff_injective
    funext t
    change φ (((X + Y) i j).coeff t) = φ ((X i j).coeff t) + φ ((Y i j).coeff t)
    have h : ((X + Y) i j).coeff t = (X i j).coeff t + (Y i j).coeff t := rfl
    rw [h]
    exact hφ_add (hX i j t) (hY i j t)
  have hmp_mul : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries C p))
      (Y : Matrix (Fin b) (Fin c) (SkewSeries C p)),
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
      mp (X * Y) = mp X * mp Y := by
    intro a b c X Y hX hY
    exact map_mul_of_subring Rsub ψ' φ hφ X Y hX hY
  have hmp0 : ∀ {a b : ℕ},
      mp (0 : Matrix (Fin a) (Fin b) (SkewSeries C p)) = 0 := by
    intro a b
    apply Matrix.ext
    intro i j
    apply SkewSeries.coeff_injective
    funext t
    change φ (((0 : Matrix (Fin a) (Fin b) (SkewSeries C p)) i j).coeff t) = 0
    simp only [Matrix.zero_apply, SkewSeries.coeff_zero]
    exact hφ_zero
  have hmpF : mp (blockOp (Fq := Fq) B C p) = blockOp (Fq := Fq) B C p := by
    apply Matrix.ext
    intro row col
    apply SkewSeries.coeff_injective
    funext t
    change φ ((blockOp (Fq := Fq) B C p row col).coeff t) =
      (blockOp (Fq := Fq) B C p row col).coeff t
    exact hφF row col t
  have hQF_R : ∀ i j t, ((Q * blockOp (Fq := Fq) B C p) i j).coeff t ∈ Rsub := by
    intro i j t
    have hsum : ((Q * blockOp (Fq := Fq) B C p) i j).coeff t =
        ∑ ν : Fin B.totalOutputs,
          (Q i ν * (blockOp (Fq := Fq) B C p) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (blockOp (Fq := Fq) B C p) ν j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem Rsub fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem Rsub fun x _ => ?_
    exact Rsub.mul_mem (hQ_R i ν x.1) (Rsub.pow_mem (hF_R ν j x.2) _)
  have hmpM : mp M = mp P + mp Q * blockOp (Fq := Fq) B C p := by
    have hM_eq : M = P + Q * blockOp (Fq := Fq) B C p := rfl
    rw [hM_eq]
    rw [hmp_add P (Q * blockOp (Fq := Fq) B C p) hP_R hQF_R]
    rw [hmp_mul Q (blockOp (Fq := Fq) B C p) hQ_R hF_R]
    rw [hmpF]
  have hkerL : mp L * (mp P + mp Q * blockOp (Fq := Fq) B C p) = 0 := by
    rw [← hmpM, ← hmp_mul L M hL_R hM_R, hL]
    exact hmp0
  have hkerR : (mp P + mp Q * blockOp (Fq := Fq) B C p) * mp R = 0 := by
    rw [← hmpM, ← hmp_mul M R hM_R hR_R, hR]
    exact hmp0
  have hmpP_poly : ∀ i j, (mp P i j).IsPoly := by
    intro i j
    refine ⟨DP, fun t ht => ?_⟩
    change φ ((P i j).coeff t) = 0
    rw [hPzero i j t ht, hφ_zero]
  have hmpQ_poly : ∀ i j, (mp Q i j).IsPoly := by
    intro i j
    refine ⟨DQ, fun t ht => ?_⟩
    change φ ((Q i j).coeff t) = 0
    rw [hQzero i j t ht, hφ_zero]
  have hmpP_alg : ∀ i j t, IsAlgebraic (RatFunc Fq) ((mp P i j).coeff t) := by
    intro i j t
    change IsAlgebraic (RatFunc Fq) (φ ((P i j).coeff t))
    exact halg_φ_B _ (hP_B i j t)
  have hmpQ_alg : ∀ i j t, IsAlgebraic (RatFunc Fq) ((mp Q i j).coeff t) := by
    intro i j t
    change IsAlgebraic (RatFunc Fq) (φ ((Q i j).coeff t))
    exact halg_φ_B _ (hQ_B i j t)

  have hkR_rat : ∀ c : RatFunc E.Fql, ∃ h : algebraMap (RatFunc E.Fql) C c ∈ Rsub,
      ψ' ⟨algebraMap (RatFunc E.Fql) C c, h⟩ = algebraMap (RatFunc E.Fql) C c := by
    intro c
    have hBmem : algebraMap (RatFunc E.Fql) C c ∈ Balg := Balg.algebraMap_mem c
    have hmem : algebraMap (RatFunc E.Fql) C c ∈ Rsub := hB_R _ hBmem
    refine ⟨hmem, ?_⟩
    have h1 : (⟨algebraMap (RatFunc E.Fql) C c, hmem⟩ : Rsub) =
        Subring.inclusion hBR (⟨algebraMap (RatFunc E.Fql) C c, hBmem⟩ : Bsub) := by
      apply Subtype.ext; rfl
    rw [h1, hRagree]
    have hBeq : (⟨algebraMap (RatFunc E.Fql) C c, hBmem⟩ : Balg) =
        algebraMap (RatFunc E.Fql) Balg c := by
      apply Subtype.ext
      simp [Subalgebra.algebraMap_apply]
    rw [hBeq]
    exact ψB.commutes c
  let ψV : V →ₗ[RatFunc E.Fql] C :=
    { toFun := fun x => ψ' ⟨(x : C), hV_R x.1 x.2⟩
      map_add' := by
        intro x y
        have hxy : (⟨((x + y : V) : C), hV_R _ (x + y).2⟩ : Rsub) =
            ⟨(x : C), hV_R _ x.2⟩ + ⟨(y : C), hV_R _ y.2⟩ := Subtype.ext rfl
        rw [hxy, map_add]
      map_smul' := by
        intro c x
        change ψ' ⟨((c • x : V) : C), hV_R _ (c • x).2⟩ =
          c • ψ' ⟨(x : C), hV_R _ x.2⟩
        rw [show c • ψ' ⟨(x : C), hV_R _ x.2⟩ =
            algebraMap (RatFunc E.Fql) C c * ψ' ⟨(x : C), hV_R _ x.2⟩ from
          Algebra.smul_def c _]
        have hsm : (⟨((c • x : V) : C), hV_R _ (c • x).2⟩ : Rsub) =
            ⟨algebraMap (RatFunc E.Fql) C c, (hkR_rat c).choose⟩ *
              ⟨(x : C), hV_R _ x.2⟩ := by
          apply Subtype.ext
          show ((c • x : V) : C) =
            algebraMap (RatFunc E.Fql) C c * (x : C)
          rw [Submodule.coe_smul, Algebra.smul_def]
        rw [hsm, map_mul, (hkR_rat c).choose_spec] }
  have hψV_inj : Function.Injective ψV := by
    intro x y hxy
    have hz : ψV (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz0 : x - y = 0 := by
      have hsum := bb.sum_repr (x - y)
      have hzero : (∑ t : Fin rr, (bb.repr (x - y) t) •
          ψ' ⟨wK t, hV_R _ (bb t).2⟩) = 0 := by
        calc ∑ t : Fin rr, (bb.repr (x - y) t) • ψ' ⟨wK t, hV_R _ (bb t).2⟩
            = ψV (∑ t : Fin rr, (bb.repr (x - y) t) • bb t) := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [map_smul]
                rfl
          _ = ψV (x - y) := by rw [hsum]
          _ = 0 := hz
      have hψ'_w_li : LinearIndependent (RatFunc E.Fql)
          (fun t : Fin rr => ψ' ⟨wK t, hV_R _ (bb t).2⟩) := by
        have hfun : (fun t : Fin rr => ψ' ⟨wK t, hV_R _ (bb t).2⟩) =
            (fun t : Fin rr => ψB (wB t)) := by
          funext t
          have e : (⟨wK t, hV_R _ (bb t).2⟩ : Rsub) =
              ⟨wK t, hB_R _ (hwK_B t)⟩ := Subtype.ext rfl
          rw [e, hψ'_B (wK t) (hwK_B t)]
        rw [hfun]
        have efun : (fun t : Fin rr => ψB (wB t)) = (⇑ψB ∘ wB) := rfl
        rw [efun]
        exact hψB_li
      have hc := (Fintype.linearIndependent_iff.mp hψ'_w_li)
        (fun t => bb.repr (x - y) t) hzero
      have hsum0 : (∑ t : Fin rr, (bb.repr (x - y)) t • bb t) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hc t, zero_smul]
      exact hsum.symm.trans hsum0
    exact sub_eq_zero.mp hz0

  let VA : Submodule k C := Submodule.span k (Set.range aν)
  let VB : Submodule k C := Submodule.span k (Set.range bν)
  have ha_memV : ∀ ν : Fin (B.width i), aν ν ∈ V := by
    intro ν
    apply Submodule.subset_span
    change aν ν ∈ (Wfin : Set C)
    exact Finset.mem_coe.mpr (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)))
  have hb_memV : ∀ ν : Fin (B.width i), bν ν ∈ V := by
    intro ν
    apply Submodule.subset_span
    change bν ν ∈ (Wfin : Set C)
    exact Finset.mem_coe.mpr (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)))
  have hVA_le_V : ∀ x ∈ VA, x ∈ V := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    have hy : ∀ ν : Fin (B.width i), ∃ y : RatFunc E.Fql,
        algebraMap (RatFunc E.Fql) C y = (c ν : C) := fun ν =>
      E.kBlock_subset_range (c ν : C) (c ν).2
    choose y hy using hy
    rw [← hc]
    refine V.sum_mem fun ν _ => ?_
    have hscalar : (c ν) • aν ν = (y ν) • aν ν := by
      rw [Algebra.smul_def, Algebra.smul_def, hy ν]
      rfl
    rw [hscalar]
    exact V.smul_mem _ (ha_memV ν)
  have hVB_le_V : ∀ x ∈ VB, x ∈ V := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    have hy : ∀ ν : Fin (B.width i), ∃ y : RatFunc E.Fql,
        algebraMap (RatFunc E.Fql) C y = (c ν : C) := fun ν =>
      E.kBlock_subset_range (c ν : C) (c ν).2
    choose y hy using hy
    rw [← hc]
    refine V.sum_mem fun ν _ => ?_
    have hscalar : (c ν) • bν ν = (y ν) • bν ν := by
      rw [Algebra.smul_def, Algebra.smul_def, hy ν]
      rfl
    rw [hscalar]
    exact V.smul_mem _ (hb_memV ν)
  have hVA_R : ∀ x ∈ VA, x ∈ Rsub := fun x hx => hV_R x (hVA_le_V x hx)
  have hVB_R : ∀ x ∈ VB, x ∈ Rsub := fun x hx => hV_R x (hVB_le_V x hx)
  let φ₁ : VA →ₗ[k] C :=
    { toFun := fun x => φ (x : C)
      map_add' := by
        intro x y
        change φ ((x : C) + (y : C)) = φ (x : C) + φ (y : C)
        exact hφ_add (hVA_R _ x.2) (hVA_R _ y.2)
      map_smul' := by
        intro c x
        change φ ((c : C) * (x : C)) = c • φ (x : C)
        rw [hφ_mul (hkBlock_R _ c.2) (hVA_R _ x.2), hφ_k _ c.2]
        rfl }
  have hφ₁_inj : Function.Injective φ₁ := by
    intro x y hxy
    have hsub : φ₁ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz0 : x - y = 0 := by
      let z : C := ((x - y : VA) : C)
      have hzφ : φ z = 0 := by simpa [φ₁, z] using hsub
      have hzV : z ∈ V := hVA_le_V z (x - y).2
      have hψ0 : ψV ⟨z, hzV⟩ = 0 := by
        have h1 : ψV ⟨z, hzV⟩ = φ z := by
          change ψ' ⟨z, hV_R z hzV⟩ = φ z
          exact (hφ_mem z (hV_R z hzV)).symm
        rw [h1, hzφ]
      have h0 : (⟨z, hzV⟩ : V) = 0 :=
        hψV_inj (hψ0.trans (map_zero ψV).symm)
      exact Subtype.ext (by simpa [z] using congrArg Subtype.val h0)
    exact sub_eq_zero.mp hz0
  let φ₂ : VB →ₗ[k] C :=
    { toFun := fun x => φ (x : C)
      map_add' := by
        intro x y
        change φ ((x : C) + (y : C)) = φ (x : C) + φ (y : C)
        exact hφ_add (hVB_R _ x.2) (hVB_R _ y.2)
      map_smul' := by
        intro c x
        change φ ((c : C) * (x : C)) = c • φ (x : C)
        rw [hφ_mul (hkBlock_R _ c.2) (hVB_R _ x.2), hφ_k _ c.2]
        rfl }
  have hφ₂_inj : Function.Injective φ₂ := by
    intro x y hxy
    have hsub : φ₂ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz0 : x - y = 0 := by
      let z : C := ((x - y : VB) : C)
      have hzφ : φ z = 0 := by simpa [φ₂, z] using hsub
      have hzV : z ∈ V := hVB_le_V z (x - y).2
      have hψ0 : ψV ⟨z, hzV⟩ = 0 := by
        have h1 : ψV ⟨z, hzV⟩ = φ z := by
          change ψ' ⟨z, hV_R z hzV⟩ = φ z
          exact (hφ_mem z (hV_R z hzV)).symm
        rw [h1, hzφ]
      have h0 : (⟨z, hzV⟩ : V) = 0 :=
        hψV_inj (hψ0.trans (map_zero ψV).symm)
      exact Subtype.ext (by simpa [z] using congrArg Subtype.val h0)
    exact sub_eq_zero.mp hz0
  have hne_orig : (∑ ν : Fin (B.width i), aν ν ⊗ₜ[k] bν ν : C ⊗[k] C) ≠ 0 := by
    simpa [aν, bν, U, A] using hne
  have hne_img : (∑ ν : Fin (B.width i), φ₁ ⟨aν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[k]
      φ₂ ⟨bν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : C ⊗[k] C) ≠ 0 :=
    tensor_ne_zero_of_injective_subfield (k := k) (K := C) aν bν φ₁ φ₂ hφ₁_inj hφ₂_inj hne_orig

  have coeffMatrixMul_R : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries C p))
      (Y : Matrix (Fin b) (Fin c) (SkewSeries C p)),
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
      ∀ i j t, ((X * Y) i j).coeff t ∈ Rsub := by
    intro a b c X Y hX hY i j t
    have hsum : ((X * Y) i j).coeff t =
        ∑ k : Fin b, (X i k * Y k j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries C p →+ C := ⟨⟨fun u => u.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun k => X i k * Y k j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem Rsub fun k _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem Rsub fun x _ => ?_
    exact Rsub.mul_mem (hX i k x.1) (Rsub.pow_mem (hY k j x.2) _)
  have hA_R : ∀ i j t, (A i j).coeff t ∈ Rsub :=
    coeffMatrixMul_R L Q hL_R hQ_R
  have coeff_mul_R : ∀ (x y : SkewSeries C p) (t : ℕ),
      (∀ u, x.coeff u ∈ Rsub) → (∀ u, y.coeff u ∈ Rsub) →
      (x * y).coeff t ∈ Rsub := by
    intro x y t hx hy
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem Rsub fun u _ => ?_
    exact Rsub.mul_mem (hx u.1) (Rsub.pow_mem (hy u.2) _)
  have hVrank_R : ∀ (r j b t : ℕ),
      (VrankOp (Fq := Fq) C p r j b).coeff t ∈ Rsub := by
    intro r j b t
    classical
    by_cases h : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * b ≤ j
    · have hcoeff : (VrankOp (Fq := Fq) C p r j b).coeff t =
          algebraMap (RatFunc Fq) C (hasseDerivRat (Fq := Fq)
            (j - qRank (Fq := Fq) r ^ (Nat.find h) * b)
            (DrankRat (Fq := Fq) r (Nat.find h))⁻¹) := by
        simp [VrankOp, h]
      rw [hcoeff]
      exact (hkR_Fq _).choose
    · have hz : (VrankOp (Fq := Fq) C p r j b).coeff t = 0 := by
        simp [VrankOp, h]
      rw [hz]; exact Rsub.zero_mem
  have hVrank_fix : ∀ (r j b t : ℕ),
      φ ((VrankOp (Fq := Fq) C p r j b).coeff t) =
        (VrankOp (Fq := Fq) C p r j b).coeff t := by
    intro r j b t
    classical
    by_cases h : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a ∧
        qRank (Fq := Fq) r ^ a * b ≤ j
    · have hcoeff : (VrankOp (Fq := Fq) C p r j b).coeff t =
          algebraMap (RatFunc Fq) C (hasseDerivRat (Fq := Fq)
            (j - qRank (Fq := Fq) r ^ (Nat.find h) * b)
            (DrankRat (Fq := Fq) r (Nat.find h))⁻¹) := by
        simp [VrankOp, h]
      rw [hcoeff]
      exact hφ_Rat _
    · have hz : (VrankOp (Fq := Fq) C p r j b).coeff t = 0 := by
        simp [VrankOp, h]
      rw [hz, hφ_zero]
  have hφ_mul_coeff : ∀ (x y : SkewSeries C p) (t : ℕ),
      (∀ u, x.coeff u ∈ Rsub) → (∀ u, y.coeff u ∈ Rsub) →
      (∀ u, φ (y.coeff u) = y.coeff u) →
      φ ((x * y).coeff t) =
        ((⟨fun u => φ (x.coeff u)⟩ : SkewSeries C p) * y).coeff t := by
    intro x y t hx hy hyfix
    rw [SkewSeries.coeff_mul, SkewSeries.coeff_mul]
    rw [hφ_sum _ _ (fun u _ => Rsub.mul_mem (hx u.1) (Rsub.pow_mem (hy u.2) _))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hφ_mul (hx u.1) (Rsub.pow_mem (hy u.2) _), hφ_pow (hy u.2) _, hyfix u.2]
  let A' : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p) := mp A
  have hA'_eq : A' = mp L * mp Q := by
    dsimp only [A', A]
    exact hmp_mul L Q hL_R hQ_R
  have hblock_comm : ∀ (j : Fin (B.order i + 1)) (α : Fin s) (ν : Fin (B.width i)) (b t : ℕ),
      φ (((blockSlice B A i j α ν) * VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) b).coeff t) =
        (((blockSlice B A' i j α ν) * VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) b).coeff t) := by
    intro j α ν b t
    have hxR : ∀ u, (blockSlice B A i j α ν).coeff u ∈ Rsub := by
      intro u
      exact hA_R α (B.outputEquiv ⟨i, j, ν⟩) u
    have hslice : blockSlice B A' i j α ν =
        (⟨fun u => φ ((blockSlice B A i j α ν).coeff u)⟩ : SkewSeries C p) := by
      apply SkewSeries.coeff_injective
      funext u
      rfl
    rw [hslice]
    exact hφ_mul_coeff _ _ t hxR (hVrank_R _ _ _) (hVrank_fix _ _ _)
  have hUrank_comm : ∀ (b : ℕ) (α : Fin s) (ν : Fin (B.width i)) (t : ℕ),
      φ ((UrankTop (Fq := Fq) p B A i b α ν).coeff t) =
        (UrankTop (Fq := Fq) p B A' i b α ν).coeff t := by
    intro b α ν t
    let cH : SkewSeries C p →+ C := ⟨⟨fun u => u.coeff t, rfl⟩, fun x y => rfl⟩
    have hL : cH (UrankTop (Fq := Fq) p B A i b α ν) =
        ∑ j : Fin (B.order i + 1),
          (if b ≤ (j : ℕ) then
            ((blockSlice B A i j α ν) *
              VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) b).coeff t else 0) := by
      unfold UrankTop
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [cH]
    have hR : cH (UrankTop (Fq := Fq) p B A' i b α ν) =
        ∑ j : Fin (B.order i + 1),
          (if b ≤ (j : ℕ) then
            ((blockSlice B A' i j α ν) *
              VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) b).coeff t else 0) := by
      unfold UrankTop
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [cH]
    change φ (cH (UrankTop (Fq := Fq) p B A i b α ν)) = cH (UrankTop (Fq := Fq) p B A' i b α ν)
    rw [hL, hR]
    refine (hφ_sum _ _ ?_).trans ?_
    · intro j _
      split_ifs with hbj
      · exact coeff_mul_R _ _ t (fun u => hA_R α (B.outputEquiv ⟨i, j, ν⟩) u)
          (hVrank_R _ _ _)
      · exact Rsub.zero_mem
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hbj : b ≤ (j : ℕ)
      · simp only [hbj, if_true]
        exact hblock_comm j α ν b t
      · simp only [hbj, if_false, hφ_zero]

  have hφa : ∀ ν : Fin (B.width i),
      φ (aν ν) = (iterateFrobeniusEquiv C p i0).symm
        ((UrankTop (Fq := Fq) p B A' i (bmaxRank B A (B.rank i)) α ν).coeff i0) := by
    intro ν
    apply (iterateFrobeniusEquiv C p i0).injective
    rw [(iterateFrobeniusEquiv C p i0).apply_symm_apply _]
    have hpow_frob : (iterateFrobeniusEquiv C p i0) (φ (aν ν)) =
        (φ (aν ν)) ^ (p ^ i0) := by
      rw [iterateFrobeniusEquiv_def]
    rw [hpow_frob, ← hφ_pow (hB_R _ (haν_B ν)) (p ^ i0)]
    have ha_pow : (aν ν) ^ (p ^ i0) = (U α ν).coeff i0 := by
      have h := (iterateFrobeniusEquiv C p i0).apply_symm_apply ((U α ν).coeff i0)
      rw [iterateFrobeniusEquiv_def] at h
      exact h
    rw [ha_pow]
    exact hUrank_comm (bmaxRank B A (B.rank i)) α ν i0
  have hne_phi : (∑ ν : Fin (B.width i), φ (aν ν) ⊗ₜ[k] φ (bν ν) : C ⊗[k] C) ≠ 0 := by
    simpa [φ₁, φ₂] using hne_img
  have hne_U' : (∑ ν : Fin (B.width i),
      (iterateFrobeniusEquiv C p i0).symm
        ((UrankTop (Fq := Fq) p B A' i (bmaxRank B A (B.rank i)) α ν).coeff i0) ⊗ₜ[k]
      (mp R (B.inputEquiv ⟨i, ν⟩) β).coeff j0 : C ⊗[k] C) ≠ 0 := by
    simpa [hφa, mp, mapSeriesMatrix, bν] using hne_phi
  have hU'_ne : ∃ ν : Fin (B.width i),
      (UrankTop (Fq := Fq) p B A' i (bmaxRank B A (B.rank i)) α ν).coeff i0 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne_U'
    refine Finset.sum_eq_zero fun ν _ => ?_
    simp [h ν]
  have hslice_above_zero : ∀ (j : Fin (B.order i + 1)),
      blockLeading B A i < (j : ℕ) → ∀ α ν, blockSlice B A' i j α ν = 0 := by
    intro j hj α ν
    have hjle : (j : ℕ) ≤ B.order i := Nat.lt_succ_iff.mp j.isLt
    have hnot := blockLeading_max B A i hj hjle
    have hzA : blockSlice B A i j α ν = 0 := by
      by_contra hne
      exact hnot ⟨hjle, α, ν, by simpa [blockSlice] using hne⟩
    apply SkewSeries.coeff_injective
    funext tt
    change φ ((blockSlice B A i j α ν).coeff tt) = (0 : SkewSeries C p).coeff tt
    rw [hzA]
    simp [hφ_zero]
  have hbmax_eq : bmaxRank B A (B.rank i) = blockLeading B A i := hbmax
  have hslice_top : BlockSlice B A' i (blockLeading B A i) := by
    by_cases hb0 : blockLeading B A i = 0
    · obtain ⟨ν0, hν0⟩ := hU'_ne
      by_contra hno
      rw [hb0] at hno
      have hslice0 : blockSlice B A' i ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ α ν0 = 0 := by
        by_contra hne
        exact hno ⟨Nat.zero_le _, α, ν0, by simpa [blockSlice] using hne⟩
      have hall : ∀ j : Fin (B.order i + 1), blockSlice B A' i j α ν0 = 0 := by
        intro j
        by_cases hj0 : (j : ℕ) = 0
        · have hjeq : j = ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ := Fin.ext hj0
          rw [hjeq]; exact hslice0
        · have hposj : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
          exact hslice_above_zero j (by omega) α ν0
      have hzeroU : UrankTop (Fq := Fq) p B A' i (bmaxRank B A (B.rank i)) α ν0 = 0 := by
        rw [hbmax_eq]
        unfold UrankTop
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> simp [hall j]
      rw [hzeroU] at hν0
      exact hν0 rfl
    · obtain ⟨ν0, hν0⟩ := hU'_ne
      have hpos : 0 < blockLeading B A i := Nat.pos_of_ne_zero hb0
      have hU'eq : UrankTop (Fq := Fq) p B A' i (bmaxRank B A (B.rank i)) α ν0 =
          blockSlice B A' i ⟨blockLeading B A i,
            Nat.lt_succ_of_le (blockLeading_le B A i)⟩ α ν0 := by
        rw [hbmax_eq]
        let j0 : Fin (B.order i + 1) :=
          ⟨blockLeading B A i, Nat.lt_succ_of_le (blockLeading_le B A i)⟩
        have hsum : UrankTop (Fq := Fq) p B A' i (blockLeading B A i) α ν0 =
            ∑ j : Fin (B.order i + 1),
              (if blockLeading B A i ≤ (j : ℕ) then
                blockSlice B A' i j α ν0 *
                  VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) (blockLeading B A i)
                else 0) := by
          unfold UrankTop
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> rfl
        rw [hsum, Finset.sum_eq_single j0]
        · simp only [j0, le_refl, if_true]
          have hV := VrankOp_self_eq_one (Fq := Fq) (C := C) p (B.rank i)
            (blockLeading B A i) (B.rank_pos i) hpos
          rw [hV, mul_one]
        · intro j _ hjne
          by_cases hle : blockLeading B A i ≤ (j : ℕ)
          · have hgt : blockLeading B A i < (j : ℕ) := by
              have hne' : (j : ℕ) ≠ blockLeading B A i := by
                intro hjeq
                apply hjne
                exact Fin.ext hjeq
              omega
            rw [if_pos hle, hslice_above_zero j hgt α ν0, zero_mul]
          · rw [if_neg hle]
        · intro hnot
          exact absurd (Finset.mem_univ j0) hnot
      have hslice_coeff_ne :
          (blockSlice B A' i ⟨blockLeading B A i,
            Nat.lt_succ_of_le (blockLeading_le B A i)⟩ α ν0).coeff i0 ≠ 0 := by
        intro hz
        apply hν0
        rw [hU'eq]; exact hz
      have hslice_ne : blockSlice B A' i ⟨blockLeading B A i,
            Nat.lt_succ_of_le (blockLeading_le B A i)⟩ α ν0 ≠ 0 := by
        intro hz
        exact hslice_coeff_ne (by rw [hz]; rfl)
      exact ⟨blockLeading_le B A i, α, ν0, by simpa [blockSlice] using hslice_ne⟩
  have hi' : i ∈ retainedBlocks B A' := by
    rw [mem_retainedBlocks_iff]
    obtain ⟨hjle, α0, ν0, hne0⟩ := hslice_top
    exact ⟨blockLeading B A i, hjle, α0, ν0, hne0⟩
  have hbl' : blockLeading B A' i = blockLeading B A i := by
    apply le_antisymm
    · by_contra hnot
      have hgt : blockLeading B A i < blockLeading B A' i := Nat.lt_of_not_ge hnot
      have hle := blockLeading_le B A' i
      obtain ⟨hjle, α0, ν0, hne0⟩ :=
        (blockLeading_spec_and_max B A' i hi').1
      have hz := hslice_above_zero ⟨blockLeading B A' i, Nat.lt_succ_of_le hle⟩ hgt α0 ν0
      apply hne0
      simpa [blockSlice] using hz
    · by_contra hnot
      have hlt : blockLeading B A' i < blockLeading B A i := Nat.lt_of_not_ge hnot
      exact blockLeading_max B A' i hlt (blockLeading_le B A i) hslice_top
  have hbmax'' : bmaxRank B A' (B.rank i) = bmaxRank B A (B.rank i) := by
    rw [bmaxRank_eq_of_rank B A' i, bmaxRank_eq_of_rank B A i, hbl']
  have hi'' : i ∈ retainedBlocks B (mp L * mp Q) := by
    rw [← hA'_eq]; exact hi'
  have hbmax_prod : bmaxRank B (mp L * mp Q) (B.rank i) = bmaxRank B A (B.rank i) := by
    rw [← hA'_eq]; exact hbmax''
  have hmapped_zero : (∑ ν : Fin (B.width i),
      (iterateFrobeniusEquiv C p i0).symm
        ((UrankTop (Fq := Fq) p B (mp L * mp Q) i
          (bmaxRank B (mp L * mp Q) (B.rank i)) α ν).coeff i0) ⊗ₜ[k]
      (mp R (B.inputEquiv ⟨i, ν⟩) β).coeff j0 : C ⊗[k] C) = 0 := by
    have hPV := pairVanishes_multi_of_truncIntegral_of_cofinalCount (Fq := Fq) (K := C)
      p hCofinal hp B f hf (mp P) (mp Q) hmpP_poly hmpQ_poly hmpP_alg hmpQ_alg
      (mp L) (mp R) hkerL hkerR hTruncL hTruncR i hi'' i0 j0 α β
    simpa [PairVanishesSubfield, PairVanishesOver, k] using hPV
  have hmapped_zero' : (∑ ν : Fin (B.width i),
      (iterateFrobeniusEquiv C p i0).symm
        ((UrankTop (Fq := Fq) p B A' i
          (bmaxRank B A (B.rank i)) α ν).coeff i0) ⊗ₜ[k]
      (mp R (B.inputEquiv ⟨i, ν⟩) β).coeff j0 : C ⊗[k] C) = 0 := by
    simpa [hbmax_prod, hA'_eq] using hmapped_zero
  exact hne_U' hmapped_zero'

end CarlitzAxSchanuel
