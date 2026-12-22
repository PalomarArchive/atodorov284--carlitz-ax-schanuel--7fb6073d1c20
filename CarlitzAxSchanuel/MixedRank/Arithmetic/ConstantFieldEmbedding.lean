module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Conjugate
public import CarlitzAxSchanuel.MixedRank.Arithmetic.GaloisModel

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Constant-field embedding `F_{q^l} ⊆ K`

Inside a finite Galois model `K / F_q(θ)` containing the `q^r`-fixed constants for the active
ranks `r ∈ R`, we construct the `F_{q^l}` constant subfield for `l = lcm R`, with compatible
`RatFunc F_{q^l}` algebra structure on `K`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped nonZeroDivisors

section RatFuncInstances

/-- Coefficient extension `RatFunc Fq →+* RatFunc Fql` induced by an `Fq`-algebra structure on
`Fql`. -/
noncomputable def ratFuncMapRingHom {Fq Fql : Type*} [Field Fq] [Field Fql] [Algebra Fq Fql] :
    RatFunc Fq →+* RatFunc Fql :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap Fq Fql))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap Fq Fql).injective))

/-- The ring hom `Fq[X] →+* RatFunc Fql` sending `X ↦ RatFunc.X` and coefficients through
`Fq → Fql`. -/
noncomputable def polyToRatFuncRingHom {Fq Fql : Type*} [Field Fq] [Field Fql]
    [Algebra Fq Fql] : Fq[X] →+* RatFunc Fql :=
  (algebraMap Fql[X] (RatFunc Fql)).comp (Polynomial.mapRingHom (algebraMap Fq Fql))

end RatFuncInstances

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [Algebra Fq K] [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `(-1) ^ (p ^ n) = -1` in characteristic `p`. -/
lemma neg_one_pow_prime_pow_eq_neg_one (n : ℕ) : (-1 : K) ^ (p ^ n) = -1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with hp2 | hpodd
  · subst hp2
    have h1 : (-1 : K) = 1 := by
      rw [neg_one_eq_one_iff]
      exact ringChar.eq K 2
    rw [h1, one_pow]
  · have hodd : Odd (p ^ n) := hpodd.pow
    exact Odd.neg_one_pow hodd

/-- The subfield of elements satisfying `x ^ (p ^ (f * m)) = x`, i.e. the fixed field of the
`(f*m)`-th Frobenius power, where `|Fq| = p^f`. -/
noncomputable def fixedPowSubfield (f : ℕ) (hf : Fintype.card Fq = p ^ f) (m : ℕ) :
    IntermediateField Fq K where
  carrier := {x : K | x ^ (p ^ (f * m)) = x}
  zero_mem' := by
    have hpos : 0 < p ^ (f * m) := pow_pos (Fact.out : p.Prime).pos _
    simp [zero_pow hpos.ne']
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ^ (p ^ (f * m)) = x + y
    rw [add_pow_char_pow, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ (p ^ (f * m)) = x * y
    rw [mul_pow, hx, hy]
  algebraMap_mem' := by
    intro c
    change (algebraMap Fq K c) ^ (p ^ (f * m)) = algebraMap Fq K c
    rw [← map_pow]
    congr 1
    have hpow := FiniteField.pow_card_pow m c
    rw [hf, ← pow_mul] at hpow
    exact hpow
  inv_mem' := by
    intro x hx
    change (x⁻¹) ^ (p ^ (f * m)) = x⁻¹
    rw [inv_pow, hx]

lemma mem_fixedPowSubfield_iff (f : ℕ) (hf : Fintype.card Fq = p ^ f) (m : ℕ) (x : K) :
    x ∈ fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf m ↔
      x ^ (Fintype.card Fq ^ m) = x := by
  change x ^ (p ^ (f * m)) = x ↔ _
  rw [hf, ← pow_mul]


/-- The fixed field of a positive Frobenius power is finite. -/
lemma fixedPowSubfield_finite (f : ℕ) (hf : Fintype.card Fq = p ^ f) (m : ℕ) (hm : 0 < m) :
    Finite (fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf m) := by
  classical
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · rw [h0, pow_zero] at hf
      have := Fintype.one_lt_card (α := Fq)
      omega
    · exact hpos
  have hN : 0 < f * m := Nat.mul_pos hfpos hm
  have hpow : 1 < p ^ (f * m) :=
    Nat.one_lt_pow (Nat.ne_of_gt hN) (Fact.out : p.Prime).one_lt
  have hpoly : (Polynomial.X ^ (p ^ (f * m)) - Polynomial.X : Polynomial K) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hpow
  have hfin : {x : K | (Polynomial.X ^ (p ^ (f * m)) - Polynomial.X :
      Polynomial K).IsRoot x}.Finite :=
    Polynomial.finite_setOfPred_isRoot hpoly
  have hsub : ((fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf m :
        IntermediateField Fq K) : Set K) ⊆
      {x : K | (Polynomial.X ^ (p ^ (f * m)) - Polynomial.X : Polynomial K).IsRoot x} := by
    intro x hx
    have hx' : x ^ (p ^ (f * m)) = x := hx
    change (Polynomial.X ^ (p ^ (f * m)) - Polynomial.X : Polynomial K).eval x = 0
    simp [hx']
  exact Set.Finite.to_subtype (hfin.subset hsub)

/-- If the `q^r`-fixed set has `q^r` elements, then the corresponding fixed field has degree
`r` over `Fq`. -/
lemma finrank_fixedPowSubfield_eq_rank (f : ℕ) (hf : Fintype.card Fq = p ^ f)
    (r : ℕ) (hr : 0 < r)
    (hconst_r : ({y : K | y ^ qRank (Fq := Fq) r = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    Module.finrank Fq (fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf r) = r := by
  classical
  let D := fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf r
  haveI hfin : Finite D := fixedPowSubfield_finite f hf r hr
  haveI : Fintype D := Fintype.ofFinite D
  have hseteq : (D : Set K) = {y : K | y ^ qRank (Fq := Fq) r = y} := by
    ext y
    change (y ∈ D) ↔ _
    rw [mem_fixedPowSubfield_iff f hf r y]
    rfl
  have hcardD : Fintype.card D = Fintype.card Fq ^ r := by
    rw [Fintype.card_eq_nat_card]
    change (D : Set K).ncard = Fintype.card Fq ^ r
    rw [hseteq]
    simpa [qRank] using hconst_r
  have hcardpow := Module.card_eq_pow_finrank (K := Fq) (V := D)
  rw [hcardD] at hcardpow
  have hbase : 1 < Fintype.card Fq := Fintype.one_lt_card
  exact Nat.pow_right_injective hbase hcardpow.symm


/-- There is a finite constant subfield `C ⊆ K` over `Fq` whose degree is divisible by
`l = lcm R`, assuming the `q^r`-fixed set has `q^r` elements for each active rank `r ∈ R`. -/
lemma lcm_rank_dvd_finrank_constField (hp : p = ringChar Fq)
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r)
    (hconst : ∀ r ∈ R, ({y : K | y ^ qRank (Fq := Fq) r = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    ∃ C : IntermediateField Fq K,
      Finite C ∧ FiniteDimensional Fq C ∧
        Finset.lcm R id ∣ Module.finrank Fq C := by
  classical
  haveI hcharFq : CharP Fq p := by rw [hp]; exact ringChar.charP Fq
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  haveI : Finite Fq := Finite.of_fintype Fq
  let f : ℕ := Module.finrank (ZMod p) Fq
  have hf : Fintype.card Fq = p ^ f := (FiniteField.pow_finrank_eq_card p Fq).symm
  obtain ⟨F, hF1, hF⟩ := exists_constant_exponent (Fq := Fq) (K := K)
  have hFpos : 0 < F := by omega
  let C : IntermediateField Fq K := fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf F
  have hfinC : Finite C := fixedPowSubfield_finite (Fq := Fq) (K := K) (p := p) f hf F hFpos
  haveI : Finite C := hfinC
  haveI : FiniteDimensional Fq C := Module.Finite.of_finite
  refine ⟨C, hfinC, inferInstance, ?_⟩
  apply Finset.lcm_dvd
  intro r hr
  have hrpos : 0 < r := hRpos r hr
  let Dr : IntermediateField Fq K :=
    fixedPowSubfield (Fq := Fq) (K := K) (p := p) f hf r
  have hle : Dr ≤ C := by
    intro y hy
    have hyq : y ^ (Fintype.card Fq ^ r) = y := (mem_fixedPowSubfield_iff f hf r y).mp hy
    have hyq' : y ^ qRank (Fq := Fq) r = y := hyq
    have hfixedC : y ^ (Fintype.card Fq ^ F) = y :=
      hF y ⟨r, hrpos, hyq'⟩
    exact (mem_fixedPowSubfield_iff f hf F y).mpr hfixedC
  have hdvd : Module.finrank Fq Dr ∣ Module.finrank Fq C :=
    IntermediateField.finrank_dvd_of_le_right hle
  have hrank : Module.finrank Fq Dr = r :=
    finrank_fixedPowSubfield_eq_rank f hf r hrpos (hconst r hr)
  rw [hrank] at hdvd
  exact hdvd


/-- A finite field `C` over `Fq` contains an `Fq`-subfield of degree `l` whenever `l` divides
`[C: Fq]`. -/
lemma exists_subfield_finrank_of_dvd
    {C : IntermediateField Fq K} [Finite C]
    (hp : p = ringChar Fq) (l : ℕ) (hl : 0 < l)
    (hdvd : l ∣ Module.finrank Fq C) :
    ∃ E : IntermediateField Fq C, Module.finrank Fq E = l := by
  classical
  letI : Finite Fq := Finite.of_fintype Fq
  haveI : FiniteDimensional Fq C := Module.Finite.of_finite
  letI : CharP Fq p := hp ▸ ringChar.charP Fq
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let d := Module.finrank (ZMod p) Fq
  have hd : 0 < d := Module.finrank_pos
  let m := d * l
  let G := GaloisField p m
  have hm : m ≠ 0 := (Nat.mul_pos hd hl).ne'
  have hGdim : Module.finrank (ZMod p) G = m := GaloisField.finrank p hm
  have hdivrank : Module.finrank (ZMod p) Fq ∣ Module.finrank (ZMod p) G := by
    rw [hGdim]
    exact dvd_mul_right d l
  obtain ⟨φ₀⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := Fq) (L := G) hdivrank
  letI : Algebra Fq G := φ₀.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) Fq G :=
    .of_algebraMap_eq' (Subsingleton.elim _ _)
  have hmul := Module.finrank_mul_finrank (ZMod p) Fq G
  have hGdeg : Module.finrank Fq G = l := by
    rw [hGdim] at hmul
    dsimp [d, m] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd hmul
  have hdivrank' : Module.finrank Fq G ∣ Module.finrank Fq C := by
    rw [hGdeg]
    exact hdvd
  obtain ⟨φ₁⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := Fq) (K := G) (L := C) hdivrank'
  refine ⟨φ₁.fieldRange, ?_⟩
  calc
    Module.finrank Fq φ₁.fieldRange = Module.finrank Fq G :=
      φ₁.equivFieldRange.toLinearEquiv.finrank_eq.symm
    _ = l := hGdeg


/-- `θ = RatFunc.X` is transcendental over `Fq` inside any `RatFunc Fq`-algebra. -/
lemma transcendental_theta :
    Transcendental Fq (algebraMap (RatFunc Fq) K RatFunc.X) := by
  have H : Transcendental Fq (RatFunc.X : RatFunc Fq) := RatFunc.transcendental_X
  refine H.ringHom_of_comp_eq (f := RingHom.id Fq) (g := algebraMap (RatFunc Fq) K) ?_ ?_ ?_
  · intro x
    exact ⟨x, rfl⟩
  · exact (algebraMap (RatFunc Fq) K).injective
  · ext c
    exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K c


/-- On polynomials, `aeval θ` agrees with the structure map `Fq[X] → K`. -/
lemma aeval_theta_eq_algebraMap (q : Fq[X]) :
    Polynomial.aeval (R := Fq) (A := K) (algebraMap (RatFunc Fq) K RatFunc.X) q =
      algebraMap Fq[X] K q := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n a =>
      have hC : algebraMap Fq K a = algebraMap Fq[X] K (Polynomial.C a) := by
        rw [IsScalarTower.algebraMap_apply Fq Fq[X] K a]
        simp
      have hX : algebraMap (RatFunc Fq) K RatFunc.X = algebraMap Fq[X] K Polynomial.X := by
        rw [← RatFunc.algebraMap_X (K := Fq)]
        exact (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K Polynomial.X).symm
      rw [show Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n from
        Polynomial.C_mul_X_pow_eq_monomial.symm]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [hC, hX]


lemma ratFuncMapRingHom_poly_apply {Fq Fql : Type*} [Field Fq] [Field Fql] [Algebra Fq Fql]
    (p : Fq[X]) :
    ratFuncMapRingHom (Fq := Fq) (Fql := Fql) (algebraMap Fq[X] (RatFunc Fq) p) =
      algebraMap Fql[X] (RatFunc Fql) (p.map (algebraMap Fq Fql)) := by
  let φ : Fq[X] →+* Fql[X] := Polynomial.mapRingHom (algebraMap Fq Fql)
  have hφ : (Fq[X])⁰ ≤ (Fql[X])⁰.comap φ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap Fq Fql).injective)
  have h1 : algebraMap Fq[X] (RatFunc Fq) p = algebraMap Fq[X] (RatFunc Fq) p /
      algebraMap Fq[X] (RatFunc Fq) 1 := by simp
  rw [h1]
  change RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap Fq Fql)) hφ _ = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  simp [φ]


universe u

/-- Data for a constant-field embedding `Fql ⊆ K` of degree `l` over `Fq`, with compatible
`RatFunc Fql` and `Fq[X]` algebra structures on `K`. -/
structure ConstantFieldEmbedding
    (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type u) [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [Algebra Fq K]
    [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (l : ℕ) where
  Fql : Type u
  [field : Field Fql]
  [fintype : Fintype Fql]
  [algebraFq : Algebra Fq Fql]
  [finiteDimensional : FiniteDimensional Fq Fql]
  finrank_eq : Module.finrank Fq Fql = l
  iota : Fql →ₐ[Fq] K
  [algebraFqlK : Algebra Fql K]
  [algebraRatFunc : Algebra (RatFunc Fql) K]
  [algebraRF_RF : Algebra (RatFunc Fq) (RatFunc Fql)]
  [algebraFqX_RF : Algebra Fq[X] (RatFunc Fql)]
  iota_injective : Function.Injective iota
  isScalarTowerFq : IsScalarTower Fq Fql K
  isScalarTowerRatFunc : IsScalarTower (RatFunc Fq) (RatFunc Fql) K
  isScalarTowerFqX : IsScalarTower Fq[X] (RatFunc Fql) K
  algebraMap_fql_eq : ∀ x : Fql, algebraMap Fql K x = iota x
  theta_compat : algebraMap (RatFunc Fql) K RatFunc.X = algebraMap (RatFunc Fq) K RatFunc.X
  algebraRatFunc_poly_compat : ∀ p : Polynomial Fql,
    algebraMap (RatFunc Fql) K (algebraMap (Polynomial Fql) (RatFunc Fql) p) =
      Polynomial.aeval (R := Fql) (A := K) (algebraMap (RatFunc Fq) K RatFunc.X) p
  ratFunc_injective : Function.Injective (algebraMap (RatFunc Fql) K)
  fqX_compat : ∀ q : Fq[X],
    algebraMap (RatFunc Fql) K (algebraMap Fq[X] (RatFunc Fql) q) = algebraMap Fq[X] K q
  finiteDimensionalRatFunc : FiniteDimensional (RatFunc Fql) K
  isGaloisRatFunc : IsGalois (RatFunc Fql) K

attribute [instance] ConstantFieldEmbedding.field ConstantFieldEmbedding.fintype
  ConstantFieldEmbedding.algebraFq ConstantFieldEmbedding.finiteDimensional
  ConstantFieldEmbedding.algebraFqlK ConstantFieldEmbedding.algebraRatFunc
  ConstantFieldEmbedding.algebraRF_RF ConstantFieldEmbedding.algebraFqX_RF
  ConstantFieldEmbedding.isScalarTowerFq ConstantFieldEmbedding.isScalarTowerRatFunc
  ConstantFieldEmbedding.isScalarTowerFqX ConstantFieldEmbedding.finiteDimensionalRatFunc
  ConstantFieldEmbedding.isGaloisRatFunc

/-- Constant-field `F_{q^l}` embedding inside a finite Galois model
`K / F_q(θ)`: given the fixed-constant counts for the active ranks `R` and `l = lcm R`,
there is a field `Fql` of degree `l` over `Fq` embedded in `K`, with compatible
`RatFunc Fql` algebra structure on `K`, making `K / RatFunc Fql` finite Galois. -/
theorem exists_constantFieldEmbedding (hp : p = ringChar Fq)
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r) (hRne : R.Nonempty)
    (hconst : ∀ r ∈ R, ({y : K | y ^ qRank (Fq := Fq) r = y} : Set K).ncard =
      qRank (Fq := Fq) r) :
    Nonempty (ConstantFieldEmbedding (Fq := Fq) (K := K) (p := p) (Finset.lcm R id)) := by
  classical
  obtain ⟨C, hfinC, hdimC, hldvd⟩ :=
    lcm_rank_dvd_finrank_constField (Fq := Fq) (K := K) (p := p) hp R hRpos hconst
  haveI : Finite C := hfinC
  have hl : 0 < Finset.lcm R id := by
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun r hr => (hRpos r hr).ne')
  obtain ⟨E, hErank⟩ := exists_subfield_finrank_of_dvd (Fq := Fq) (K := K) (p := p)
    (C := C) hp (Finset.lcm R id) hl hldvd
  haveI : Finite E := Finite.of_injective (fun x : E => (x : C)) Subtype.val_injective
  haveI : Fintype E := Fintype.ofFinite E
  haveI : FiniteDimensional Fq E := Module.Finite.of_finite
  let ι : E →ₐ[Fq] K := (C.val : C →ₐ[Fq] K).comp (E.val : E →ₐ[Fq] C)
  have hιinj : Function.Injective ι := by
    intro x y hxy
    apply (E.val : E →ₐ[Fq] C).injective
    apply (C.val : C →ₐ[Fq] K).injective
    exact hxy
  let instEK : Algebra E K := ι.toRingHom.toAlgebra
  letI : Algebra E K := instEK
  have hEK_map_rh : (algebraMap E K : E →+* K) = ι.toRingHom :=
    RingHom.algebraMap_toAlgebra ι.toRingHom
  have hEK_map : ∀ x : E, algebraMap E K x = ι x := fun x => by
    simpa using RingHom.congr_fun hEK_map_rh x
  have hstFqEK : IsScalarTower Fq E K :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [hEK_map]
      exact (ι.commutes c).symm
  haveI : Algebra.IsAlgebraic Fq E :=
    { isAlgebraic := fun x => IsAlgebraic.of_finite Fq x }
  let θ : K := algebraMap (RatFunc Fq) K RatFunc.X
  have htrans_Fq : Transcendental Fq θ := transcendental_theta (Fq := Fq) (K := K)
  have htrans_E : Transcendental E θ := htrans_Fq.extendScalars E
  let φpoly : E[X] →ₐ[E] K := Polynomial.aeval (R := E) (A := K) θ
  have hφpoly_inj : Function.Injective φpoly := by
    have h := (transcendental_iff_injective (R := E) (A := K) (x := θ)).mp htrans_E
    simpa [φpoly] using h
  have hφdiv : (E[X])⁰ ≤ (K)⁰.comap φpoly :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφpoly_inj
  let ratMap : RatFunc E →ₐ[E] K := RatFunc.liftAlgHom φpoly hφdiv
  have hrat_inj : Function.Injective ratMap :=
    RatFunc.liftAlgHom_injective _ hφpoly_inj
  let instRK : Algebra (RatFunc E) K := ratMap.toRingHom.toAlgebra
  letI : Algebra (RatFunc E) K := instRK
  let instRF_RF : Algebra (RatFunc Fq) (RatFunc E) :=
    (ratFuncMapRingHom (Fq := Fq) (Fql := E)).toAlgebra
  letI : Algebra (RatFunc Fq) (RatFunc E) := instRF_RF
  let instFqX_RF : Algebra Fq[X] (RatFunc E) :=
    (polyToRatFuncRingHom (Fq := Fq) (Fql := E)).toAlgebra
  letI : Algebra Fq[X] (RatFunc E) := instFqX_RF
  have hRK_map_rh : (algebraMap (RatFunc E) K : RatFunc E →+* K) = ratMap.toRingHom :=
    RingHom.algebraMap_toAlgebra ratMap.toRingHom
  have hRK_map : ∀ x : RatFunc E, algebraMap (RatFunc E) K x = ratMap x := fun x => by
    simpa using RingHom.congr_fun hRK_map_rh x
  have hRF_RF_map_rh : (algebraMap (RatFunc Fq) (RatFunc E) : RatFunc Fq →+* RatFunc E) =
      ratFuncMapRingHom (Fq := Fq) (Fql := E) :=
    RingHom.algebraMap_toAlgebra (ratFuncMapRingHom (Fq := Fq) (Fql := E))
  have hRF_RF_map : ∀ x : RatFunc Fq,
      algebraMap (RatFunc Fq) (RatFunc E) x =
        ratFuncMapRingHom (Fq := Fq) (Fql := E) x := fun x => by
    simpa using RingHom.congr_fun hRF_RF_map_rh x
  have hFqX_RF_map_rh : (algebraMap Fq[X] (RatFunc E) : Fq[X] →+* RatFunc E) =
      polyToRatFuncRingHom (Fq := Fq) (Fql := E) :=
    RingHom.algebraMap_toAlgebra (polyToRatFuncRingHom (Fq := Fq) (Fql := E))
  have hFqX_RF_map : ∀ q : Fq[X],
      algebraMap Fq[X] (RatFunc E) q =
        polyToRatFuncRingHom (Fq := Fq) (Fql := E) q := fun q => by
    simpa using RingHom.congr_fun hFqX_RF_map_rh q
  have hratMap_poly : ∀ p : E[X], ratMap (algebraMap E[X] (RatFunc E) p) = φpoly p := by
    intro p
    have h1 : algebraMap E[X] (RatFunc E) p = algebraMap E[X] (RatFunc E) p /
        algebraMap E[X] (RatFunc E) 1 := by simp
    rw [h1, RatFunc.liftAlgHom_apply_div]
    simp
  have htheta : algebraMap (RatFunc E) K RatFunc.X = algebraMap (RatFunc Fq) K RatFunc.X := by
    rw [hRK_map, ← RatFunc.algebraMap_X (K := E)]
    rw [hratMap_poly Polynomial.X]
    simp [φpoly, θ]
  have hRK_inj : Function.Injective (algebraMap (RatFunc E) K) := by
    intro x y hxy
    apply hrat_inj
    simpa [hRK_map] using hxy
  have hFqX_compat : ∀ q : Fq[X],
      algebraMap (RatFunc E) K (algebraMap Fq[X] (RatFunc E) q) = algebraMap Fq[X] K q := by
    intro q
    rw [hRK_map, hFqX_RF_map q]
    change ratMap (algebraMap E[X] (RatFunc E) (q.map (algebraMap Fq E))) = _
    rw [hratMap_poly]
    change Polynomial.aeval (R := E) (A := K) θ (q.map (algebraMap Fq E)) = _
    rw [Polynomial.aeval_map_algebraMap (R := Fq) (A := E) (B := K) (x := θ) q]
    exact aeval_theta_eq_algebraMap (Fq := Fq) (K := K) q
  have hstRatFunc : IsScalarTower (RatFunc Fq) (RatFunc E) K := by
    have hcomp : (algebraMap (RatFunc Fq) K : RatFunc Fq →+* K) =
        ((algebraMap (RatFunc E) K : RatFunc E →+* K)).comp
          (algebraMap (RatFunc Fq) (RatFunc E) : RatFunc Fq →+* RatFunc E) := by
      apply IsFractionRing.ringHom_ext (A := Fq[X]) (K := RatFunc Fq) (L := K)
      intro p
      have hL : algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) p) =
          algebraMap Fq[X] K p := (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K p).symm
      have hR : algebraMap (RatFunc E) K
          (algebraMap (RatFunc Fq) (RatFunc E) (algebraMap Fq[X] (RatFunc Fq) p)) =
          algebraMap Fq[X] K p := by
        rw [hRF_RF_map, ratFuncMapRingHom_poly_apply]
        change ratMap (algebraMap E[X] (RatFunc E) (p.map (algebraMap Fq E))) = _
        rw [hratMap_poly]
        change Polynomial.aeval (R := E) (A := K) θ (p.map (algebraMap Fq E)) = _
        rw [Polynomial.aeval_map_algebraMap (R := Fq) (A := E) (B := K) (x := θ) p]
        exact aeval_theta_eq_algebraMap (Fq := Fq) (K := K) p
      change algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) p) =
        algebraMap (RatFunc E) K
          (algebraMap (RatFunc Fq) (RatFunc E) (algebraMap Fq[X] (RatFunc Fq) p))
      rw [hL, hR]
    exact IsScalarTower.of_algebraMap_eq (fun x => RingHom.congr_fun hcomp x)
  have hstFqX : IsScalarTower Fq[X] (RatFunc E) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro q
    exact (hFqX_compat q).symm
  haveI : IsScalarTower (RatFunc Fq) (RatFunc E) K := hstRatFunc
  haveI : IsScalarTower Fq[X] (RatFunc E) K := hstFqX
  haveI : FiniteDimensional (RatFunc E) K :=
    Module.Finite.right (RatFunc Fq) (RatFunc E) K
  haveI : IsGalois (RatFunc E) K :=
    IsGalois.tower_top_of_isGalois (RatFunc Fq) (RatFunc E) K
  exact ⟨
    { Fql := ↥E
      field := inferInstance
      fintype := inferInstance
      algebraFq := inferInstance
      finiteDimensional := inferInstance
      finrank_eq := hErank
      iota := ι
      algebraFqlK := instEK
      algebraRatFunc := instRK
      algebraRF_RF := instRF_RF
      algebraFqX_RF := instFqX_RF
      iota_injective := hιinj
      isScalarTowerFq := hstFqEK
      isScalarTowerRatFunc := hstRatFunc
      isScalarTowerFqX := hstFqX
      algebraMap_fql_eq := hEK_map
      theta_compat := htheta
      algebraRatFunc_poly_compat := fun p => by
        rw [hRK_map]
        exact hratMap_poly p
      ratFunc_injective := hRK_inj
      fqX_compat := hFqX_compat
      finiteDimensionalRatFunc := inferInstance
      isGaloisRatFunc := inferInstance }⟩

end CarlitzAxSchanuel
