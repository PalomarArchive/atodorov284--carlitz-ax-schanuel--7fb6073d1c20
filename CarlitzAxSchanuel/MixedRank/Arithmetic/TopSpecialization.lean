module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.SpecializationAssembly
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationPack
public import CarlitzAxSchanuel.MixedRank.Arithmetic.IntegralityModel
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ConstantFieldEmbedding

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Constant-field rational specialization over an algebraically closed field

For an algebraically closed field `C` of characteristic `p` over `k = F_q(θ)` and a rank `r`,
the `q^r`-fixed constants form a finite field `D ⊆ C` and `RatFunc D` embeds into `C` as the
subfield `kBlock C r = F_{q^r}(θ)`. This gives a `RatFunc D`-linear specialization base used
for.
-/

namespace CarlitzAxSchanuel

universe u v

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct nonZeroDivisors

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra Fq C] [Algebra (RatFunc Fq) C]
  [IsScalarTower Fq (RatFunc Fq) C]
  [Algebra Fq[X] C] [IsScalarTower Fq Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
variable {p : ℕ} [Fact p.Prime] [CharP C p]

/-- The subfield of `C` fixed by `x ↦ x^(q^r)` (for arbitrary field `C`). -/
noncomputable def fixedRankSubfield (f : ℕ) (hf : Fintype.card Fq = p ^ f) (r : ℕ) :
    IntermediateField Fq C where
  carrier := {x : C | x ^ (p ^ (f * r)) = x}
  zero_mem' := by
    have hpos : 0 < p ^ (f * r) := pow_pos (Fact.out : p.Prime).pos _
    simp [zero_pow hpos.ne']
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ^ (p ^ (f * r)) = x + y
    rw [add_pow_char_pow, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ (p ^ (f * r)) = x * y
    rw [mul_pow, hx, hy]
  algebraMap_mem' := by
    intro c
    change (algebraMap Fq C c) ^ (p ^ (f * r)) = algebraMap Fq C c
    rw [← map_pow]
    congr 1
    have hpow := FiniteField.pow_card_pow (K := Fq) r c
    have hcard : Fintype.card Fq ^ r = p ^ (f * r) := by
      rw [hf, ← pow_mul]
    rwa [hcard] at hpow
  inv_mem' := by
    intro x hx
    change (x⁻¹) ^ (p ^ (f * r)) = x⁻¹
    rw [inv_pow, hx]

/-- Membership in `fixedRankSubfield` is the rank-Frobenius fixed condition. -/
lemma mem_fixedRankSubfield_iff (f : ℕ) (hf : Fintype.card Fq = p ^ f) (r : ℕ) (x : C) :
    x ∈ fixedRankSubfield (Fq := Fq) (C := C) (p := p) f hf r ↔
      x ^ qRank (Fq := Fq) r = x := by
  change x ^ (p ^ (f * r)) = x ↔ x ^ (Fintype.card Fq ^ r) = x
  rw [hf, ← pow_mul]

lemma fixedRankSubfield_finite (f : ℕ) (hf : Fintype.card Fq = p ^ f) (r : ℕ) (hr : 0 < r) :
    Finite (fixedRankSubfield (Fq := Fq) (C := C) (p := p) f hf r) := by
  classical
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  have hN : 0 < f * r := Nat.mul_pos hfpos hr
  have hpow : 1 < p ^ (f * r) :=
    Nat.one_lt_pow hN.ne' (Fact.out : p.Prime).one_lt
  have hpoly : (Polynomial.X ^ (p ^ (f * r)) - Polynomial.X : Polynomial C) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hpow
  have hfin : {x : C | (Polynomial.X ^ (p ^ (f * r)) - Polynomial.X :
      Polynomial C).IsRoot x}.Finite :=
    Polynomial.finite_setOfPred_isRoot hpoly
  have hsub : ((fixedRankSubfield (Fq := Fq) (C := C) (p := p) f hf r :
        IntermediateField Fq C) : Set C) ⊆
      {x : C | (Polynomial.X ^ (p ^ (f * r)) - Polynomial.X : Polynomial C).IsRoot x} := by
    intro x hx
    have hx' : x ^ (p ^ (f * r)) = x := hx
    change (Polynomial.X ^ (p ^ (f * r)) - Polynomial.X : Polynomial C).eval x = 0
    simp [hx']
  exact Set.Finite.to_subtype (hfin.subset hsub)


/-- Bundled `RatFunc`-algebra structure on `C` from the `q^r`-fixed constant field inside an
arbitrary extension `C/k`. -/
structure RatConstEmbedding (Fq : Type u) (C : Type v) [Field Fq] [Fintype Fq] [Field C]
    [Algebra Fq C] [Algebra (RatFunc Fq) C] [IsScalarTower Fq (RatFunc Fq) C]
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

attribute [instance] RatConstEmbedding.field RatConstEmbedding.fintype
  RatConstEmbedding.algebraFq RatConstEmbedding.algebraRF
  RatConstEmbedding.algebraRFq_RF RatConstEmbedding.isScalarTower

lemma RatConstEmbedding.fql_finiteDimensional {r : ℕ} (E : RatConstEmbedding (Fq := Fq) (C := C) (p := p) r) :
    FiniteDimensional Fq E.Fql := by
  haveI : Finite E.Fql := Finite.of_fintype E.Fql
  exact Module.Finite.of_finite

lemma RatConstEmbedding.fql_isAlgebraic {r : ℕ} (E : RatConstEmbedding (Fq := Fq) (C := C) (p := p) r) :
    Algebra.IsAlgebraic Fq E.Fql :=
  { isAlgebraic := fun x => IsAlgebraic.of_finite Fq x }

/-- For `r > 0`, the `q^r`-fixed constants inside an algebraically closed `C` form a finite
field `D`, and `RatFunc D` embeds into `C` as the subfield generated by `θ` and `D`, which
contains `kBlock C r`. -/
lemma aeval_theta_eq_algebraMap_any (q : Fq[X]) :
    Polynomial.aeval (R := Fq) (A := C) (algebraMap (RatFunc Fq) C RatFunc.X) q =
      algebraMap Fq[X] C q := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n a =>
      have hC : algebraMap Fq C a = algebraMap Fq[X] C (Polynomial.C a) := by
        rw [IsScalarTower.algebraMap_apply Fq Fq[X] C a]
        simp
      have hX : algebraMap (RatFunc Fq) C RatFunc.X = algebraMap Fq[X] C Polynomial.X := by
        rw [← RatFunc.algebraMap_X (K := Fq)]
        exact (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) C Polynomial.X).symm
      rw [show Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n from
        Polynomial.C_mul_X_pow_eq_monomial.symm]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [hC, hX]

theorem nonempty_ratConstEmbedding
    [IsAlgClosed C]
    (hp : p = ringChar Fq) (r : ℕ) (hr : 0 < r) :
    Nonempty (RatConstEmbedding (Fq := Fq) (C := C) (p := p) r) := by
  classical
  haveI hcharFq : CharP Fq p := hp ▸ ringChar.charP Fq
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  haveI : Finite Fq := Finite.of_fintype Fq
  haveI : Fact (Nat.Prime p) := inferInstance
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
    · intro x
      exact ⟨x, rfl⟩
    · ext c
      exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) C c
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
  let instRFq_RD : Algebra (RatFunc Fq) (RatFunc D) :=
    (ratFuncMapRingHom (Fq := Fq) (Fql := D)).toAlgebra
  letI : Algebra (RatFunc Fq) (RatFunc D) := instRFq_RD
  have hRK_map_rh : (algebraMap (RatFunc D) C : RatFunc D →+* C) = ratMap.toRingHom :=
    RingHom.algebraMap_toAlgebra ratMap.toRingHom
  have hRK_map : ∀ x : RatFunc D, algebraMap (RatFunc D) C x = ratMap x := fun x => by
    simpa using RingHom.congr_fun hRK_map_rh x
  have hRF_RD_map_rh : (algebraMap (RatFunc Fq) (RatFunc D) : RatFunc Fq →+* RatFunc D) =
      ratFuncMapRingHom (Fq := Fq) (Fql := D) :=
    RingHom.algebraMap_toAlgebra (ratFuncMapRingHom (Fq := Fq) (Fql := D))
  have hRF_RD_map : ∀ x : RatFunc Fq,
      algebraMap (RatFunc Fq) (RatFunc D) x =
        ratFuncMapRingHom (Fq := Fq) (Fql := D) x := fun x => by
    simpa using RingHom.congr_fun hRF_RD_map_rh x
  have hratMap_poly : ∀ q : D[X], ratMap (algebraMap D[X] (RatFunc D) q) = φpoly q := by
    intro q
    have h1 : algebraMap D[X] (RatFunc D) q = algebraMap D[X] (RatFunc D) q /
        algebraMap D[X] (RatFunc D) 1 := by simp
    rw [h1, RatFunc.liftAlgHom_apply_div]
    simp
  have htheta : algebraMap (RatFunc D) C RatFunc.X =
      algebraMap (RatFunc Fq) C RatFunc.X := by
    rw [hRK_map, ← RatFunc.algebraMap_X (K := D)]
    rw [hratMap_poly Polynomial.X]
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
        rw [hRF_RD_map, ratFuncMapRingHom_poly_apply]
        change ratMap (algebraMap D[X] (RatFunc D) (q.map (algebraMap Fq D))) = _
        rw [hratMap_poly]
        change Polynomial.aeval (R := D) (A := C) θ (q.map (algebraMap Fq D)) = _
        rw [Polynomial.aeval_map_algebraMap (R := Fq) (A := D) (B := C) (x := θ) q]
        exact aeval_theta_eq_algebraMap_any q
      change algebraMap (RatFunc Fq) C (algebraMap Fq[X] (RatFunc Fq) q) =
        algebraMap (RatFunc D) C
          (algebraMap (RatFunc Fq) (RatFunc D) (algebraMap Fq[X] (RatFunc Fq) q))
      rw [hL, hR]
    exact IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap (RatFunc Fq) C) x =
        ((algebraMap (RatFunc D) C).comp (algebraMap (RatFunc Fq) (RatFunc D))) x
      exact RingHom.congr_fun hcomp x)
  have hratMap_C : ∀ d : D, ratMap (algebraMap D (RatFunc D) d) = d := by
    intro d
    exact ratMap.commutes d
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
    kBlock_subset_range := hkBlock }⟩


end CarlitzAxSchanuel
