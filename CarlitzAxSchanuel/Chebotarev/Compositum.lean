module

public import CarlitzAxSchanuel.Chebotarev.Constants
public import CarlitzAxSchanuel.Chebotarev.DegreeCount
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.FieldTheory.FunctionField.ConstantField

@[expose] public section

/-! # A common algebraic closure for the twist (T02a-1a)

For a finite field `Fq` of characteristic `p` and a positive integer `n`, the twist constant
field `D = F_{q^n}` is `FiniteField.Extension Fq p n`.  Its rational function field
`D(theta) = RatFunc D` is an `Fq(theta)`-algebra via coefficient extension, and embeds into
the algebraic closure `AlgebraicClosure (RatFunc Fq)` of `Fq(theta)`.  Along with the embedding
of any finite extension `K / Fq(theta)`, this gives one common algebraic closure carrying both
`K` and `D(theta)`.
-/

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The constant field `D = F_{q^n}` attached to a positive twist degree `n`. -/
noncomputable abbrev twistConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] : Type _ :=
  FiniteField.Extension Fq p n

/-- The degree of `D = F_{q^n}` over `Fq` is `n`. -/
theorem finrank_twistConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Module.finrank Fq (twistConstants (Fq := Fq) p n) = n :=
  FiniteField.finrank_extension Fq p n

/-- The cardinality of `D = F_{q^n}` is `q ^ n`. -/
theorem card_twistConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Nat.card (twistConstants (Fq := Fq) p n) = Fintype.card Fq ^ n := by
  rw [FiniteField.natCard_extension]
  simp [Nat.card_eq_fintype_card]

/-- `D[X]` is an `Fq[X]`-algebra by extending coefficients. -/
noncomputable instance twistConstantsPolynomialAlgebra (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Algebra Fq[X] (twistConstants (Fq := Fq) p n)[X] :=
  Polynomial.algebra Fq (twistConstants (Fq := Fq) p n)

/-- The rational function field `D(theta) = RatFunc D`. -/
noncomputable abbrev twistRational (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] : Type _ :=
  RatFunc (twistConstants (Fq := Fq) p n)

/-- Coefficient extension `Fq(theta) -> D(theta)`. -/
noncomputable def ratFuncMapTwist (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    RatFunc Fq →ₐ[Fq] twistRational (Fq := Fq) p n :=
  RatFunc.mapAlgHom (Polynomial.mapAlg Fq (twistConstants (Fq := Fq) p n))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _
        (algebraMap Fq (twistConstants (Fq := Fq) p n)).injective))

/-- The `Fq(theta)`-algebra structure on `D(theta)`. -/
noncomputable instance twistRationalAlgebra (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Algebra (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
  RatFunc.liftAlgebra Fq (RatFunc (twistConstants (Fq := Fq) p n))

/-- On polynomials, coefficient extension agrees with `D[X] -> D(theta)`. -/
theorem ratFuncMapTwist_algebraMap_poly (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (q : Fq[X]) :
    ratFuncMapTwist (Fq := Fq) p n (algebraMap Fq[X] (RatFunc Fq) q) =
      algebraMap (twistConstants (Fq := Fq) p n)[X] (twistRational (Fq := Fq) p n)
        (algebraMap Fq[X] (twistConstants (Fq := Fq) p n)[X] q) := by
  let hφ : nonZeroDivisors Fq[X] ≤
      Submonoid.comap (Polynomial.mapAlg Fq (twistConstants (Fq := Fq) p n))
        (nonZeroDivisors (twistConstants (Fq := Fq) p n)[X]) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _
        (algebraMap Fq (twistConstants (Fq := Fq) p n)).injective)
  have hmap : (ratFuncMapTwist (Fq := Fq) p n :
        RatFunc Fq → twistRational (Fq := Fq) p n) =
      RatFunc.map (Polynomial.mapAlg Fq (twistConstants (Fq := Fq) p n)) hφ :=
    RatFunc.coe_mapAlgHom_eq_coe_map _ _
  rw [hmap]
  have h1 : algebraMap Fq[X] (RatFunc Fq) q =
      algebraMap Fq[X] (RatFunc Fq) q / algebraMap Fq[X] (RatFunc Fq) 1 := by simp
  have h2 : algebraMap (twistConstants (Fq := Fq) p n)[X] (twistRational (Fq := Fq) p n)
      (algebraMap Fq[X] (twistConstants (Fq := Fq) p n)[X] q) =
      algebraMap (twistConstants (Fq := Fq) p n)[X] (twistRational (Fq := Fq) p n)
        (algebraMap Fq[X] (twistConstants (Fq := Fq) p n)[X] q) /
      algebraMap (twistConstants (Fq := Fq) p n)[X] (twistRational (Fq := Fq) p n) 1 := by
    simp
  rw [h1, h2, RatFunc.map_apply_div]
  simp [Polynomial.algebraMap_def, Polynomial.mapAlg_eq_map]

/-- The `RatFunc.liftAlgebra` structure has the same algebra map as coefficient extension. -/
theorem twistRational_algebraMap_eq_mapRat (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    (algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n) :
        RatFunc Fq → twistRational (Fq := Fq) p n) =
      (ratFuncMapTwist (Fq := Fq) p n : RatFunc Fq → twistRational (Fq := Fq) p n) := by
  let f : RatFunc Fq →+* twistRational (Fq := Fq) p n :=
    algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n)
  let g : RatFunc Fq →+* twistRational (Fq := Fq) p n :=
    (ratFuncMapTwist (Fq := Fq) p n).toRingHom
  have hfg : f = g := by
    apply IsFractionRing.ringHom_ext (A := Fq[X])
    intro q
    have h1 : f (algebraMap Fq[X] (RatFunc Fq) q) =
        algebraMap Fq[X] (twistRational (Fq := Fq) p n) q :=
      (IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq)
        (twistRational (Fq := Fq) p n) q).symm
    have h2 : algebraMap Fq[X] (twistRational (Fq := Fq) p n) q =
        algebraMap (twistConstants (Fq := Fq) p n)[X] (twistRational (Fq := Fq) p n)
          (algebraMap Fq[X] (twistConstants (Fq := Fq) p n)[X] q) := by
      rw [RatFunc.algebraMap_apply (R := Fq[X]) (K := twistConstants (Fq := Fq) p n) q]
      simp only [map_one, div_one]
    rw [h1, h2]
    exact (ratFuncMapTwist_algebraMap_poly (Fq := Fq) p n q).symm
  exact congrArg (fun h : RatFunc Fq →+* twistRational (Fq := Fq) p n =>
    (h : RatFunc Fq → twistRational (Fq := Fq) p n)) hfg

instance twistRational_isScalarTower_fq (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    IsScalarTower Fq (RatFunc Fq) (twistRational (Fq := Fq) p n) := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [twistRational_algebraMap_eq_mapRat (Fq := Fq) p n]
  exact ((ratFuncMapTwist (Fq := Fq) p n).commutes c).symm

instance twistRational_isScalarTower_polynomial (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    IsScalarTower Fq[X] (RatFunc Fq) (twistRational (Fq := Fq) p n) := by
  apply IsScalarTower.of_algebraMap_eq
  intro q
  rw [RatFunc.algebraMap_apply (R := Fq[X]) (K := twistConstants (Fq := Fq) p n) q]
  simp only [map_one, div_one]
  rw [twistRational_algebraMap_eq_mapRat (Fq := Fq) p n]
  change algebraMap (twistConstants (Fq := Fq) p n)[X] (twistRational (Fq := Fq) p n)
      (algebraMap Fq[X] (twistConstants (Fq := Fq) p n)[X] q) =
    (ratFuncMapTwist (Fq := Fq) p n) (algebraMap Fq[X] (RatFunc Fq) q)
  exact (ratFuncMapTwist_algebraMap_poly (Fq := Fq) p n q).symm

instance twistRational_isScalarTower_polynomial_polynomial
    (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] :
    IsScalarTower Fq[X] (twistConstants (Fq := Fq) p n)[X]
      (twistRational (Fq := Fq) p n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- `D[X]` is finite as an `Fq[X]`-module. -/
theorem module_finite_twistConstantsPolynomial (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Module.Finite Fq[X] (twistConstants (Fq := Fq) p n)[X] := by
  classical
  let b := Module.finBasis Fq (twistConstants (Fq := Fq) p n)
  let gen : Set (twistConstants (Fq := Fq) p n)[X] :=
    Set.range (fun i => (Polynomial.C (b i) : (twistConstants (Fq := Fq) p n)[X]))
  have hgenfin : gen.Finite := Set.finite_range _
  have hspan : Submodule.span Fq[X] gen = ⊤ := by
    apply eq_top_iff.mpr
    intro q hq
    clear hq
    have hq' : q ∈ Submodule.span Fq[X] gen := by
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => exact Submodule.add_mem _ h1 h2
      | monomial k a =>
        rw [← b.sum_repr a, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hcoe : (Polynomial.monomial k (b.repr a i • b i) :
              (twistConstants (Fq := Fq) p n)[X]) =
            (algebraMap Fq[X] (twistConstants (Fq := Fq) p n)[X])
                (Polynomial.monomial k (b.repr a i)) *
              (Polynomial.C (b i) : (twistConstants (Fq := Fq) p n)[X]) := by
          rw [Algebra.smul_def]
          simp [Polynomial.algebraMap_def, Polynomial.map_monomial]
        rw [hcoe, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hq'
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨gen, hgenfin, hspan⟩)

/-- `D(theta)` is algebraic over `Fq(theta)`. -/
theorem ratFunc_twist_isAlgebraic (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Algebra.IsAlgebraic (RatFunc Fq) (twistRational (Fq := Fq) p n) := by
  have hfin : Module.Finite Fq[X] (twistConstants (Fq := Fq) p n)[X] :=
    module_finite_twistConstantsPolynomial (Fq := Fq) p n
  have hDX : Algebra.IsAlgebraic Fq[X] (twistConstants (Fq := Fq) p n)[X] :=
    Algebra.IsAlgebraic.of_finite Fq[X] (twistConstants (Fq := Fq) p n)[X]
  have hD : Algebra.IsAlgebraic Fq[X] (twistRational (Fq := Fq) p n) :=
    (IsFractionRing.isAlgebraic_iff'
      (R := Fq[X]) (S := (twistConstants (Fq := Fq) p n)[X])
      (K := twistRational (Fq := Fq) p n)).mp hDX
  refine ⟨fun x => ?_⟩
  exact (IsFractionRing.isAlgebraic_iff Fq[X] (RatFunc Fq)
    (twistRational (Fq := Fq) p n)).mp (hD.isAlgebraic x)

/-- One common algebraic closure of `Fq(theta)` used for all twist constructions. -/
abbrev commonAlgebraicClosure (Fq : Type*) [Field Fq] : Type _ :=
  AlgebraicClosure (RatFunc Fq)

/-- Embed a finite extension `K / Fq(theta)` into the common algebraic closure. -/
noncomputable def embedK (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    K →ₐ[RatFunc Fq] commonAlgebraicClosure Fq :=
  IsAlgClosed.lift

omit [Fintype Fq] in
theorem embedK_injective (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    Function.Injective (embedK (Fq := Fq) K) :=
  RingHom.injective _

/-- Embed the constant extension `D(theta)` into the common algebraic closure. -/
noncomputable def embedTwistRational (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    twistRational (Fq := Fq) p n →ₐ[RatFunc Fq] commonAlgebraicClosure Fq := by
  haveI : Algebra.IsAlgebraic (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
    ratFunc_twist_isAlgebraic (Fq := Fq) p n
  exact IsAlgClosed.lift

theorem embedTwistRational_injective (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Function.Injective (embedTwistRational (Fq := Fq) p n) :=
  RingHom.injective _

/-- `D(theta)` is finite-dimensional over `Fq(theta)` of dimension `n`. -/
theorem finrank_twistRational (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    Module.finrank (RatFunc Fq) (twistRational (Fq := Fq) p n) = n := by
  rw [RatFunc.finrank_ratFunc_ratFunc]
  exact finrank_twistConstants (Fq := Fq) p n

theorem finiteDimensional_twistRational (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] :
    FiniteDimensional (RatFunc Fq) (twistRational (Fq := Fq) p n) := by
  apply FiniteDimensional.of_finrank_pos
  rw [finrank_twistRational]
  exact Nat.pos_of_ne_zero (NeZero.ne n)

/-- The compositum `L = K · D(theta)` inside the common algebraic closure. -/
noncomputable def twistCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField (RatFunc Fq) (commonAlgebraicClosure Fq) :=
  (embedK (Fq := Fq) K).fieldRange ⊔
    (embedTwistRational (Fq := Fq) p n).fieldRange

theorem embedK_mem_twistCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] (x : K) :
    embedK (Fq := Fq) K x ∈ twistCompositum (Fq := Fq) p n K := by
  change embedK (Fq := Fq) K x ∈
    (embedK (Fq := Fq) K).fieldRange ⊔
      (embedTwistRational (Fq := Fq) p n).fieldRange
  exact (le_sup_left : (embedK (Fq := Fq) K).fieldRange ≤
    (embedK (Fq := Fq) K).fieldRange ⊔
      (embedTwistRational (Fq := Fq) p n).fieldRange)
    (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

theorem embedTwistRational_mem_twistCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (y : twistRational (Fq := Fq) p n) :
    embedTwistRational (Fq := Fq) p n y ∈ twistCompositum (Fq := Fq) p n K := by
  change embedTwistRational (Fq := Fq) p n y ∈
    (embedK (Fq := Fq) K).fieldRange ⊔
      (embedTwistRational (Fq := Fq) p n).fieldRange
  exact (le_sup_right : (embedTwistRational (Fq := Fq) p n).fieldRange ≤
    (embedK (Fq := Fq) K).fieldRange ⊔
      (embedTwistRational (Fq := Fq) p n).fieldRange)
    (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)

/-- The compositum `L = K · D(theta)` is finite over `Fq(theta)`. -/
instance twistCompositum_finiteDimensional (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    FiniteDimensional (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) := by
  have hK : FiniteDimensional (RatFunc Fq) (embedK (Fq := Fq) K).fieldRange :=
    (AlgHom.equivFieldRange (embedK (Fq := Fq) K)).toLinearEquiv.finiteDimensional
  have hDθ : FiniteDimensional (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
    finiteDimensional_twistRational (Fq := Fq) p n
  have hD : FiniteDimensional (RatFunc Fq)
      (embedTwistRational (Fq := Fq) p n).fieldRange :=
    (AlgHom.equivFieldRange (embedTwistRational (Fq := Fq) p n)).toLinearEquiv.finiteDimensional
  exact IntermediateField.finiteDimensional_sup _ _

theorem twistCompositum_le_iff (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    {E : IntermediateField (RatFunc Fq) (commonAlgebraicClosure Fq)} :
    twistCompositum (Fq := Fq) p n K ≤ E ↔
      (∀ x : K, embedK (Fq := Fq) K x ∈ E) ∧
        (∀ y : twistRational (Fq := Fq) p n,
          embedTwistRational (Fq := Fq) p n y ∈ E) := by
  constructor
  · intro h
    exact ⟨fun x => h (embedK_mem_twistCompositum (Fq := Fq) p n K x),
      fun y => h (embedTwistRational_mem_twistCompositum (Fq := Fq) p n K y)⟩
  · rintro ⟨hK, hD⟩
    refine sup_le ?_ ?_
    · rintro x ⟨a, rfl⟩
      exact hK a
    · rintro y ⟨b, rfl⟩
      exact hD b

/-- Restriction of the `K`-embedding to the compositum `L = K · D(theta)`. -/
noncomputable def embedKToCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    K →ₐ[RatFunc Fq] twistCompositum (Fq := Fq) p n K :=
  (embedK (Fq := Fq) K).codRestrict _
    (embedK_mem_twistCompositum (Fq := Fq) p n K)

theorem embedKToCompositum_injective (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    Function.Injective (embedKToCompositum (Fq := Fq) p n K) := by
  intro x y hxy
  apply embedK_injective (Fq := Fq) K
  exact congrArg Subtype.val hxy

/-- Restriction of the `D(theta)`-embedding to the compositum `L = K · D(theta)`. -/
noncomputable def embedTwistRationalToCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    twistRational (Fq := Fq) p n →
      twistCompositum (Fq := Fq) p n K :=
  (embedTwistRational (Fq := Fq) p n).codRestrict _
    (embedTwistRational_mem_twistCompositum (Fq := Fq) p n K)

theorem embedTwistRationalToCompositum_injective (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    Function.Injective (embedTwistRationalToCompositum (Fq := Fq) p n K) := by
  intro x y hxy
  apply embedTwistRational_injective (Fq := Fq) p n
  exact congrArg Subtype.val hxy

omit [Fintype Fq] in
/-- A positive compatible degree `a` gives a nonzero twist degree `a * orderOf σ`. -/
theorem neZero_mul_orderOf {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a) :
    NeZero (a * orderOf σ) :=
  ⟨Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt (orderOf_pos σ))⟩

/-- **T02a-1a.** A positive compatible twist degree gives one algebraic closure of
`Fq(theta)` carrying embeddings of `K` and `D(theta)` for `D = F_{q^(a * order σ)}`, and the
full constant field of `K` has degree dividing `a * order σ`. -/
theorem exists_common_algebraicClosure (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ (ιK : K →ₐ[RatFunc Fq] commonAlgebraicClosure Fq)
      (ιD : RatFunc (twistConstants (Fq := Fq) p (a * orderOf σ)) →ₐ[RatFunc Fq]
        commonAlgebraicClosure Fq),
      Function.Injective ιK ∧ Function.Injective ιD ∧
        Module.finrank Fq (algebraicClosure Fq K) ∣ a * orderOf σ := by
  have : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  exact ⟨embedK (Fq := Fq) (K := K),
    embedTwistRational (Fq := Fq) p (a * orderOf σ),
    embedK_injective (Fq := Fq) K,
    embedTwistRational_injective (Fq := Fq) p (a * orderOf σ),
    finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat⟩


/-- The constants of the rational function field `D(theta)` over `Fq` are exactly the
embedded constants of `D = F_{q^n}`. -/
theorem isAlgebraic_twistRational_iff (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (x : twistRational (Fq := Fq) p n) :
    IsAlgebraic Fq x ↔ ∃ d : twistConstants (Fq := Fq) p n,
      algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n) d = x := by
  constructor
  · intro hx
    have hD : IsAlgebraic (twistConstants (Fq := Fq) p n) x :=
      hx.tower_top (twistConstants (Fq := Fq) p n)
    have hmem : x ∈ algebraicClosure (twistConstants (Fq := Fq) p n)
        (twistRational (Fq := Fq) p n) := mem_algebraicClosure_iff.mpr hD
    rw [TauCeti.algebraicClosure_ratFunc, IntermediateField.mem_bot] at hmem
    exact hmem
  · rintro ⟨d, rfl⟩
    have : Algebra.IsAlgebraic Fq (twistConstants (Fq := Fq) p n) :=
      Algebra.IsAlgebraic.of_finite _ _
    exact IsAlgebraic.algebraMap (Algebra.IsAlgebraic.isAlgebraic d)

theorem ratFunc_eq_adjoin_constants (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] :
    IntermediateField.adjoin (RatFunc Fq)
      (Set.range (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n))) = ⊤ := by
  let D := twistConstants (Fq := Fq) p n
  let E := IntermediateField.adjoin (RatFunc Fq)
    (Set.range (algebraMap D (twistRational (Fq := Fq) p n)))
  have hC : ∀ d : D, algebraMap D (twistRational (Fq := Fq) p n) d ∈ E := fun d =>
    IntermediateField.subset_adjoin _ _ ⟨d, rfl⟩
  have hX : algebraMap (Polynomial D) (twistRational (Fq := Fq) p n) (X : Polynomial D) ∈ E := by
    have h1 : algebraMap (Polynomial D) (twistRational (Fq := Fq) p n) (X : Polynomial D) =
        RatFunc.X := RatFunc.algebraMap_X
    have h2 : algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n)
        (algebraMap (Polynomial Fq) (RatFunc Fq) (X : Polynomial Fq)) = RatFunc.X := by
      rw [RatFunc.algebraMap_X, twistRational_algebraMap_eq_mapRat (Fq := Fq) p n]
      rw [← RatFunc.algebraMap_X (K := Fq)]
      rw [ratFuncMapTwist_algebraMap_poly (Fq := Fq) p n (X : Polynomial Fq)]
      simp
    rw [h1, ← h2]
    exact E.algebraMap_mem _
  have hpoly (q : Polynomial D) :
      algebraMap (Polynomial D) (twistRational (Fq := Fq) p n) q ∈ E := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add] using E.add_mem ha hb
    | monomial k d =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hCd : algebraMap (Polynomial D) (twistRational (Fq := Fq) p n) (Polynomial.C d) =
          algebraMap D (twistRational (Fq := Fq) p n) d := by
        exact RatFunc.algebraMap_C d
      rw [hCd]
      exact E.mul_mem (hC d) (E.pow_mem hX k)
  rw [eq_top_iff]
  intro x _
  induction x using RatFunc.induction_on with
  | f p q hq => exact E.div_mem (hpoly p) (hpoly q)

theorem fieldRange_embedTwistRational_eq_adjoin (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] :
    (embedTwistRational (Fq := Fq) p n).fieldRange =
      IntermediateField.adjoin (RatFunc Fq)
        (Set.range (fun d : twistConstants (Fq := Fq) p n =>
          embedTwistRational (Fq := Fq) p n
            (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n) d))) := by
  let D := twistConstants (Fq := Fq) p n
  rw [AlgHom.fieldRange_eq_map]
  have htop : (⊤ : IntermediateField (RatFunc Fq) (twistRational (Fq := Fq) p n)) =
      IntermediateField.adjoin (RatFunc Fq)
        (Set.range (algebraMap D (RatFunc D))) :=
    (ratFunc_eq_adjoin_constants (Fq := Fq) p n).symm
  rw [htop, IntermediateField.adjoin_map]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨d, rfl⟩ := hx
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨algebraMap D (RatFunc D) d, ⟨d, rfl⟩, rfl⟩

theorem twistCompositum_eq_adjoin_constants (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    twistCompositum (Fq := Fq) p n K =
      (IntermediateField.adjoin (embedK (Fq := Fq) K).fieldRange
        (Set.range (fun d : twistConstants (Fq := Fq) p n =>
          embedTwistRational (Fq := Fq) p n
            (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n) d)))).restrictScalars (RatFunc Fq) := by
  rw [IntermediateField.restrictScalars_adjoin_eq_sup]
  unfold twistCompositum
  rw [fieldRange_embedTwistRational_eq_adjoin]
theorem constants_range_subset_embedTwistConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [Algebra Fq K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (hdeg : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    Set.range (fun y : algebraicClosure Fq K => embedK (Fq := Fq) K (y : K)) ⊆
      Set.range (fun d : twistConstants (Fq := Fq) p n =>
        embedTwistRational (Fq := Fq) p n
          (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n) d)) := by
  classical
  let D := twistConstants (Fq := Fq) p n
  have : Fintype D := Fintype.ofFinite D
  let Q := Fintype.card Fq ^ n
  have hQ : 1 < Q := Nat.one_lt_pow (NeZero.ne n) Fintype.one_lt_card
  let f : Polynomial (commonAlgebraicClosure Fq) := X ^ Q - X
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero hQ
  let S : Set (commonAlgebraicClosure Fq) :=
    Set.range (fun d : D => embedTwistRational (Fq := Fq) p n
      (algebraMap D (twistRational (Fq := Fq) p n) d))
  have hS_root : S ⊆ f.rootSet (commonAlgebraicClosure Fq) := by
    rintro z ⟨d, rfl⟩
    rw [mem_rootSet_of_ne hf]
    simp only [f, map_sub, map_pow, aeval_X]
    change (embedTwistRational (Fq := Fq) p n
        (algebraMap D (twistRational (Fq := Fq) p n) d)) ^ Q -
      embedTwistRational (Fq := Fq) p n
        (algebraMap D (twistRational (Fq := Fq) p n) d) = 0
    have hd : (algebraMap D (twistRational (Fq := Fq) p n) d) ^ Q =
        algebraMap D (twistRational (Fq := Fq) p n) d := by
      have hcard : Nat.card D = Q := card_twistConstants (Fq := Fq) p n
      have hpowD : d ^ Nat.card D = d := by
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card d
      rw [← hcard, ← map_pow, hpowD]
    have hdΩ : (embedTwistRational (Fq := Fq) p n
        (algebraMap D (twistRational (Fq := Fq) p n) d)) ^ Q =
        embedTwistRational (Fq := Fq) p n
        (algebraMap D (twistRational (Fq := Fq) p n) d) := by
      rw [← map_pow, hd]
    rw [hdΩ, sub_self]
  have hS_card : S.ncard = Q := by
    have hinj : Function.Injective (fun d : D => embedTwistRational (Fq := Fq) p n
        (algebraMap D (twistRational (Fq := Fq) p n) d)) := by
      intro a b h
      apply (algebraMap D (twistRational (Fq := Fq) p n)).injective
      apply embedTwistRational_injective (Fq := Fq) p n
      exact h
    rw [Set.ncard_range_of_injective hinj]
    exact card_twistConstants (Fq := Fq) p n
  have hroot_le : (f.rootSet (commonAlgebraicClosure Fq)).ncard ≤ Q := by
    have hdegf : f.natDegree = Q := by
      simpa [f] using (natDegree_X_pow_sub_X (R := commonAlgebraicClosure Fq) hQ)
    exact (Polynomial.ncard_rootSet_le f (commonAlgebraicClosure Fq)).trans_eq hdegf
  have hroot_eq : f.rootSet (commonAlgebraicClosure Fq) = S := by
    apply (Set.eq_of_subset_of_ncard_le hS_root ?_).symm
    calc (f.rootSet (commonAlgebraicClosure Fq)).ncard ≤ Q := hroot_le
      _ = S.ncard := hS_card.symm
  intro z hz
  obtain ⟨y, rfl⟩ := hz
  change embedK (Fq := Fq) K (y : K) ∈ S
  rw [← hroot_eq, mem_rootSet_of_ne hf]
  simp only [f, map_sub, map_pow, aeval_X]
  change (embedK (Fq := Fq) K (y : K)) ^ Q - embedK (Fq := Fq) K (y : K) = 0
  have : Finite (algebraicClosure Fq K) := finite_constantField (Fq := Fq) (K := K)
  have : Fintype (algebraicClosure Fq K) := Fintype.ofFinite _
  have hdivC : (minpoly Fq (y : algebraicClosure Fq K)).natDegree ∣ Module.finrank Fq (algebraicClosure Fq K) :=
    minpoly_natDegree_dvd_finrank Fq (algebraicClosure Fq K) y
  have hdiv : (minpoly Fq (y : algebraicClosure Fq K)).natDegree ∣ n := hdivC.trans hdeg
  obtain ⟨k, hk⟩ := hdiv
  have hpowC : y ^ (Fintype.card Fq ^ (minpoly Fq (y : algebraicClosure Fq K)).natDegree) = y :=
    pow_card_pow_minpoly_natDegree Fq (algebraicClosure Fq K) y
  have hiter : ∀ m : ℕ,
      y ^ (Fintype.card Fq ^ ((minpoly Fq (y : algebraicClosure Fq K)).natDegree * m)) = y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc y ^ (Fintype.card Fq ^ ((minpoly Fq (y : algebraicClosure Fq K)).natDegree * (m + 1)))
          = y ^ (Fintype.card Fq ^ ((minpoly Fq (y : algebraicClosure Fq K)).natDegree * m) *
              Fintype.card Fq ^ (minpoly Fq (y : algebraicClosure Fq K)).natDegree) := by
              rw [Nat.mul_succ, pow_add]
        _ = (y ^ (Fintype.card Fq ^ ((minpoly Fq (y : algebraicClosure Fq K)).natDegree * m))) ^
              (Fintype.card Fq ^ (minpoly Fq (y : algebraicClosure Fq K)).natDegree) := by
              rw [pow_mul]
        _ = y := by rw [ih, hpowC]
  have hpowC' : y ^ (Fintype.card Fq ^ n) = y := by
    rw [hk]
    exact hiter k
  have hpowK : (y : K) ^ (Fintype.card Fq ^ n) = (y : K) := by
    have := congrArg (fun x : algebraicClosure Fq K => (x : K)) hpowC'
    simpa using this
  rw [show embedK (Fq := Fq) K (y : K) ^ Q =
      embedK (Fq := Fq) K ((y : K) ^ (Fintype.card Fq ^ n)) by
    rw [map_pow]]
  rw [hpowK, sub_self]

omit [Fintype Fq] in
/-- If `K / Fq(theta)` is Galois, so is its image in the common algebraic closure. -/
theorem isGalois_embedK_fieldRange (K : Type*) [Field K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K] :
    IsGalois (RatFunc Fq) (embedK (Fq := Fq) K).fieldRange :=
  IsGalois.of_algEquiv (embedK (Fq := Fq) K).equivFieldRange


theorem isGalois_twistRational (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n] :
    IsGalois (RatFunc Fq) (twistRational (Fq := Fq) p n) := by
  let D := twistConstants (Fq := Fq) p n
  have : Fintype D := Fintype.ofFinite D
  let g : Polynomial Fq := X ^ Fintype.card D - X
  have hcardD : Fintype.card D = Fintype.card Fq ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact card_twistConstants (Fq := Fq) p n
  have hg_splits : Splits (g.map (algebraMap Fq (RatFunc D))) := by
    have hsub : IsSplittingField Fq D g := FiniteField.isSplittingField_sub D Fq
    exact hsub.splits.of_isScalarTower (RatFunc D)
  let f : Polynomial (RatFunc Fq) := X ^ Fintype.card Fq ^ n - X
  have hf_eq : f = g.map (algebraMap Fq (RatFunc Fq)) := by
    simp [f, g, hcardD]
  have hmap_eq : f.map (algebraMap (RatFunc Fq) (RatFunc D)) =
      g.map (algebraMap Fq (RatFunc D)) := by
    rw [hf_eq, Polynomial.map_map]
    congr 1
    exact (IsScalarTower.algebraMap_eq Fq (RatFunc Fq) (RatFunc D)).symm
  have hf_splits : Splits (f.map (algebraMap (RatFunc Fq) (RatFunc D))) := by
    rw [hmap_eq]; exact hg_splits
  -- separability
  have hf_sep : f.Separable := by
    have hqFq : (Fintype.card Fq : Fq) = 0 := FiniteField.cast_card_eq_zero Fq
    have hqR : (Fintype.card Fq : RatFunc Fq) = 0 := by
      rw [← map_natCast (algebraMap Fq (RatFunc Fq))]
      simp
    have hQ : ((Fintype.card Fq ^ n : ℕ) : RatFunc Fq) = 0 := by
      rw [Nat.cast_pow, hqR, zero_pow (NeZero.ne n)]
    rw [separable_def]
    simp only [f]
    rw [derivative_sub, derivative_X_pow, derivative_X, hQ]
    simp
    refine ⟨0, -1, ?_⟩
    simp
  -- root set
  have hroot_eq : f.rootSet (RatFunc D) =
      Set.range (algebraMap D (RatFunc D)) := by
    -- show range is subset rootSet and cardinal equality
    have hsub : Set.range (algebraMap D (RatFunc D)) ⊆ f.rootSet (RatFunc D) := by
      rintro _ ⟨d, rfl⟩
      rw [mem_rootSet_of_ne (by
        have hQ : 1 < Fintype.card Fq ^ n := Nat.one_lt_pow (NeZero.ne n) Fintype.one_lt_card
        exact X_pow_sub_X_ne_zero hQ)]
      simp only [f, map_sub, map_pow, aeval_X]
      have hd : (algebraMap D (RatFunc D) d) ^ (Fintype.card Fq ^ n) = algebraMap D (RatFunc D) d := by
        rw [← hcardD, ← map_pow]
        have := congrArg (algebraMap D (RatFunc D)) (FiniteField.pow_card d)
        simpa using this
      rw [hd, sub_self]
    have hcard_range : (Set.range (algebraMap D (RatFunc D))).ncard = Fintype.card D := by
      rw [Set.ncard_range_of_injective (algebraMap D (RatFunc D)).injective, Nat.card_eq_fintype_card]
    have hroot_le : (f.rootSet (RatFunc D)).ncard ≤ Fintype.card Fq ^ n := by
      have hdeg : f.natDegree = Fintype.card Fq ^ n := by
        have hQ : 1 < Fintype.card Fq ^ n := Nat.one_lt_pow (NeZero.ne n) Fintype.one_lt_card
        simpa [f] using (natDegree_X_pow_sub_X (R := RatFunc Fq) hQ)
      exact (Polynomial.ncard_rootSet_le f (RatFunc D)).trans_eq hdeg
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_range, hcardD]; exact hroot_le)).symm
  have hE : IntermediateField.adjoin (RatFunc Fq) (f.rootSet (RatFunc D)) = ⊤ := by
    rw [hroot_eq]
    exact ratFunc_eq_adjoin_constants (Fq := Fq) p n
  have hadj : Algebra.adjoin (RatFunc Fq) (f.rootSet (RatFunc D)) = ⊤ := by
    have : Algebra.IsAlgebraic (RatFunc Fq) (RatFunc D) :=
      ratFunc_twist_isAlgebraic (Fq := Fq) p n
    exact IntermediateField.adjoin_eq_top_iff.mp hE
  have : f.IsSplittingField (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
    { splits' := hf_splits, adjoin_rootSet' := hadj }
  exact IsGalois.of_separable_splitting_field hf_sep

theorem isGalois_twistCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] :
    IsGalois (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) := by
  unfold twistCompositum
  have hK : IsGalois (RatFunc Fq) (embedK (Fq := Fq) K).fieldRange :=
    isGalois_embedK_fieldRange (Fq := Fq) K
  have hD : IsGalois (RatFunc Fq) (embedTwistRational (Fq := Fq) p n).fieldRange := by
    let : IsGalois (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
      isGalois_twistRational (Fq := Fq) p n
    exact IsGalois.of_algEquiv (embedTwistRational (Fq := Fq) p n).equivFieldRange
  exact ⟨⟩

theorem exists_galois_extension_restricting (p : ℕ) [Fact p.Prime] [CharP Fq p] (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (σ : K ≃ₐ[RatFunc Fq] K) :
    ∃ τ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq] twistCompositum (Fq := Fq) p n K,
      ∀ x : K, τ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x) := by
  let F := RatFunc Fq
  let L := twistCompositum (Fq := Fq) p n K
  let f : K →ₐ[F] L := embedKToCompositum (Fq := Fq) p n K
  let K_L : IntermediateField F L := f.fieldRange
  let e : K ≃ₐ[F] K_L := f.equivFieldRange
  have : IsGalois F L := isGalois_twistCompositum (Fq := Fq) p n K
  have : IsGalois F K_L := IsGalois.of_algEquiv e
  let χ : K_L ≃ₐ[F] K_L := e.symm.trans (σ.trans e)
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K_L) (E := L) χ
  refine ⟨τ, fun x => ?_⟩
  have hx := congrArg (fun φ : K_L ≃ₐ[F] K_L => (φ (e x) : L)) hτ
  have hcoe : (e x : L) = f x := AlgHom.equivFieldRange_apply_coe f x
  have hleft : ((AlgEquiv.restrictNormalHom K_L τ (e x) : K_L) : L) = τ (f x) := by
    simpa [hcoe] using (AlgEquiv.restrictNormalHom_apply K_L τ (e x))
  have hright : (χ (e x) : L) = f (σ x) := by
    have hχ : χ (e x) = e (σ x) := by
      simp [χ, e, AlgEquiv.trans_apply]
    rw [hχ]
    exact AlgHom.equivFieldRange_apply_coe f (σ x)
  calc τ (embedKToCompositum (Fq := Fq) p n K x)
      = τ (f x) := rfl
    _ = ((AlgEquiv.restrictNormalHom K_L τ (e x) : K_L) : L) := hleft.symm
    _ = (χ (e x) : L) := hx
    _ = f (σ x) := hright
    _ = embedKToCompositum (Fq := Fq) p n K (σ x) := rfl
end CarlitzAxSchanuel.Chebotarev
