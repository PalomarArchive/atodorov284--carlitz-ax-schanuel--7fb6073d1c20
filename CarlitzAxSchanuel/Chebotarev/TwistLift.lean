module

public import CarlitzAxSchanuel.Chebotarev.Compositum
public import CarlitzAxSchanuel.Chebotarev.TwistFullConstants
public import CarlitzAxSchanuel.Chebotarev.TwistIntersection
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

set_option linter.style.haveILetI false

/-! # Lifting the compatible Frobenius automorphism to the twist compositum (T02b-1b)

The constant field `D = F_{q^n}` carries the `a`-th iterate of the arithmetic Frobenius
`x ↦ x ^ (q ^ a)`. It extends coefficientwise to `D(θ) = RatFunc D`. We define this
automorphism and, conditionally on the intersection statement `K ⊓ D(θ) = C(θ)` (T02a-2a),
lift it together with `σ` on `K` to an automorphism `Δ` of `L = K · D(θ)`.
-/

open scoped Classical

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The arithmetic `q ^ a`-Frobenius automorphism of the twist constant field `D = F_{q^n}`
over `Fq`. -/
noncomputable def twistFrobeniusConstants (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    twistConstants (Fq := Fq) p n ≃ₐ[Fq] twistConstants (Fq := Fq) p n :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic Fq (twistConstants (Fq := Fq) p n)) ^ a

theorem twistFrobeniusConstants_apply (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) (x : twistConstants (Fq := Fq) p n) :
    twistFrobeniusConstants (Fq := Fq) p n a x = x ^ (Fintype.card Fq ^ a) := by
  unfold twistFrobeniusConstants
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- The polynomial ring equivalence induced by the `q ^ a`-Frobenius on `D`. -/
noncomputable def twistFrobeniusPolyEquiv (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    Polynomial (twistConstants (Fq := Fq) p n) ≃+*
      Polynomial (twistConstants (Fq := Fq) p n) :=
  Polynomial.mapEquiv (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv

theorem twistFrobeniusPolyEquiv_apply (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) (q : Polynomial (twistConstants (Fq := Fq) p n)) :
    twistFrobeniusPolyEquiv (Fq := Fq) p n a q =
      q.map (twistFrobeniusConstants (Fq := Fq) p n a).toRingHom := by
  simp [twistFrobeniusPolyEquiv]

theorem twistFrobeniusPolyEquiv_map_algebraMap (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) (q : Polynomial Fq) :
    twistFrobeniusPolyEquiv (Fq := Fq) p n a
        (q.map (algebraMap Fq (twistConstants (Fq := Fq) p n))) =
      q.map (algebraMap Fq (twistConstants (Fq := Fq) p n)) := by
  ext i
  rw [twistFrobeniusPolyEquiv_apply]
  simp only [Polynomial.coeff_map]
  exact (twistFrobeniusConstants (Fq := Fq) p n a).commutes (q.coeff i)

theorem nonzeroDivisors_le_comap_mapEquiv {D : Type*} [Field D]
    (e : D ≃+* D) :
    nonZeroDivisors D[X] ≤ Submonoid.comap (Polynomial.mapEquiv e).toRingHom
      (nonZeroDivisors D[X]) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.mapEquiv e).injective

/-- Coefficientwise extension of the `q ^ a`-Frobenius to `D(θ) = RatFunc D`, as a ring
homomorphism. -/
noncomputable def twistFrobeniusRatFuncHom (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    twistRational (Fq := Fq) p n →+* twistRational (Fq := Fq) p n :=
  RatFunc.mapRingHom (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom
    (nonzeroDivisors_le_comap_mapEquiv
      (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)

/-- Coefficientwise extension of the inverse Frobenius to `D(θ)`. -/
noncomputable def twistFrobeniusRatFuncInvHom (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    twistRational (Fq := Fq) p n →+* twistRational (Fq := Fq) p n :=
  RatFunc.mapRingHom (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm.toRingHom
    (nonzeroDivisors_le_comap_mapEquiv
      (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv.symm)

theorem twistFrobeniusRatFuncHom_comp_inv (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    (twistFrobeniusRatFuncInvHom (Fq := Fq) p n a).comp
        (twistFrobeniusRatFuncHom (Fq := Fq) p n a) =
      RingHom.id (twistRational (Fq := Fq) p n) := by
  apply RingHom.ext
  intro x
  induction x using RatFunc.induction_on with
  | _ u v hv =>
    change twistFrobeniusRatFuncInvHom (Fq := Fq) p n a
        (twistFrobeniusRatFuncHom (Fq := Fq) p n a
          (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
            (RatFunc (twistConstants (Fq := Fq) p n)) u /
          algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
            (RatFunc (twistConstants (Fq := Fq) p n)) v)) = _
    rw [show (twistFrobeniusRatFuncHom (Fq := Fq) p n a :
        twistRational (Fq := Fq) p n → twistRational (Fq := Fq) p n) =
        ⇑(RatFunc.map (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom
          (nonzeroDivisors_le_comap_mapEquiv
            (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)) from
      RatFunc.coe_mapRingHom_eq_coe_map _ _]
    rw [show (twistFrobeniusRatFuncInvHom (Fq := Fq) p n a :
        twistRational (Fq := Fq) p n → twistRational (Fq := Fq) p n) =
        ⇑(RatFunc.map (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm.toRingHom
          (nonzeroDivisors_le_comap_mapEquiv
            (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv.symm)) from
      RatFunc.coe_mapRingHom_eq_coe_map _ _]
    rw [RatFunc.map_apply_div (φ := (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom)
        (hφ := nonzeroDivisors_le_comap_mapEquiv
          (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)]
    rw [RatFunc.map_apply_div (φ := (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm.toRingHom)
        (hφ := nonzeroDivisors_le_comap_mapEquiv
          (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv.symm)]
    have hu : (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a) u) = u :=
      (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm_apply_apply u
    have hv : (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a) v) = v :=
      (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm_apply_apply v
    change (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm
          ((twistFrobeniusPolyEquiv (Fq := Fq) p n a) u))) /
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm
          ((twistFrobeniusPolyEquiv (Fq := Fq) p n a) v)) =
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) u /
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) v
    rw [hu, hv]

theorem twistFrobeniusRatFuncHom_inv_comp (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    (twistFrobeniusRatFuncHom (Fq := Fq) p n a).comp
        (twistFrobeniusRatFuncInvHom (Fq := Fq) p n a) =
      RingHom.id (twistRational (Fq := Fq) p n) := by
  apply RingHom.ext
  intro x
  induction x using RatFunc.induction_on with
  | _ u v hv =>
    change twistFrobeniusRatFuncHom (Fq := Fq) p n a
        (twistFrobeniusRatFuncInvHom (Fq := Fq) p n a
          (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
            (RatFunc (twistConstants (Fq := Fq) p n)) u /
          algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
            (RatFunc (twistConstants (Fq := Fq) p n)) v)) = _
    rw [show (twistFrobeniusRatFuncInvHom (Fq := Fq) p n a :
        twistRational (Fq := Fq) p n → twistRational (Fq := Fq) p n) =
        ⇑(RatFunc.map (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm.toRingHom
          (nonzeroDivisors_le_comap_mapEquiv
            (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv.symm)) from
      RatFunc.coe_mapRingHom_eq_coe_map _ _]
    rw [show (twistFrobeniusRatFuncHom (Fq := Fq) p n a :
        twistRational (Fq := Fq) p n → twistRational (Fq := Fq) p n) =
        ⇑(RatFunc.map (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom
          (nonzeroDivisors_le_comap_mapEquiv
            (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)) from
      RatFunc.coe_mapRingHom_eq_coe_map _ _]
    rw [RatFunc.map_apply_div (φ := (twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm.toRingHom)
        (hφ := nonzeroDivisors_le_comap_mapEquiv
          (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv.symm)]
    rw [RatFunc.map_apply_div (φ := (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom)
        (hφ := nonzeroDivisors_le_comap_mapEquiv
          (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)]
    have hu : (twistFrobeniusPolyEquiv (Fq := Fq) p n a)
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm u) = u :=
      (twistFrobeniusPolyEquiv (Fq := Fq) p n a).apply_symm_apply u
    have hv : (twistFrobeniusPolyEquiv (Fq := Fq) p n a)
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm v) = v :=
      (twistFrobeniusPolyEquiv (Fq := Fq) p n a).apply_symm_apply v
    change (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a)
          ((twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm u))) /
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        ((twistFrobeniusPolyEquiv (Fq := Fq) p n a)
          ((twistFrobeniusPolyEquiv (Fq := Fq) p n a).symm v)) =
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) u /
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) v
    rw [hu, hv]

/-- Coefficientwise extension of the `q ^ a`-Frobenius to `D(θ) = RatFunc D`, as a ring
equivalence. -/
noncomputable def twistFrobeniusRatFuncRingEquiv (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    twistRational (Fq := Fq) p n ≃+* twistRational (Fq := Fq) p n :=
  { toFun := twistFrobeniusRatFuncHom (Fq := Fq) p n a
    invFun := twistFrobeniusRatFuncInvHom (Fq := Fq) p n a
    left_inv := fun x => by
      have := congrArg (fun h : twistRational p n →+* twistRational p n => h x)
        (twistFrobeniusRatFuncHom_comp_inv (Fq := Fq) p n a)
      simpa using this
    right_inv := fun x => by
      have := congrArg (fun h : twistRational p n →+* twistRational p n => h x)
        (twistFrobeniusRatFuncHom_inv_comp (Fq := Fq) p n a)
      simpa using this
    map_mul' := (twistFrobeniusRatFuncHom (Fq := Fq) p n a).map_mul
    map_add' := (twistFrobeniusRatFuncHom (Fq := Fq) p n a).map_add }

theorem twistFrobeniusRatFuncHom_algebraMap_poly (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) (r : Polynomial (twistConstants (Fq := Fq) p n)) :
    twistFrobeniusRatFuncHom (Fq := Fq) p n a
        (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
          (RatFunc (twistConstants (Fq := Fq) p n)) r) =
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        (twistFrobeniusPolyEquiv (Fq := Fq) p n a r) := by
  rw [show (twistFrobeniusRatFuncHom (Fq := Fq) p n a :
      twistRational (Fq := Fq) p n → twistRational (Fq := Fq) p n) =
      ⇑(RatFunc.map (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom
        (nonzeroDivisors_le_comap_mapEquiv
          (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)) from
    RatFunc.coe_mapRingHom_eq_coe_map _ _]
  rw [show algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) r =
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) r /
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n)) 1 by simp]
  rw [RatFunc.map_apply_div (φ := (twistFrobeniusPolyEquiv (Fq := Fq) p n a).toRingHom)
      (hφ := nonzeroDivisors_le_comap_mapEquiv
        (twistFrobeniusConstants (Fq := Fq) p n a).toRingEquiv)]
  simp [twistFrobeniusPolyEquiv]

theorem twistFrobeniusRatFuncRingEquiv_algebraMap (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) (x : RatFunc Fq) :
    twistFrobeniusRatFuncRingEquiv (Fq := Fq) p n a
        (algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n) x) =
      algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n) x := by
  let f : RatFunc Fq →+* twistRational (Fq := Fq) p n :=
    (twistFrobeniusRatFuncRingEquiv (Fq := Fq) p n a).toRingHom.comp
      (algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n))
  let g : RatFunc Fq →+* twistRational (Fq := Fq) p n :=
    algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n)
  have hfg : f = g := by
    apply IsFractionRing.ringHom_ext (A := Fq[X])
    intro q
    change twistFrobeniusRatFuncRingEquiv (Fq := Fq) p n a
        (algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n)
          (algebraMap Fq[X] (RatFunc Fq) q)) =
      algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n)
        (algebraMap Fq[X] (RatFunc Fq) q)
    have hL : algebraMap (RatFunc Fq) (twistRational (Fq := Fq) p n)
          (algebraMap Fq[X] (RatFunc Fq) q) =
        algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
          (RatFunc (twistConstants (Fq := Fq) p n))
          (q.map (algebraMap Fq (twistConstants (Fq := Fq) p n))) := by
      rw [twistRational_algebraMap_eq_mapRat (Fq := Fq) p n]
      rw [ratFuncMapTwist_algebraMap_poly (Fq := Fq) p n q]
      rfl
    rw [hL]
    change twistFrobeniusRatFuncHom (Fq := Fq) p n a
        (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
          (RatFunc (twistConstants (Fq := Fq) p n))
          (q.map (algebraMap Fq (twistConstants (Fq := Fq) p n)))) =
      algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        (q.map (algebraMap Fq (twistConstants (Fq := Fq) p n)))
    rw [twistFrobeniusRatFuncHom_algebraMap_poly (Fq := Fq) p n a]
    rw [twistFrobeniusPolyEquiv_map_algebraMap (Fq := Fq) p n a q]
  exact congrFun (congrArg (fun h : RatFunc Fq →+* twistRational (Fq := Fq) p n =>
    (h : RatFunc Fq → twistRational (Fq := Fq) p n)) hfg) x

/-- Coefficientwise extension of the `q ^ a`-Frobenius to `D(θ) = RatFunc D`, as an
`Fq(θ)`-algebra automorphism. -/
noncomputable def twistFrobeniusRatFunc (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ) :
    twistRational (Fq := Fq) p n ≃ₐ[RatFunc Fq] twistRational (Fq := Fq) p n :=
  AlgEquiv.ofRingEquiv (f := twistFrobeniusRatFuncRingEquiv (Fq := Fq) p n a)
    (twistFrobeniusRatFuncRingEquiv_algebraMap (Fq := Fq) p n a)

theorem twistFrobeniusRatFunc_apply_algebraMap (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ)
    (d : twistConstants (Fq := Fq) p n) :
    twistFrobeniusRatFunc (Fq := Fq) p n a
        (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n) d) =
      algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)
        (twistFrobeniusConstants (Fq := Fq) p n a d) := by
  change twistFrobeniusRatFuncHom (Fq := Fq) p n a
      (algebraMap (Polynomial (twistConstants (Fq := Fq) p n))
        (RatFunc (twistConstants (Fq := Fq) p n))
        (Polynomial.C d)) = _
  rw [twistFrobeniusRatFuncHom_algebraMap_poly (Fq := Fq) p n a]
  have hC : twistFrobeniusPolyEquiv (Fq := Fq) p n a (Polynomial.C d) =
      Polynomial.C (twistFrobeniusConstants (Fq := Fq) p n a d) := by
    rw [twistFrobeniusPolyEquiv_apply]
    simp
  rw [hC]
  exact RatFunc.algebraMap_C (twistFrobeniusConstants (Fq := Fq) p n a d)

/-- A Galois automorphism of a finite Galois extension `E / k` extends to a compositum `L / k`
that is Galois over `k`, provided `E` embeds in `L` over `k`. -/
theorem exists_lift_algEquiv_of_fieldRange {k L E : Type*} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra k E] [IsGalois k E] [IsGalois k L]
    (f : E →ₐ[k] L) (φ : E ≃ₐ[k] E) :
    ∃ τ : L ≃ₐ[k] L, ∀ y : E, τ (f y) = f (φ y) := by
  let E_L : IntermediateField k L := f.fieldRange
  let e : E ≃ₐ[k] E_L := f.equivFieldRange
  have : IsGalois k E_L := IsGalois.of_algEquiv e
  let χ : E_L ≃ₐ[k] E_L := e.symm.trans (φ.trans e)
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := E_L) (E := L) χ
  refine ⟨τ, fun y => ?_⟩
  have hy := congrArg (fun ψ : E_L ≃ₐ[k] E_L => (ψ (e y) : L)) hτ
  have hcoe : (e y : L) = f y := AlgHom.equivFieldRange_apply_coe f y
  have hleft : ((AlgEquiv.restrictNormalHom E_L τ (e y) : E_L) : L) = τ (f y) := by
    simpa [hcoe] using (AlgEquiv.restrictNormalHom_apply E_L τ (e y))
  have hright : (χ (e y) : L) = f (φ y) := by
    have hχ : χ (e y) = e (φ y) := by
      simp [χ, e, AlgEquiv.trans_apply]
    rw [hχ]
    exact AlgHom.equivFieldRange_apply_coe f (φ y)
  calc τ (f y)
      = ((AlgEquiv.restrictNormalHom E_L τ (e y) : E_L) : L) := hleft.symm
    _ = (χ (e y) : L) := hy
    _ = f (φ y) := hright

/-- **Lift of the compatible Frobenius to the twist compositum.** If `K / Fq(θ)` is finite
Galois and `n = a * order σ` (or any positive `n`), the `q ^ a`-Frobenius automorphism of
`D(θ) = F_{q^n}(θ)` extends to an automorphism of `L = K · D(θ)` over `Fq(θ)`. -/
theorem exists_twistFrobenius_lift (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ)
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] :
    ∃ τ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p n K,
      ∀ y : twistRational (Fq := Fq) p n,
        τ (twistRationalToCompositumAlgHom (Fq := Fq) p n K y) =
          twistRationalToCompositumAlgHom (Fq := Fq) p n K
            (twistFrobeniusRatFunc (Fq := Fq) p n a y) := by
  haveI : IsGalois (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
    isGalois_twistRational (Fq := Fq) p n
  haveI : IsGalois (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
    isGalois_twistCompositum (Fq := Fq) p n K
  exact exists_lift_algEquiv_of_fieldRange
    (twistRationalToCompositumAlgHom (Fq := Fq) p n K)
    (twistFrobeniusRatFunc (Fq := Fq) p n a)

/-- The image of `K` inside the twist compositum `L = K · D(θ)`. -/
noncomputable def twistKField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
  (embedKToCompositum (Fq := Fq) p n K).fieldRange

/-- The image of `D(θ)` inside the twist compositum `L = K · D(θ)`. -/
noncomputable def twistDThetaField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
  (twistRationalToCompositumAlgHom (Fq := Fq) p n K).fieldRange

/-- The image of `C(θ)` inside the twist compositum `L = K · D(θ)`. -/
noncomputable def twistConstantThetaField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField (RatFunc Fq) (twistCompositum (Fq := Fq) p n K) :=
  (constantThetaField (Fq := Fq) K).map (embedKToCompositum (Fq := Fq) p n K)

theorem val_comp_embedKToCompositum (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    (IntermediateField.val (twistCompositum (Fq := Fq) p n K)).comp
        (embedKToCompositum (Fq := Fq) p n K) =
      embedK (Fq := Fq) K := by
  ext x
  exact val_embedKToCompositum (Fq := Fq) p n K x

theorem val_comp_twistRationalToCompositumAlgHom (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    (IntermediateField.val (twistCompositum (Fq := Fq) p n K)).comp
        (twistRationalToCompositumAlgHom (Fq := Fq) p n K) =
      embedTwistRational (Fq := Fq) p n := by
  ext y
  rfl

theorem map_val_twistKField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField.map (IntermediateField.val (twistCompositum (Fq := Fq) p n K))
        (twistKField (Fq := Fq) p n K) =
      (embedK (Fq := Fq) K).fieldRange := by
  rw [twistKField, AlgHom.map_fieldRange, val_comp_embedKToCompositum]

theorem map_val_twistDThetaField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField.map (IntermediateField.val (twistCompositum (Fq := Fq) p n K))
        (twistDThetaField (Fq := Fq) p n K) =
      (embedTwistRational (Fq := Fq) p n).fieldRange := by
  rw [twistDThetaField, AlgHom.map_fieldRange, val_comp_twistRationalToCompositumAlgHom]

theorem map_val_twistConstantThetaField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] :
    IntermediateField.map (IntermediateField.val (twistCompositum (Fq := Fq) p n K))
        (twistConstantThetaField (Fq := Fq) p n K) =
      (constantThetaField (Fq := Fq) K).map (embedK (Fq := Fq) K) := by
  rw [twistConstantThetaField, IntermediateField.map_map, val_comp_embedKToCompositum]

/-- **T02a-2a inside the twist compositum**: the images of `K` and `D(θ)` meet in the image of
`C(θ)`. -/
theorem twistKField_inf_twistDThetaField (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    twistKField (Fq := Fq) p n K ⊓ twistDThetaField (Fq := Fq) p n K =
      twistConstantThetaField (Fq := Fq) p n K := by
  have hΩ := fieldRange_inter_twistRational_eq_constantTheta (Fq := Fq) p n K hdiv
  have hmap : IntermediateField.map (IntermediateField.val (twistCompositum (Fq := Fq) p n K))
      (twistKField (Fq := Fq) p n K ⊓ twistDThetaField (Fq := Fq) p n K) =
      IntermediateField.map (IntermediateField.val (twistCompositum (Fq := Fq) p n K))
        (twistConstantThetaField (Fq := Fq) p n K) := by
    rw [IntermediateField.map_inf, map_val_twistKField, map_val_twistDThetaField, hΩ,
      map_val_twistConstantThetaField]
  exact IntermediateField.map_injective (IntermediateField.val _) hmap

/-- View an intermediate field `A` over a larger base `F0 ≤ A` as an intermediate field of the
same ambient field over `F0`. -/
noncomputable def restrictBase {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A F0 : IntermediateField k L) (h : F0 ≤ A) : IntermediateField F0 L :=
  A.toSubfield.toIntermediateField fun x => h x.2

@[simp]
theorem mem_restrictBase {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A F0 : IntermediateField k L) (h : F0 ≤ A) {x : L} :
    x ∈ restrictBase A F0 h ↔ x ∈ A :=
  Iff.rfl

/-- The images of `K` and `D(θ)` inside `L` are linearly disjoint over the image of `C(θ)`;
equivalently their intersection over that base is trivial. -/
theorem twistKField_inf_twistDThetaField_over_constantThetaField
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    restrictBase (twistKField (Fq := Fq) p n K)
        (twistConstantThetaField (Fq := Fq) p n K)
        (by rw [← twistKField_inf_twistDThetaField (Fq := Fq) p n K hdiv]; exact inf_le_left) ⊓
      restrictBase (twistDThetaField (Fq := Fq) p n K)
        (twistConstantThetaField (Fq := Fq) p n K)
        (by rw [← twistKField_inf_twistDThetaField (Fq := Fq) p n K hdiv]; exact inf_le_right) =
      ⊥ := by
  let F0 := twistConstantThetaField (Fq := Fq) p n K
  let A := twistKField (Fq := Fq) p n K
  let B := twistDThetaField (Fq := Fq) p n K
  have hAB : A ⊓ B = F0 := twistKField_inf_twistDThetaField (Fq := Fq) p n K hdiv
  have hFA : F0 ≤ A := by rw [← hAB]; exact inf_le_left
  have hFB : F0 ≤ B := by rw [← hAB]; exact inf_le_right
  apply IntermediateField.ext
  intro x
  change (x ∈ restrictBase A F0 hFA ∧ x ∈ restrictBase B F0 hFB) ↔
    x ∈ (⊥ : IntermediateField F0 (twistCompositum (Fq := Fq) p n K))
  rw [mem_restrictBase, mem_restrictBase]
  rw [IntermediateField.mem_bot]
  constructor
  · rintro ⟨hxA, hxB⟩
    have hxF0 : x ∈ F0 := by
      rw [← hAB]
      exact ⟨hxA, hxB⟩
    refine ⟨⟨x, hxF0⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact ⟨hFA y.2, hFB y.2⟩

/-- On constants of `K`, the Frobenius automorphism of `D(θ)` agrees with the compatible
automorphism `σ` of `K`. -/
theorem twistFrobeniusRatFunc_apply_constantsToTwist
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n] (a : ℕ)
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (c : algebraicClosure Fq K) :
    twistFrobeniusRatFunc (Fq := Fq) p n a
        (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)
          (constantsToTwist (Fq := Fq) p n K hdiv c)) =
      algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)
        (constantsToTwist (Fq := Fq) p n K hdiv
          (c ^ (Fintype.card Fq ^ a))) := by
  rw [twistFrobeniusRatFunc_apply_algebraMap]
  congr 1
  rw [twistFrobeniusConstants_apply]
  exact (constantsToTwist (Fq := Fq) p n K hdiv).map_pow c (Fintype.card Fq ^ a) |>.symm

/-- The image of a constant in `D(θ)` equals the image of the corresponding constant of `K`
inside the twist compositum. -/
theorem equivFieldRange_apply_constantsToTwist
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K]
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (c : algebraicClosure Fq K) :
    (((twistRationalToCompositumAlgHom (Fq := Fq) p n K).equivFieldRange
        (algebraMap (twistConstants (Fq := Fq) p n) (twistRational (Fq := Fq) p n)
          (constantsToTwist (Fq := Fq) p n K hdiv c)) :
          twistDThetaField (Fq := Fq) p n K) : twistCompositum (Fq := Fq) p n K) =
      embedKToCompositum (Fq := Fq) p n K
        (algebraMap (algebraicClosure Fq K) K c) := by
  apply Subtype.ext
  rw [AlgHom.equivFieldRange_apply_coe]
  rw [val_embedKToCompositum (Fq := Fq) p n K]
  change embedTwistConstants (Fq := Fq) p n
      (constantsToTwist (Fq := Fq) p n K hdiv c) =
    embedK (Fq := Fq) K (algebraMap (algebraicClosure Fq K) K c)
  rw [embedTwistConstants_constantsToTwist]

/-- A compatible automorphism `σ` of `K` sends a constant `c` of `K` to the corresponding
`q ^ a`-power. -/
theorem sigma_apply_algebraMap_constant
    {K : Type*} [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ}
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a))
    (c : algebraicClosure Fq K) :
    σ (algebraMap (algebraicClosure Fq K) K c) =
      algebraMap (algebraicClosure Fq K) K (c ^ (Fintype.card Fq ^ a)) := by
  have hmem : algebraMap (algebraicClosure Fq K) K c ∈ algebraicClosure Fq K := c.2
  rw [hcompat _ hmem]
  exact (map_pow (algebraMap (algebraicClosure Fq K) K) c (Fintype.card Fq ^ a)).symm

set_option maxHeartbeats 1200000 in
/-- **T02b-1b (conditional on the common compatible degree).** If `[C : Fq] ∣ n` and `σ`
acts as the `q ^ a`-Frobenius on the full constant field `C` of `K`, then the lift `σ` of `K`
and the `q ^ a`-Frobenius of `D(θ)` glue to an automorphism `Δ` of the twist compositum
`L = K · D(θ)` over `Fq(θ)`. -/
theorem exists_compatible_lift_twistCompositum_of_dvd
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ}
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a))
    (hdiv : Module.finrank Fq (algebraicClosure Fq K) ∣ n) :
    ∃ Δ : twistCompositum (Fq := Fq) p n K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p n K,
      (∀ x : K, Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x)) ∧
      (∀ y : twistRational (Fq := Fq) p n,
        Δ (twistRationalToCompositumAlgHom (Fq := Fq) p n K y) =
          twistRationalToCompositumAlgHom (Fq := Fq) p n K
            (twistFrobeniusRatFunc (Fq := Fq) p n a y)) := by
  classical
  let k := RatFunc Fq
  let L := twistCompositum (Fq := Fq) p n K
  let C := algebraicClosure Fq K
  let D := twistConstants (Fq := Fq) p n
  let fD := twistRationalToCompositumAlgHom (Fq := Fq) p n K
  let φ := twistFrobeniusRatFunc (Fq := Fq) p n a
  let A := twistKField (Fq := Fq) p n K
  let B := twistDThetaField (Fq := Fq) p n K
  let F0 := twistConstantThetaField (Fq := Fq) p n K
  have hAB : A ⊓ B = F0 := twistKField_inf_twistDThetaField (Fq := Fq) p n K hdiv
  have hFA : F0 ≤ A := by rw [← hAB]; exact inf_le_left
  have hFB : F0 ≤ B := by rw [← hAB]; exact inf_le_right
  let A0 := restrictBase A F0 hFA
  let B0 := restrictBase B F0 hFB
  have hB0A0 : B0 ⊓ A0 = ⊥ := by
    dsimp [B0, A0, A, B, F0, L]
    rw [inf_comm]
    exact twistKField_inf_twistDThetaField_over_constantThetaField (Fq := Fq) p n K hdiv
  obtain ⟨τ, hτ⟩ := exists_galois_extension_restricting (Fq := Fq) p n K σ
  let eD : twistRational (Fq := Fq) p n ≃ₐ[RatFunc Fq] B := fD.equivFieldRange
  haveI hGalB : IsGalois (RatFunc Fq) B := by
    letI : IsGalois (RatFunc Fq) (twistRational (Fq := Fq) p n) :=
      isGalois_twistRational (Fq := Fq) p n
    exact IsGalois.of_algEquiv eD
  let φB : B ≃ₐ[RatFunc Fq] B := eD.symm.trans (φ.trans eD)
  let τB : B ≃ₐ[RatFunc Fq] B := τ.restrictNormal B
  let δB : B ≃ₐ[RatFunc Fq] B := φB.trans τB.symm
  let yC : C → twistRational (Fq := Fq) p n := fun c =>
    algebraMap D (twistRational (Fq := Fq) p n)
      (constantsToTwist (Fq := Fq) p n K hdiv c)
  let xB : C → B := fun c => eD (yC c)
  have hval_xB : ∀ c : C, (xB c : L) =
      embedKToCompositum (Fq := Fq) p n K (algebraMap C K c) := by
    intro c
    exact equivFieldRange_apply_constantsToTwist (Fq := Fq) p n K hdiv c
  have hgen : ∀ c : C, τB (xB c) = φB (xB c) := by
    intro c
    apply Subtype.ext
    have h1 : ((τB (xB c) : B) : L) = τ (xB c : L) := by
      simpa [τB] using (AlgEquiv.restrictNormal_apply B τ (xB c))
    have h2 : ((φB (xB c) : B) : L) = fD (φ (yC c)) := by
      dsimp [φB, xB]
      rw [eD.symm_apply_apply]
      exact AlgHom.equivFieldRange_apply_coe fD (φ (yC c))
    calc
      ((τB (xB c) : B) : L) = τ (xB c : L) := h1
      _ = τ (embedKToCompositum (Fq := Fq) p n K (algebraMap C K c)) := by
            rw [hval_xB c]
      _ = embedKToCompositum (Fq := Fq) p n K (σ (algebraMap C K c)) := hτ _
      _ = embedKToCompositum (Fq := Fq) p n K
            (algebraMap C K (c ^ (Fintype.card Fq ^ a))) := by
            rw [sigma_apply_algebraMap_constant (Fq := Fq) σ hcompat c]
      _ = (xB (c ^ (Fintype.card Fq ^ a)) : L) := (hval_xB _).symm
      _ = fD (yC (c ^ (Fintype.card Fq ^ a))) := by
            exact AlgHom.equivFieldRange_apply_coe fD (yC _)
      _ = fD (φ (yC c)) := by
            rw [twistFrobeniusRatFunc_apply_constantsToTwist (Fq := Fq) p n a K hdiv c]
      _ = ((φB (xB c) : B) : L) := h2.symm
  have hδB_gen : ∀ c : C, δB (xB c) = xB c := by
    intro c
    change τB.symm (φB (xB c)) = xB c
    rw [← hgen c]
    exact τB.symm_apply_apply (xB c)
  have hδB_alg : ∀ r : RatFunc Fq,
      δB (algebraMap (RatFunc Fq) B r) = algebraMap (RatFunc Fq) B r := by
    intro r
    change τB.symm (φB (algebraMap (RatFunc Fq) B r)) = _
    rw [φB.commutes r]
    exact τB.symm.commutes r
  let hp : ∀ y ∈ constantThetaField (Fq := Fq) K,
      embedKToCompositum (Fq := Fq) p n K y ∈ F0 :=
    fun y hy => (IntermediateField.mem_map (constantThetaField (Fq := Fq) K)).mpr ⟨y, hy, rfl⟩
  let Q : K → Prop := fun y => ∀ hy : y ∈ constantThetaField (Fq := Fq) K,
    δB ⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hy)⟩ =
      ⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hy)⟩
  have hQ_adjoin : ∀ y ∈ constantThetaField (Fq := Fq) K, Q y := by
    intro y hy0
    induction hy0 using IntermediateField.adjoin_induction with
    | mem y hyMem =>
      intro hy
      let c : C := ⟨y, hyMem⟩
      have hca : algebraMap C K c = y := rfl
      have ha : xB c =
          ⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hy)⟩ := by
        apply Subtype.ext
        rw [hval_xB c, hca]
      rw [← ha]
      exact hδB_gen c
    | algebraMap r =>
      intro hy
      have ha : (algebraMap (RatFunc Fq) B r) =
          ⟨embedKToCompositum (Fq := Fq) p n K (algebraMap (RatFunc Fq) K r),
            hFB (hp _ hy)⟩ := by
        apply Subtype.ext
        exact ((embedKToCompositum (Fq := Fq) p n K).commutes r).symm
      rw [← ha]
      exact hδB_alg r
    | add y z hy hz ihy ihz =>
      intro hySum
      have ha : (⟨embedKToCompositum (Fq := Fq) p n K (y + z),
            hFB (hp (y + z) hySum)⟩ : B) =
          (⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hy)⟩ : B) +
            ⟨embedKToCompositum (Fq := Fq) p n K z, hFB (hp z hz)⟩ := by
        apply Subtype.ext
        simp [map_add]
      rw [ha, map_add, ihy hy, ihz hz]
    | inv y hy ihy =>
      intro hyInv
      have ha : (⟨embedKToCompositum (Fq := Fq) p n K y⁻¹,
            hFB (hp y⁻¹ hyInv)⟩ : B) =
          (⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hy)⟩ : B)⁻¹ := by
        apply Subtype.ext
        simp [map_inv₀]
      rw [ha, map_inv₀, ihy hy]
    | mul y z hy hz ihy ihz =>
      intro hyMul
      have ha : (⟨embedKToCompositum (Fq := Fq) p n K (y * z),
            hFB (hp (y * z) hyMul)⟩ : B) =
          (⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hy)⟩ : B) *
            ⟨embedKToCompositum (Fq := Fq) p n K z, hFB (hp z hz)⟩ := by
        apply Subtype.ext
        simp [map_mul]
      rw [ha, map_mul, ihy hy, ihz hz]
  have hfix_alg : ∀ r : F0, δB (⟨r.1, hFB r.2⟩ : B) = ⟨r.1, hFB r.2⟩ := by
    intro r
    rcases r with ⟨x, hx⟩
    change δB (⟨x, hFB hx⟩ : B) = ⟨x, hFB hx⟩
    have hx' : x ∈ IntermediateField.map (embedKToCompositum (Fq := Fq) p n K)
        (constantThetaField (Fq := Fq) K) := by
      simpa [F0, twistConstantThetaField] using hx
    obtain ⟨y, hyMem, hyx⟩ := (IntermediateField.mem_map (constantThetaField (Fq := Fq) K)).mp hx'
    let t1 : B := ⟨x, hFB hx⟩
    let t2 : B := ⟨embedKToCompositum (Fq := Fq) p n K y, hFB (hp y hyMem)⟩
    have ht : t1 = t2 := by
      apply Subtype.ext
      exact hyx.symm
    change δB t1 = t1
    rw [ht]
    exact hQ_adjoin y hyMem hyMem
  let eB0B : B0 ≃+* B :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl
      map_mul' := fun x y => by apply Subtype.ext; rfl
      map_add' := fun x y => by apply Subtype.ext; rfl }
  let δB0Ring : B0 ≃+* B0 := eB0B.trans (δB.toRingEquiv.trans eB0B.symm)
  have hδB0_comm : ∀ r : F0, δB0Ring (algebraMap F0 B0 r) = algebraMap F0 B0 r := by
    intro r
    let z : B := ⟨r.1, hFB r.2⟩
    have ha : eB0B (algebraMap F0 B0 r) = z := by
      apply Subtype.ext
      rfl
    change eB0B.symm (δB (eB0B (algebraMap F0 B0 r))) = algebraMap F0 B0 r
    rw [ha]
    have hz : δB z = z := hfix_alg r
    rw [hz]
    apply eB0B.injective
    rw [eB0B.apply_symm_apply]
    exact ha.symm
  let δB0 : B0 ≃ₐ[F0] B0 := AlgEquiv.ofRingEquiv (f := δB0Ring) hδB0_comm
  haveI hFinL : FiniteDimensional (RatFunc Fq) L :=
    twistCompositum_finiteDimensional (Fq := Fq) p n K
  haveI hGalL : IsGalois (RatFunc Fq) L :=
    isGalois_twistCompositum (Fq := Fq) p n K
  haveI hGalF0L : IsGalois F0 L :=
    IsGalois.tower_top_of_isGalois (RatFunc Fq) F0 L
  haveI hSTA0 : IsScalarTower F0 A0 L :=
    IntermediateField.isScalarTower_mid' (K := F0) (L := L) (S := A0)
  haveI hGalA0L : IsGalois A0 L :=
    IsGalois.tower_top_of_isGalois F0 A0 L
  haveI hFinF0L : FiniteDimensional F0 L :=
    FiniteDimensional.right (RatFunc Fq) F0 L
  haveI hSTB0 : IsScalarTower F0 B0 L :=
    IntermediateField.isScalarTower_mid' (K := F0) (L := L) (S := B0)
  haveI hFinF0B0 : FiniteDimensional F0 B0 :=
    FiniteDimensional.left F0 B0 L
  haveI hFinA0L : FiniteDimensional A0 L :=
    FiniteDimensional.right F0 A0 L
  have hNormalB0 : Normal F0 B0 := by
    have hN : Normal (RatFunc Fq) B := hGalB.to_normal
    have hmapB : ∀ σ0 : L →ₐ[RatFunc Fq] L, B.map σ0 = B :=
      fun σ0 => (IntermediateField.normal_iff_forall_map_eq.mp hN) σ0
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ0 z hz
    rw [IntermediateField.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hyB : y ∈ B := by simpa [B0, mem_restrictBase] using hy
    have hmem : (σ0.restrictScalars (RatFunc Fq)) y ∈ B := by
      rw [← hmapB (σ0.restrictScalars (RatFunc Fq))]
      exact (IntermediateField.mem_map B).mpr ⟨y, hyB, rfl⟩
    have hmem' : σ0 y ∈ B := by
      simpa [AlgHom.restrictScalars_apply] using hmem
    exact (mem_restrictBase B F0 hFB).mpr hmem'
  letI : Normal F0 B0 := hNormalB0
  obtain ⟨η, hηres⟩ := IntermediateField.restrictRestrictAlgEquivMapHom_surjective
    (F := F0) (E := L) (K := B0) (L := A0) hB0A0 δB0
  let ηF0 : L ≃ₐ[F0] L := AlgEquiv.restrictScalars (R := F0) η
  let ηL : L ≃ₐ[RatFunc Fq] L := AlgEquiv.restrictScalars (R := RatFunc Fq) ηF0
  have hηL_apply : ∀ z : L, ηL z = η z := fun z => by
    simp only [ηL, ηF0, AlgEquiv.restrictScalars_apply]
  let Δ : L ≃ₐ[RatFunc Fq] L := ηL.trans τ
  have hη_fixA0 : ∀ z : L, z ∈ A0 → η z = z := by
    intro z hz
    have h := η.commutes (⟨z, hz⟩ : A0)
    simpa using h
  have hηδ : ∀ a : B0, η (a : L) = (δB0 a : L) := by
    intro a
    have h := IntermediateField.restrictRestrictAlgEquivMapHom_apply
      (F := F0) (E := L) (K := B0) (L := A0) η a
    calc
      η (a : L) = (IntermediateField.restrictRestrictAlgEquivMapHom F0 B0 A0 L η a : L) :=
        h.symm
      _ = (δB0 a : L) := by rw [hηres]
  have hη_B : ∀ z : B, η (z : L) = (δB z : L) := by
    intro z
    let a : B0 := eB0B.symm z
    have haz : (a : L) = (z : L) := rfl
    have hδa : (δB0 a : L) = (δB z : L) := by
      have h1 : eB0B a = z := eB0B.apply_symm_apply z
      change (eB0B.symm (δB (eB0B a)) : L) = (δB z : L)
      rw [h1]
      rfl
    rw [← haz, hηδ a, hδa]
  have hτB_comm : ∀ z : B, τ (z : L) = (τB z : L) := by
    intro z
    exact (AlgEquiv.restrictNormal_apply B τ z).symm
  have hΔ_K : ∀ x : K,
      Δ (embedKToCompositum (Fq := Fq) p n K x) =
        embedKToCompositum (Fq := Fq) p n K (σ x) := by
    intro x
    let z : L := embedKToCompositum (Fq := Fq) p n K x
    have hzA : z ∈ A := AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
    have hzA0 : z ∈ A0 := by simpa [A0, mem_restrictBase] using hzA
    have hfix : ηL z = z := by
      rw [hηL_apply]
      exact hη_fixA0 z hzA0
    change (ηL.trans τ) z = embedKToCompositum (Fq := Fq) p n K (σ x)
    rw [AlgEquiv.trans_apply, hfix]
    exact hτ x
  have hΔ_B : ∀ y : twistRational (Fq := Fq) p n,
      Δ (twistRationalToCompositumAlgHom (Fq := Fq) p n K y) =
        twistRationalToCompositumAlgHom (Fq := Fq) p n K
          (twistFrobeniusRatFunc (Fq := Fq) p n a y) := by
    intro y
    let x : B := eD y
    have hxy : (x : L) = fD y := AlgHom.equivFieldRange_apply_coe fD y
    change (ηL.trans τ) (fD y) =
      twistRationalToCompositumAlgHom (Fq := Fq) p n K (φ y)
    rw [AlgEquiv.trans_apply, hηL_apply]
    rw [← hxy]
    rw [hη_B x]
    rw [hτB_comm]
    have hδx : δB x = τB.symm (φB x) := rfl
    rw [hδx, AlgEquiv.apply_symm_apply]
    change ((φB (eD y) : B) : L) = fD (φ y)
    dsimp [φB]
    rw [eD.symm_apply_apply]
    exact AlgHom.equivFieldRange_apply_coe fD (φ y)
  refine ⟨Δ, hΔ_K, ?_⟩
  simpa [fD, φ] using hΔ_B

/-- **T02b-1b.** For a positive compatible degree `a`, the lift of `σ` and the `q ^ a`-Frobenius
of `D(θ)` glue to an automorphism of the twist compositum for `D = F_{q ^ (a * order σ)}`. -/
theorem exists_compatible_lift_twistCompositum
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K,
      (∀ x : K, Δ (embedKToCompositum (Fq := Fq) p (a * orderOf σ) K x) =
        embedKToCompositum (Fq := Fq) p (a * orderOf σ) K (σ x)) ∧
      (∀ y : twistRational (Fq := Fq) p (a * orderOf σ),
        Δ (twistRationalToCompositumAlgHom (Fq := Fq) p (a * orderOf σ) K y) =
          twistRationalToCompositumAlgHom (Fq := Fq) p (a * orderOf σ) K
            (twistFrobeniusRatFunc (Fq := Fq) p (a * orderOf σ) a y)) := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  exact exists_compatible_lift_twistCompositum_of_dvd (Fq := Fq) p (a * orderOf σ) K σ
    hcompat (finrank_constantField_dvd_mul_orderOf (Fq := Fq) (K := K) σ hcompat)

/-- **T02b-1b (constants form).** The above lift acts on the embedded twist constants `D` by
the `q ^ a`-Frobenius. -/
theorem exists_compatible_lift_twistCompositum_constants
    (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (K : Type*) [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) {a : ℕ} (ha : 0 < a)
    (hcompat : ∀ y ∈ algebraicClosure Fq K, σ y = y ^ (Fintype.card Fq ^ a)) :
    letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
    ∃ Δ : twistCompositum (Fq := Fq) p (a * orderOf σ) K ≃ₐ[RatFunc Fq]
        twistCompositum (Fq := Fq) p (a * orderOf σ) K,
      (∀ x : K, Δ (embedKToCompositum (Fq := Fq) p (a * orderOf σ) K x) =
        embedKToCompositum (Fq := Fq) p (a * orderOf σ) K (σ x)) ∧
      (∀ c : twistConstants (Fq := Fq) p (a * orderOf σ),
        Δ (twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K c) =
          twistConstantsToCompositum (Fq := Fq) p (a * orderOf σ) K
            (twistFrobeniusConstants (Fq := Fq) p (a * orderOf σ) a c)) := by
  letI : NeZero (a * orderOf σ) := neZero_mul_orderOf (Fq := Fq) σ ha
  obtain ⟨Δ, hK, hD⟩ := exists_compatible_lift_twistCompositum (Fq := Fq) p K σ ha hcompat
  refine ⟨Δ, hK, fun c => ?_⟩
  change Δ ((twistRationalToCompositumAlgHom (Fq := Fq) p (a * orderOf σ) K)
      (algebraMap (twistConstants (Fq := Fq) p (a * orderOf σ))
        (twistRational (Fq := Fq) p (a * orderOf σ)) c)) = _
  rw [hD, twistFrobeniusRatFunc_apply_algebraMap]
  rfl

end CarlitzAxSchanuel.Chebotarev
