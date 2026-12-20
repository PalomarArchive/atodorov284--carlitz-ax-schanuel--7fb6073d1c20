module

public import CarlitzAxSchanuel.Chebotarev.IntegralHomExtension
public import CarlitzAxSchanuel.Chebotarev.ConstantBaseChange

@[expose] public section

/-! # Extending evaluations across constant base change of integral closures

In the setting of T04b-1a, the integral-closure map
`O_T = integralClosure B[X] T → O_L = integralClosure D[X] L` makes `O_L` an integral
`O_T`-algebra when `D` is integral over `B`. Consequently any ring homomorphism from
`O_T` into an algebraically closed field extends to `O_L`. This is the ring-theoretic
part of T05a-2. -/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 500000

namespace CarlitzAxSchanuel.Chebotarev

open Polynomial

section GeneralIntegralClosure

variable {B D T L : Type*} [Field B] [Field D] [Field T] [Field L]
  [Algebra B D] [Algebra B T] [Algebra B L] [Algebra D L] [Algebra T L]
  [IsScalarTower B D L] [IsScalarTower B T L]
  [Algebra B[X] T] [Algebra D[X] L] [IsScalarTower B B[X] T] [IsScalarTower D D[X] L]
  [Algebra.IsIntegral B D]

/-- **T05a-2 aux.** `O_L` is integral as an `O_T`-algebra via the integral-closure map. -/
theorem isIntegral_integralClosureMap_algebra
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T)) :
    letI : Algebra (integralClosure (Polynomial B) T) (integralClosure (Polynomial D) L) :=
      (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp).toAlgebra
    Algebra.IsIntegral (integralClosure (Polynomial B) T)
      (integralClosure (Polynomial D) L) := by
  classical
  let OT := integralClosure (Polynomial B) T
  let OL := integralClosure (Polynomial D) L
  letI : Algebra (Polynomial B) (Polynomial D) :=
    (Polynomial.mapRingHom (algebraMap B D)).toAlgebra
  letI : Algebra (Polynomial B) OL :=
    (((algebraMap (Polynomial D) OL) : Polynomial D →+* OL).comp
      (algebraMap (Polynomial B) (Polynomial D))).toAlgebra
  letI : Algebra OT OL :=
    (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp).toAlgebra
  have hint_poly : Algebra.IsIntegral (Polynomial B) (Polynomial D) := inferInstance
  have hint_OL : Algebra.IsIntegral (Polynomial D) OL := inferInstance
  have hst_poly : IsScalarTower (Polynomial B) (Polynomial D) OL := by
    apply IsScalarTower.of_algebraMap_eq
    intro p; rfl
  have hint_BL : Algebra.IsIntegral (Polynomial B) OL :=
    Algebra.IsIntegral.trans (R := Polynomial B) (A := Polynomial D) (B := OL)
  have hst_OT_OL : IsScalarTower (Polynomial B) OT OL := by
    apply IsScalarTower.of_algebraMap_eq
    intro p
    apply Subtype.ext
    change (algebraMap (Polynomial B) OL p : L) =
      (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp
        (algebraMap (Polynomial B) OT p) : L)
    rw [integralClosureMap_coe]
    have hleft : ((algebraMap (Polynomial B) OT p).1 : T) =
        algebraMap (Polynomial B) T p := rfl
    rw [hleft]
    have hR : (algebraMap (Polynomial B) OL p : L) =
        algebraMap (Polynomial D) L (Polynomial.mapRingHom (algebraMap B D) p) := by
      change (algebraMap (Polynomial D) OL (algebraMap (Polynomial B) (Polynomial D) p) : L) = _
      rw [Subalgebra.coe_algebraMap]
      rfl
    rw [hR]
    exact congrArg (fun f : Polynomial B →+* L => f p) hcomp
  constructor
  intro y
  exact IsIntegral.tower_top (A := OT) (hint_BL.isIntegral y)

/-- **T05a-2.** Any homomorphism `O_T → Ω` to an algebraically closed field extends to
`O_L`. -/
theorem exists_ringHom_extend_integralClosure
    (hcomp : (algebraMap (Polynomial D) L).comp
        (Polynomial.mapRingHom (algebraMap B D)) =
      (algebraMap T L).comp (algebraMap (Polynomial B) T))
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (φ : integralClosure (Polynomial B) T →+* Ω) :
    ∃ ψ : integralClosure (Polynomial D) L →+* Ω,
      ψ.comp (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp) = φ := by
  classical
  let OT := integralClosure (Polynomial B) T
  let OL := integralClosure (Polynomial D) L
  letI : Algebra OT OL :=
    (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp).toAlgebra
  haveI : Algebra.IsIntegral OT OL :=
    isIntegral_integralClosureMap_algebra (B := B) (D := D) (T := T) (L := L) hcomp
  have hinj : Function.Injective (algebraMap OT OL) := by
    intro x y h
    have h' : (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp x : L) =
        (integralClosureMap (B := B) (D := D) (T := T) (L := L) hcomp y : L) :=
      congrArg Subtype.val h
    rw [integralClosureMap_coe, integralClosureMap_coe] at h'
    exact Subtype.ext ((algebraMap T L).injective h')
  have hker : RingHom.ker (algebraMap OT OL) ≤ RingHom.ker φ := by
    intro a ha
    have hzero : algebraMap OT OL a = 0 := ha
    have ha0 : a = 0 := hinj (by rw [hzero, map_zero])
    rw [ha0]
    exact map_zero φ
  exact exists_ringHom_extend_of_isIntegral (A := OT) (B := OL) (Ω := Ω) φ hker

end GeneralIntegralClosure

end CarlitzAxSchanuel.Chebotarev
