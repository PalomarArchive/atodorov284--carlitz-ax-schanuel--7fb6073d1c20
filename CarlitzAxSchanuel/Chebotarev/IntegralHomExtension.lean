module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! # Extending homomorphisms across integral extensions

If `B` is integral over `A`, `Ω` is an algebraically closed field, and `φ : A →+* Ω`
satisfies `ker (algebraMap A B) ≤ ker φ`, then `φ` extends to a ring homomorphism
`B →+* Ω`. This is the ring-level input for extending affine evaluations to integral
closures (T05a-2). -/

set_option linter.style.haveILetI false

namespace CarlitzAxSchanuel.Chebotarev

open Ideal

/-- **Extension across integral extensions.** -/
theorem exists_ringHom_extend_of_isIntegral
    {A B Ω : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field Ω] [IsAlgClosed Ω]
    (φ : A →+* Ω)
    (hker : RingHom.ker (algebraMap A B) ≤ RingHom.ker φ) :
    ∃ ψ : B →+* Ω, ψ.comp (algebraMap A B) = φ := by
  classical
  let P : Ideal A := RingHom.ker φ
  have hPprime : P.IsPrime := RingHom.ker_isPrime φ
  have hunder : Ideal.under A (⊥ : Ideal B) ≤ P := by
    change Ideal.comap (algebraMap A B) ⊥ ≤ RingHom.ker φ
    have hc : Ideal.comap (algebraMap A B) (⊥ : Ideal B) = RingHom.ker (algebraMap A B) := by
      ext x; simp [RingHom.mem_ker]
    rw [hc]
    exact hker
  obtain ⟨Q, hbotQ, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := B) P (⊥ : Ideal B) hunder
  let P0 : Ideal A := Ideal.comap (algebraMap A B) Q
  have hP0 : P0 = P := by
    change Ideal.under A Q = P at hQunder
    exact hQunder
  have hP0prime : P0.IsPrime := by rw [hP0]; exact hPprime
  haveI : P0.IsPrime := hP0prime
  haveI : Q.IsPrime := hQprime
  haveI : IsDomain (A ⧸ P0) := Ideal.Quotient.isDomain P0
  haveI : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  haveI : Nontrivial (A ⧸ P0) := inferInstance
  -- φbar : A/P0 →+* Ω induced by φ
  let φbar : A ⧸ P0 →+* Ω := Ideal.Quotient.lift P0 φ (fun a ha => by
    have haP : a ∈ P := by rwa [hP0] at ha
    exact haP)
  have hφbar_mk : ∀ a : A, φbar (Ideal.Quotient.mk P0 a) = φ a := by
    intro a; rfl
  have hφbar_inj : Function.Injective φbar := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    have hab : φ a = φ b := by
      have := hxy
      rw [hφbar_mk, hφbar_mk] at this
      exact this
    have hmem : a - b ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, hab, sub_self]
    simpa [P, hP0] using hmem
  letI : Algebra (A ⧸ P0) Ω := φbar.toAlgebra
  -- integrality of B/Q over A/P0
  have hint : Algebra.IsIntegral (A ⧸ P0) (B ⧸ Q) :=
    Algebra.IsIntegral.quotient (R := A) (A := B) (I := Q)
  have halg : Algebra.IsAlgebraic (A ⧸ P0) (B ⧸ Q) := inferInstance
  -- algebra map A/P0 -> B/Q is injective
  have hmap_inj : Function.Injective (algebraMap (A ⧸ P0) (B ⧸ Q)) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    -- show a - b ∈ P0 = comap Q, i.e. algebraMap (a-b) ∈ Q
    change algebraMap A B (a - b) ∈ Q
    have hzero : Ideal.Quotient.mk Q (algebraMap A B (a - b)) = 0 := by
      have hcomm : algebraMap (A ⧸ P0) (B ⧸ Q) (Ideal.Quotient.mk P0 (a - b)) = 0 := by
        have hsub : Ideal.Quotient.mk P0 (a - b) =
            Ideal.Quotient.mk P0 a - Ideal.Quotient.mk P0 b := map_sub _ _ _
        rw [hsub, map_sub, hxy, sub_self]
      -- relate algebraMap (mk (a-b)) to mk Q (algebraMap (a-b))
      have : algebraMap (A ⧸ P0) (B ⧸ Q) (Ideal.Quotient.mk P0 (a - b)) =
          Ideal.Quotient.mk Q (algebraMap A B (a - b)) := by
        rfl
      rwa [← this]
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hzero
  -- torsion-free instances
  haveI : Module.IsTorsionFree (A ⧸ P0) Ω := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r x hrx
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      rw [Algebra.smul_def] at hrx
      have hrne : algebraMap (A ⧸ P0) Ω r ≠ 0 := by
        intro h
        apply hr
        apply hφbar_inj
        change φbar r = 0 at h
        simpa using h
      exact (mul_eq_zero.mp hrx).resolve_left hrne
  haveI : Module.IsTorsionFree (A ⧸ P0) (B ⧸ Q) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r x hrx
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      rw [Algebra.smul_def] at hrx
      have hrne : algebraMap (A ⧸ P0) (B ⧸ Q) r ≠ 0 := by
        intro h
        apply hr
        apply hmap_inj
        simpa using h
      exact (mul_eq_zero.mp hrx).resolve_left hrne
  let ψbar : B ⧸ Q →ₐ[A ⧸ P0] Ω := IsAlgClosed.lift (R := A ⧸ P0) (S := B ⧸ Q) (M := Ω)
  let qB : B →+* B ⧸ Q := Ideal.Quotient.mk Q
  refine ⟨ψbar.toRingHom.comp qB, ?_⟩
  ext a
  change ψbar (qB (algebraMap A B a)) = φ a
  have ha : qB (algebraMap A B a) =
      algebraMap (A ⧸ P0) (B ⧸ Q) (Ideal.Quotient.mk P0 a) := by rfl
  rw [ha]
  have hcomm := ψbar.commutes (Ideal.Quotient.mk P0 a)
  rw [show ψbar (algebraMap (A ⧸ P0) (B ⧸ Q) (Ideal.Quotient.mk P0 a)) =
      algebraMap (A ⧸ P0) Ω (Ideal.Quotient.mk P0 a) from hcomm]
  change φbar (Ideal.Quotient.mk P0 a) = φ a
  exact hφbar_mk a

end CarlitzAxSchanuel.Chebotarev
