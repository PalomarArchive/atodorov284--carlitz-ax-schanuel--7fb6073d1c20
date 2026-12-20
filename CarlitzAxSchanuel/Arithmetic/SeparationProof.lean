module

public import CarlitzAxSchanuel.Arithmetic.SeparationLeaves
public import CarlitzAxSchanuel.Arithmetic.Count

@[expose] public section

set_option warningAsError false

/-!
# Proof of the separation lemma

The proof of `separation_normalized_of_cofinalCount` and its constituent estimates.

Notation: `e = p^m`, `θ = algebraMap k K X`, `T = [N] = θ^{q^N} − θ`,
`U = Π_{j=1}^{N−1} (θ^{q^N} − θ^{q^j})` (so `D_N = T·U`), `y = θ^{q^N/e}`.
For `aᵢ_ν = Σ_{ℓ<e} γ_{iνℓ}^e θ^ℓ`, put `W_{iℓ} = Σ_ν γ_{iνℓ} b_{iν}^{q^N/e}` and
`V_{ih} = Σ_ℓ C(ℓ,h) y^{ℓ−h} W_{iℓ}`; then `d_N^e Σ_ν aᵢ_ν bᵢ_ν^{q^N} =
Σ_{h<e} (−1)^h U^{−e} V_{ih}^e / T^{e−h}` and `V_{ih}^e ≡ H_{ih}(σ)` at a Frobenius-`σ` prime,
where `H` is `jetH` below (it does not depend on the prime).
-/

namespace CarlitzAxSchanuel.Arithmetic

open Polynomial TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- The jets `H_h(σ) = Σ_{ℓ<e} C(ℓ,h) θ^{ℓ−h} Σ_ν γ_{νℓ}^e σ(b_ν)` , with
`e = p^m`. (`C(ℓ,h) = 0` for `ℓ < h`, so this agrees with the sum in E13a
`exists_nonzero_H_of_tensor_ne_zero` with `c = γ^e`.) -/
noncomputable def jetH (p m : ℕ) {r : ℕ} (γ : Fin r → ℕ → K) (b : Fin r → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (h : ℕ) : K :=
  ∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
    (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h) * ∑ ν, γ ν ℓ ^ (p ^ m) * σ (b ν)

/-! ### Global inputs -/

/-- The set of degree-`N` primes having a prime of `O_{K'}` above them at which `σ` is a
Frobenius (the set counted in H1). -/
def frobPrimes (K' : Type*) [Field K'] [Algebra (RatFunc Fq) K'] [Algebra Fq[X] K']
    (σ : K' ≃ₐ[RatFunc Fq] K') (N : ℕ) : Set Fq[X] :=
  {π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
    ∃ P : Ideal (integralClosure Fq[X] K'), P.IsPrime ∧
      P.comap (algebraMap Fq[X] (integralClosure Fq[X] K')) = Ideal.span {π} ∧
      ∀ y : integralClosure Fq[X] K', ∃ z : integralClosure Fq[X] K',
        (z : K') = σ (y : K') ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P}

/-- A Chebotarev lower bound at arbitrarily large degrees for one automorphism.
This is the count needed by separation of principal parts. -/
def FrobeniusCountCofinal (σ : K ≃ₐ[RatFunc Fq] K) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
    c * (Fintype.card Fq : ℝ) ^ N / N ≤ (frobPrimes K σ N).ncard

/-- Cofinal Chebotarev counts for every finite Galois extension of `𝔽_q(θ)`. -/
def FrobeniusCountCofinalAll (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K : Type) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K), FrobeniusCountCofinal σ

/-- **E13-H1u-a.** A finite extension of `𝔽_q(θ)` is countable, hence `Small.{0}`
(`Countable.toSmall`). -/
theorem small_of_finiteDimensional (K' : Type*) [Field K'] [Algebra (RatFunc Fq) K']
    [FiniteDimensional (RatFunc Fq) K'] : Small.{0} K' := by
  haveI : Countable (RatFunc Fq) := by
    have hsurj : Function.Surjective (fun pq : Polynomial Fq × {q : Polynomial Fq // q ≠ 0} =>
        RatFunc.mk pq.1 pq.2.1) := by
      intro x
      induction x using RatFunc.induction_on' with
      | _ p q hq => exact ⟨(p, ⟨q, hq⟩), rfl⟩
    exact hsurj.countable
  let b := Module.finBasis (RatFunc Fq) K'
  haveI : Countable K' := Countable.of_equiv _ b.equivFun.toEquiv.symm
  exact Countable.toSmall K'

/-- Helper for E13-H1u-b: conjugation by an isomorphism preserves `frobPrimes`. -/
theorem frobPrimes_transport {A B : Type*} [Field A] [Field B]
    [Algebra (RatFunc Fq) A] [Algebra (RatFunc Fq) B]
    [Algebra Fq[X] A] [Algebra Fq[X] B]
    [IsScalarTower Fq[X] (RatFunc Fq) A] [IsScalarTower Fq[X] (RatFunc Fq) B]
    (f : A ≃ₐ[RatFunc Fq] B) (σA : A ≃ₐ[RatFunc Fq] A) (N : ℕ) :
    frobPrimes (Fq := Fq) B ((f.symm.trans σA).trans f) N ⊆ frobPrimes (Fq := Fq) A σA N := by
  classical
  intro π hπ
  rcases hπ with ⟨hm, hirr, hdeg, P, hPprime, hPcomap, hPfrob⟩
  let fInt : integralClosure Fq[X] A →+* integralClosure Fq[X] B :=
    { toFun := fun x => ⟨f (x : A), IsIntegral.map f x.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro x y; apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp }
  let fIntSymm : integralClosure Fq[X] B →+* integralClosure Fq[X] A :=
    { toFun := fun x => ⟨f.symm (x : B), IsIntegral.map f.symm x.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro x y; apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp }
  have hcomm : ∀ r : Fq[X], f (algebraMap Fq[X] A r) = algebraMap Fq[X] B r := by
    intro r
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) A,
      IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) B]
    exact f.commutes (algebraMap Fq[X] (RatFunc Fq) r)
  have hIntComm : ∀ d : Fq[X],
      fInt (algebraMap Fq[X] (integralClosure Fq[X] A) d) =
        algebraMap Fq[X] (integralClosure Fq[X] B) d := by
    intro d
    apply Subtype.ext
    change f (algebraMap Fq[X] A d) = algebraMap Fq[X] B d
    exact hcomm d
  have hring : fInt.comp (algebraMap Fq[X] (integralClosure Fq[X] A)) =
      algebraMap Fq[X] (integralClosure Fq[X] B) := by
    apply RingHom.ext
    intro d
    exact hIntComm d
  haveI : P.IsPrime := hPprime
  let P₁ : Ideal (integralClosure Fq[X] A) := P.comap fInt
  have hP₁prime : P₁.IsPrime := Ideal.IsPrime.comap fInt
  have hP₁comap : P₁.comap (algebraMap Fq[X] (integralClosure Fq[X] A)) =
      Ideal.span {π} := by
    rw [Ideal.comap_comap, hring]
    exact hPcomap
  have hP₁frob : ∀ y : integralClosure Fq[X] A,
      ∃ z : integralClosure Fq[X] A,
        (z : A) = σA (y : A) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P₁ := by
    intro y
    obtain ⟨z₂, hz₂val, hz₂mem⟩ := hPfrob (fInt y)
    refine ⟨fIntSymm z₂, ?_, ?_⟩
    · apply f.injective
      have hL : f (fIntSymm z₂ : A) = (z₂ : B) := by
        change f (f.symm (z₂ : B)) = (z₂ : B)
        exact f.apply_symm_apply _
      rw [hL, hz₂val]
      simp [fInt, AlgEquiv.trans_apply]
    · rw [Ideal.mem_comap]
      have heq : fInt (fIntSymm z₂ - y ^ (Fintype.card Fq ^ N)) =
          z₂ - (fInt y) ^ (Fintype.card Fq ^ N) := by
        apply Subtype.ext
        simp [fInt, fIntSymm]
      rw [heq]
      exact hz₂mem
  exact ⟨hm, hirr, hdeg, P₁, hP₁prime, hP₁comap, hP₁frob⟩

/-- **E13-H1u-b. `frobPrimes` is invariant under isomorphism** (transport `O_{K'}` and its primes
along `e`; requires `e` to commute with the `𝔽_q[θ]`-structures, which follows from the scalar
towers). -/
theorem frobPrimes_algEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra (RatFunc Fq) K₁]
    [Algebra (RatFunc Fq) K₂] [Algebra Fq[X] K₁] [Algebra Fq[X] K₂]
    [IsScalarTower Fq[X] (RatFunc Fq) K₁] [IsScalarTower Fq[X] (RatFunc Fq) K₂]
    (e : K₁ ≃ₐ[RatFunc Fq] K₂) (σ : K₁ ≃ₐ[RatFunc Fq] K₁) (N : ℕ) :
    frobPrimes (Fq := Fq) K₂ ((e.symm.trans σ).trans e) N = frobPrimes (Fq := Fq) K₁ σ N := by
  let τ : K₂ ≃ₐ[RatFunc Fq] K₂ := (e.symm.trans σ).trans e
  change frobPrimes (Fq := Fq) K₂ τ N = frobPrimes (Fq := Fq) K₁ σ N
  apply Set.Subset.antisymm
  · exact frobPrimes_transport e σ N
  · have hconj : (e.trans τ).trans e.symm = σ := by
      ext x
      simp [τ, AlgEquiv.trans_apply]
    have h := frobPrimes_transport e.symm τ N
    simpa [hconj] using h

namespace FrobeniusCountCofinalAll

/-- **Cofinal counts in every universe.** Transport through `Shrink` to apply the `Type`-quantified hypothesis to an
arbitrary universe and back. -/
theorem univ (h : FrobeniusCountCofinalAll Fq) (K' : Type*) [Field K']
    [Algebra (RatFunc Fq) K'] [FiniteDimensional (RatFunc Fq) K'] [IsGalois (RatFunc Fq) K']
    [Algebra Fq[X] K'] [IsScalarTower Fq[X] (RatFunc Fq) K'] (σ : K' ≃ₐ[RatFunc Fq] K') :
    FrobeniusCountCofinal σ := by
  classical
  letI hSmall : Small.{0} K' := small_of_finiteDimensional (Fq := Fq) K'
  let K'' := Shrink.{0} K'
  let e : K'' ≃ₐ[RatFunc Fq] K' := Shrink.algEquiv (RatFunc Fq) K'
  letI hPoly : Algebra Fq[X] K'' := Equiv.algebra Fq[X] e.toEquiv
  letI hTower : IsScalarTower Fq[X] (RatFunc Fq) K'' :=
    Equiv.isScalarTower (M := Fq[X]) (N := RatFunc Fq) e.toEquiv
  letI hFinite : Module.Finite (RatFunc Fq) K'' :=
    Module.Finite.equiv e.symm.toLinearEquiv
  letI hGalois : IsGalois (RatFunc Fq) K'' := IsGalois.of_algEquiv e.symm
  let τ : K'' ≃ₐ[RatFunc Fq] K'' := (e.trans σ).trans e.symm
  obtain ⟨c, hc, hbound⟩ :=
    @h K'' inferInstance inferInstance inferInstance hGalois hPoly hTower τ
  refine ⟨c, hc, fun N₀ => ?_⟩
  obtain ⟨N, hN, hcount⟩ := hbound N₀
  refine ⟨N, hN, ?_⟩
  have hprimes : frobPrimes (Fq := Fq) K' σ N = frobPrimes (Fq := Fq) K'' τ N := by
    have hconj : (e.symm.trans τ).trans e = σ := by
      ext x
      simp [τ, AlgEquiv.trans_apply]
    rw [← hconj]
    exact @frobPrimes_algEquiv Fq inferInstance inferInstance K'' K'
      inferInstance inferInstance inferInstance inferInstance hPoly inferInstance hTower
      inferInstance e τ N
  rwa [hprimes]

end FrobeniusCountCofinalAll

/-- **E13-inst-a.** `O_K` is a Dedekind domain (Mathlib `integralClosure.isDedekindDomain`). -/
theorem isDedekindDomain_OK [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K] :
    IsDedekindDomain (integralClosure Fq[X] K) :=
  integralClosure.isDedekindDomain Fq[X] (RatFunc Fq) K

/-- **E13-inst-b.** `K` is the fraction field of `O_K` (Mathlib
`integralClosure.isFractionRing_of_finite_extension`). -/
theorem isFractionRing_OK [FiniteDimensional (RatFunc Fq) K] :
    IsFractionRing (integralClosure Fq[X] K) K :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) K

/-- **E13-0. Coordinates in the `K^e`-basis.** Every `x ∈ K` is `Σ_{ℓ<e} γ_ℓ^e θ^ℓ` (from S4a
`theta_pow_basis_over_pow`, spanning part). -/
theorem exists_pow_coeffs [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    ∃ γ : ℕ → K, x = ∑ ℓ ∈ Finset.range (p ^ m),
      γ ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ := by
  classical
  obtain ⟨-, hspan⟩ := theta_pow_basis_over_pow (Fq := Fq) (K := K) p m
  have hx : x ∈ Submodule.span (iterateFrobenius K p m).fieldRange
      (Set.range (fun ℓ : Fin (p ^ m) => (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  have hγ : ∀ ℓ : Fin (p ^ m), ∃ g : K, g ^ (p ^ m) = (c ℓ : K) := by
    intro ℓ
    obtain ⟨g, hg⟩ := (c ℓ).2
    exact ⟨g, by simpa [iterateFrobenius_def] using hg⟩
  choose g hg using hγ
  refine ⟨fun ℓ => if h : ℓ < p ^ m then g ⟨ℓ, h⟩ else 0, ?_⟩
  rw [← hc, ← Fin.sum_univ_eq_sum_range (fun ℓ => (if h : ℓ < p ^ m then g ⟨ℓ, h⟩ else 0) ^ (p ^ m) *
    (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) (p ^ m)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp [ℓ.2, hg ℓ, Algebra.smul_def]
  exact Or.inl rfl

/-- **E13-int-a.** A fixed element is integral at every prime above every irreducible `π` of
large degree (write `x = a/d`, `a ∈ O_K`, `0 ≠ d ∈ 𝔽_q[θ]`; `d ∉ P` once `deg π > deg d`). -/
theorem eventually_integralAt [FiniteDimensional (RatFunc Fq) K] (x : K) :
    ∃ N₀ : ℕ, ∀ π : Fq[X], Irreducible π → N₀ ≤ π.natDegree →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} → IntegralAt P x := by
  have hx : IsAlgebraic Fq[X] x := by
    rw [IsFractionRing.isAlgebraic_iff Fq[X] (RatFunc Fq) K]
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨d, hd0, hint⟩ := hx.exists_integral_multiple
  refine ⟨d.natDegree + 1, fun π hπ hdeg P hP hPπ => ?_⟩
  refine ⟨⟨d • x, hint⟩, algebraMap Fq[X] (integralClosure Fq[X] K) d, fun hdP => ?_, ?_⟩
  · have hmem : d ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hdP
    rw [hPπ, Ideal.mem_span_singleton] at hmem
    have := Polynomial.natDegree_le_of_dvd hmem hd0
    omega
  · show ((algebraMap Fq[X] K d) : K) * x = d • x
    rw [Algebra.smul_def]

/-- **E13-int-b.** A fixed nonzero element is a unit at every prime above every irreducible `π`
of large degree (E13-int-a for `x` and `x⁻¹`). -/
theorem eventually_not_inPrime [FiniteDimensional (RatFunc Fq) K] (x : K) (hx : x ≠ 0) :
    ∃ N₀ : ℕ, ∀ π : Fq[X], Irreducible π → N₀ ≤ π.natDegree →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} → ¬ InPrime P x := by
  obtain ⟨N₁, h₁⟩ := eventually_integralAt (Fq := Fq) x
  obtain ⟨N₂, h₂⟩ := eventually_integralAt (Fq := Fq) x⁻¹
  refine ⟨max N₁ N₂, fun π hπ hdeg P hP hPπ => ?_⟩
  obtain ⟨a', b', hb', hb'x⟩ := h₂ π hπ (le_trans (le_max_right _ _) hdeg) P hP hPπ
  rintro ⟨a, b, ha, hb, hbx⟩
  have e : ((a * a' : integralClosure Fq[X] K) : K) = ((b * b' : integralClosure Fq[X] K) : K) := by
    push_cast
    rw [← hbx, ← hb'x]
    field_simp
  have e' : a * a' = b * b' := Subtype.ext e
  have hmem : b * b' ∈ P := by rw [← e']; exact P.mul_mem_right _ ha
  rcases hP.mem_or_mem hmem with h | h
  · exact hb h
  · exact hb' h

/-- **E13-unram-a1. A nonzero ideal containing all ramification** (the different ideal: a prime
`P` with `π ∈ P²` divides `differentIdeal`; Mathlib `dvd_differentIdeal_iff`,
`differentIdeal_ne_bot`). The hypothesis `π ≠ 0` is needed: with `π = 0` and `P = ⊥` the
hypotheses hold vacuously and would force `𝔇 ≤ ⊥`. -/
theorem exists_ramification_ideal [FiniteDimensional (RatFunc Fq) K]
    [Algebra.IsSeparable (RatFunc Fq) K] :
    ∃ 𝔇 : Ideal (integralClosure Fq[X] K), 𝔇 ≠ ⊥ ∧ ∀ (π : Fq[X]) (P : Ideal (integralClosure Fq[X] K)),
      π ≠ 0 → P.IsPrime → P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        algebraMap Fq[X] (integralClosure Fq[X] K) π ∈ P ^ 2 → 𝔇 ≤ P := by
    classical
    haveI : IsDedekindDomain (integralClosure Fq[X] K) := isDedekindDomain_OK (Fq := Fq) (K := K)
    haveI : IsFractionRing (integralClosure Fq[X] K) K := isFractionRing_OK (Fq := Fq) (K := K)
    have h_inj_Rat_K : Function.Injective (algebraMap (RatFunc Fq) K) :=
      RingHom.injective (algebraMap (RatFunc Fq) K)
    have h_inj_A_Rat : Function.Injective (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
      IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
    have h_inj_A_K : Function.Injective (algebraMap (Polynomial Fq) K) := by
      rw [IsScalarTower.algebraMap_eq (Polynomial Fq) (RatFunc Fq) K]
      exact h_inj_Rat_K.comp h_inj_A_Rat
    have h_inj_AB : Function.Injective (algebraMap (Polynomial Fq) (integralClosure Fq[X] K)) := by
      intro x y hxy
      apply h_inj_A_K
      calc algebraMap (Polynomial Fq) K x = ((algebraMap (Polynomial Fq) (integralClosure Fq[X] K) x : (integralClosure Fq[X] K)) : K) :=
            (IsScalarTower.algebraMap_apply (Polynomial Fq) (integralClosure Fq[X] K) K x).symm
        _ = ((algebraMap (Polynomial Fq) (integralClosure Fq[X] K) y : (integralClosure Fq[X] K)) : K) := by rw [hxy]
        _ = algebraMap (Polynomial Fq) K y := IsScalarTower.algebraMap_apply (Polynomial Fq) (integralClosure Fq[X] K) K y
    have hFinB : Module.Finite (Polynomial Fq) (integralClosure Fq[X] K) :=
      IsIntegralClosure.finite (Polynomial Fq) (RatFunc Fq) K (integralClosure Fq[X] K)
    have hTF : Module.IsTorsionFree (Polynomial Fq) (integralClosure Fq[X] K) :=
      Module.IsTorsionFree.mk (fun r hr => by
        intro m n hmn
        change r • m = r • n at hmn
        rw [Algebra.smul_def, Algebra.smul_def] at hmn
        have hr0 : algebraMap (Polynomial Fq) (integralClosure Fq[X] K) r ≠ 0 := by
          intro h0
          have h1 : algebraMap (Polynomial Fq) (integralClosure Fq[X] K) r = algebraMap (Polynomial Fq) (integralClosure Fq[X] K) 0 := by
            rw [map_zero]
            exact h0
          exact hr.ne_zero (h_inj_AB h1)
        exact mul_left_cancel₀ hr0 hmn)
    have hSepRat : Algebra.IsSeparable (RatFunc Fq) K := inferInstance
    let eA : FractionRing (Polynomial Fq) ≃ₐ[Polynomial Fq] RatFunc Fq := FractionRing.algEquiv (Polynomial Fq) (RatFunc Fq)
    let eB : FractionRing (integralClosure Fq[X] K) ≃ₐ[integralClosure Fq[X] K] K := FractionRing.algEquiv (integralClosure Fq[X] K) K
    letI : Algebra (FractionRing (Polynomial Fq)) (FractionRing (integralClosure Fq[X] K)) :=
      FractionRing.liftAlgebra (Polynomial Fq) (FractionRing (integralClosure Fq[X] K))
    have hSep : Algebra.IsSeparable (FractionRing (Polynomial Fq)) (FractionRing (integralClosure Fq[X] K)) := by
      refine Algebra.IsSeparable.of_equiv_equiv eA.symm.toRingEquiv eB.symm.toRingEquiv ?_
      apply IsFractionRing.ringHom_ext (A := Polynomial Fq) (K := RatFunc Fq)
      intro a
      simp only [RingHom.coe_comp, Function.comp_apply]
      change (algebraMap (FractionRing (Polynomial Fq)) (FractionRing (integralClosure Fq[X] K)))
          (eA.symm (algebraMap (Polynomial Fq) (RatFunc Fq) a)) =
        eB.symm (algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a))
      rw [eA.symm.commutes a]
      rw [FractionRing.algebraMap_liftAlgebra]
      rw [IsFractionRing.lift_algebraMap _ a]
      rw [show algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) = algebraMap (Polynomial Fq) K a from
        (IsScalarTower.algebraMap_apply (Polynomial Fq) (RatFunc Fq) K a).symm]
      rw [show algebraMap (Polynomial Fq) K a = algebraMap (integralClosure Fq[X] K) K (algebraMap (Polynomial Fq) (integralClosure Fq[X] K) a) from
        IsScalarTower.algebraMap_apply (Polynomial Fq) (integralClosure Fq[X] K) K a]
      rw [eB.symm.commutes]
      exact IsScalarTower.algebraMap_apply (Polynomial Fq) (integralClosure Fq[X] K)
        (FractionRing (integralClosure Fq[X] K)) a
    haveI hSepI : Algebra.IsSeparable (FractionRing (Polynomial Fq)) (FractionRing (integralClosure Fq[X] K)) := hSep
    have testI : Algebra.IsSeparable (FractionRing (Polynomial Fq)) (FractionRing (integralClosure Fq[X] K)) := hSepI
    refine ⟨differentIdeal (Polynomial Fq) (integralClosure Fq[X] K), ?_, ?_⟩
    · exact differentIdeal_ne_bot (A := Polynomial Fq) (B := integralClosure Fq[X] K)
    · intro π P hπne hP hPπ hπ2
      haveI : P.IsPrime := hP
      let p : Ideal (Polynomial Fq) := P.comap (algebraMap (Polynomial Fq) (integralClosure Fq[X] K))
      have hp_prime : p.IsPrime := by
        change (Ideal.comap (algebraMap (Polynomial Fq) (integralClosure Fq[X] K)) P).IsPrime
        exact Ideal.IsPrime.comap (f := algebraMap (Polynomial Fq) (integralClosure Fq[X] K)) (K := P)
      have hp_ne_bot : p ≠ ⊥ := by
        have hp_eq : p = Ideal.span {π} := hPπ
        rw [hp_eq]
        intro hbot
        apply hπne
        have hmem : π ∈ Ideal.span ({π} : Set Fq[X]) := Ideal.subset_span (Set.mem_singleton π)
        rw [hbot] at hmem
        simpa using hmem
      have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne_bot
      have hmap_eq : Ideal.map (algebraMap (Polynomial Fq) (integralClosure Fq[X] K)) p = Ideal.span {algebraMap (Polynomial Fq) (integralClosure Fq[X] K) π} := by
        have hp_eq : p = Ideal.span {π} := hPπ
        rw [hp_eq, Ideal.map_span, Set.image_singleton]
      have hle : Ideal.map (algebraMap (Polynomial Fq) (integralClosure Fq[X] K)) p ≤ P ^ 2 := by
        rw [hmap_eq]
        exact (Ideal.span_singleton_le_iff_mem (I := P ^ 2)).mpr hπ2
      have hPdiv : P ^ 2 ∣ Ideal.map (algebraMap (Polynomial Fq) (integralClosure Fq[X] K)) p := Ideal.dvd_iff_le.mpr hle
      have hpow := pow_sub_one_dvd_differentIdeal (Polynomial Fq) (B := integralClosure Fq[X] K) P 2 hp_ne_bot hPdiv
      have hpow' : P ∣ differentIdeal (Polynomial Fq) (integralClosure Fq[X] K) := by
        have h : P ^ (2 - 1) ∣ differentIdeal (Polynomial Fq) (integralClosure Fq[X] K) := hpow
        rwa [show 2 - 1 = 1 by norm_num, pow_one] at h
      exact Ideal.dvd_iff_le.mp hpow'

/-- **E13-unram-a2. A nonzero ideal of `O_K` meets `𝔽_q[θ]` nontrivially** (constant term of the
minimal polynomial of a nonzero element, `O_K` integral over `𝔽_q[θ]`). -/
theorem exists_mem_ideal_polynomial [FiniteDimensional (RatFunc Fq) K]
    (𝔇 : Ideal (integralClosure Fq[X] K)) (h𝔇 : 𝔇 ≠ ⊥) :
    ∃ δ : Fq[X], δ ≠ 0 ∧ algebraMap Fq[X] (integralClosure Fq[X] K) δ ∈ 𝔇 := by
  classical
  have hex : ∃ a ∈ 𝔇, a ≠ 0 := by
    by_contra h
    push_neg at h
    apply h𝔇
    exact (Submodule.eq_bot_iff 𝔇).mpr fun x hx => h x hx
  obtain ⟨a, haD, ha0⟩ := hex
  let x : K := a
  have hx0 : x ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hxint : IsIntegral Fq[X] x := (mem_integralClosure_iff Fq[X] K).mp a.2
  let p := minpoly Fq[X] x
  have hpmonic : p.Monic := minpoly.monic hxint
  have hpne : p ≠ 0 := minpoly.ne_zero hxint
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hc0
    have hX : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨q, hq⟩ := hX
    have hq0 : q ≠ 0 := by
      intro hq0
      exact hpne (by rw [hq, hq0, mul_zero])
    have hpmonic' : (Polynomial.X * q).Monic := by rwa [← hq]
    have hqmonic : q.Monic := Polynomial.monic_X.of_mul_monic_left hpmonic'
    have hqaeval : Polynomial.aeval x q = 0 := by
      have hpaeval : Polynomial.aeval x p = 0 := minpoly.aeval Fq[X] x
      rw [hq, map_mul, Polynomial.aeval_X] at hpaeval
      exact (mul_eq_zero.mp hpaeval).resolve_left hx0
    have hdeg := minpoly.min (A := Fq[X]) (x := x) hqmonic hqaeval
    have hlt : q.degree < p.degree := by
      rw [hq]
      have h := Polynomial.degree_lt_degree_mul_X hq0
      rwa [mul_comm q Polynomial.X] at h
    exact not_lt_of_ge hdeg hlt
  have haevalK : Polynomial.aeval x p = 0 := minpoly.aeval Fq[X] x
  have haevalB : Polynomial.aeval a p = 0 := by
    rw [← Subalgebra.coe_eq_zero, Polynomial.aeval_subalgebra_coe]
    exact haevalK
  have hdecomp : a * Polynomial.aeval a (Polynomial.divX p) +
      algebraMap Fq[X] (integralClosure Fq[X] K) (p.coeff 0) = 0 := by
    have h := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add p)
    have hleft : Polynomial.aeval a (Polynomial.X * Polynomial.divX p +
        Polynomial.C (p.coeff 0)) = a * Polynomial.aeval a (Polynomial.divX p) +
          algebraMap Fq[X] (integralClosure Fq[X] K) (p.coeff 0) := by
      rw [map_add, map_mul]
      simp [Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hleft, haevalB] at h
    exact h
  refine ⟨p.coeff 0, hp0, ?_⟩
  have hb : algebraMap Fq[X] (integralClosure Fq[X] K) (p.coeff 0)
      = -(a * Polynomial.aeval a (Polynomial.divX p)) := by
    linear_combination hdecomp
  rw [hb]
  exact 𝔇.neg_mem (𝔇.mul_mem_right _ haD)

/-- **E13-unram-a. A discriminant controls ramification.** There is `0 ≠ δ ∈ 𝔽_q[θ]` such that
`π ∤ δ` implies `π` unramified in `O_K` (take `δ` = discriminant of an `𝔽_q[θ]`-basis of `O_K`,
or a generator of `differentIdeal ∩ 𝔽_q[θ]`; Mathlib `Algebra.discr`,
`not_dvd_differentIdeal_iff`, `Ideal.ramificationIdx`). *asm*: E13-unram-a1, E13-unram-a2; if
`𝔇 ≤ P` then `δ ∈ P ∩ 𝔽_q[θ] = (π)`. -/
theorem exists_disc_unramified [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K] :
    ∃ δ : Fq[X], δ ≠ 0 ∧ ∀ π : Fq[X], Irreducible π → ¬ π ∣ δ →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
          algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2 := by
  obtain ⟨𝔇, h𝔇0, h𝔇⟩ := exists_ramification_ideal (Fq := Fq) (K := K)
  obtain ⟨δ, hδ0, hδ⟩ := exists_mem_ideal_polynomial (Fq := Fq) (K := K) 𝔇 h𝔇0
  refine ⟨δ, hδ0, fun π hπ hπδ P hP hPπ hram => ?_⟩
  have h𝔇P := h𝔇 π P hπ.ne_zero hP hPπ hram
  have hδP : algebraMap Fq[X] (integralClosure Fq[X] K) δ ∈ P := h𝔇P hδ
  have hδcomap : δ ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hδP
  rw [hPπ] at hδcomap
  exact hπδ (Ideal.mem_span_singleton.mp hδcomap)

/-- **E13-unram. Only finitely many primes ramify.** For `π` of large degree, `π ∉ P²` for every
`P` above `π` (ramified primes divide the different / discriminant; Mathlib
`differentIdeal`, `not_dvd_differentIdeal_iff`). *asm*: E13-unram-a and `deg π > deg δ`. -/
theorem eventually_unramified [FiniteDimensional (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K] :
    ∃ N₀ : ℕ, ∀ π : Fq[X], Irreducible π → N₀ ≤ π.natDegree →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
          algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_disc_unramified (Fq := Fq) (K := K)
  refine ⟨δ.natDegree + 1, fun π hπ hdeg P hP hPπ => ?_⟩
  refine hδ π hπ ?_ P hP hPπ
  intro hdvd
  have := Polynomial.natDegree_le_of_dvd hdvd hδ0
  omega

/-- **E13-const-a. Constants have a common exponent.** There is `F ≥ 1` with `y^{q^F} = y` for
every constant `y` of `K`: if `y^{q^m} = y`, the field `𝔽_q(y)` has degree `≤ [K:k]` over `𝔽_q`
(an irreducible polynomial over `𝔽_q` stays irreducible over `𝔽_q(θ)`), so `F = ([K:k])!` works. -/
theorem exists_constant_exponent [FiniteDimensional (RatFunc Fq) K] :
    ∃ F : ℕ, 1 ≤ F ∧ ∀ y : K, (∃ m ≥ 1, y ^ (Fintype.card Fq ^ m) = y) →
      y ^ (Fintype.card Fq ^ F) = y := by
    classical
    letI : Algebra Fq K := RingHom.toAlgebra ((algebraMap Fq[X] K).comp (algebraMap Fq Fq[X]))
    haveI : IsScalarTower Fq Fq[X] K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower Fq (RatFunc Fq) K :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        change (algebraMap Fq[X] K) (algebraMap Fq Fq[X] c) =
          (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) c)
        rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
        congr 1)
    let n := Module.finrank (RatFunc Fq) K
    refine ⟨n.factorial, Nat.factorial_pos n, fun y hy => ?_⟩
    obtain ⟨m, hm1, hym⟩ := hy
    have hy_int_Fq : IsIntegral Fq y := by
      refine ⟨(X : Fq[X]) ^ (Fintype.card Fq ^ m) - (X : Fq[X]), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub (by
          rw [Polynomial.degree_X]
          have hN : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow (by omega) Fintype.one_lt_card
          exact_mod_cast hN)
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, hym, sub_self]
    let f := minpoly Fq y
    have hf_irr : Irreducible f := minpoly.irreducible hy_int_Fq
    have hf_monic : f.Monic := minpoly.monic hy_int_Fq
    have hf_aeval : Polynomial.aeval y f = 0 := minpoly.aeval Fq y
    have hroot_poly : Polynomial.aeval y ((X : Fq[X]) ^ (Fintype.card Fq ^ m) - (X : Fq[X])) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        hym, sub_self]
    have hdvd_pow : f ∣ (X : Fq[X]) ^ (Fintype.card Fq ^ m) - (X : Fq[X]) := minpoly.dvd Fq y hroot_poly
    have hdvd_m : f.natDegree ∣ m := by
      have h : f ∣ (X : Fq[X]) ^ Nat.card Fq ^ m - (X : Fq[X]) := by
        rwa [Nat.card_eq_fintype_card]
      exact (Irreducible.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hf_irr h)
    -- irreducibility over RatFunc
    let f' : Polynomial (Polynomial Fq) := f.map (algebraMap Fq (Polynomial Fq))
    have hf'_monic : f'.Monic := hf_monic.map _
    have hf'_irr : Irreducible f' := by
      refine Polynomial.Monic.irreducible_of_irreducible_map
        (φ := Polynomial.evalRingHom (0 : Fq)) f' hf'_monic ?_
      have hmap : Polynomial.map (Polynomial.evalRingHom (0 : Fq)) f' = f := by
        ext n
        simp [f', Polynomial.coeff_map]
      rw [hmap]
      exact hf_irr
    let g : Polynomial (RatFunc Fq) := f.map (algebraMap Fq (RatFunc Fq))
    have hg_irr : Irreducible g := by
      have h := (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
        (R := Polynomial Fq) (K := RatFunc Fq) (p := f') hf'_monic).mp hf'_irr
      convert h using 1
      ext n
      simp [g, f', Polynomial.coeff_map]
    have hg_monic : g.Monic := hf_monic.map _
    have hg_root : Polynomial.aeval y g = 0 := by
      rw [Polynomial.aeval_def]
      rw [show g = Polynomial.map (algebraMap Fq (RatFunc Fq)) f from rfl]
      rw [Polynomial.eval₂_map]
      rw [show (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)) = algebraMap Fq K from
        (IsScalarTower.algebraMap_eq Fq (RatFunc Fq) K).symm]
      exact hf_aeval
    have hg_eq : g = minpoly (RatFunc Fq) y :=
      minpoly.eq_of_irreducible_of_monic hg_irr hg_root hg_monic
    have hg_deg : g.natDegree = f.natDegree := by
      rw [show g = Polynomial.map (algebraMap Fq (RatFunc Fq)) f from rfl]
      exact Polynomial.natDegree_map _
    have hy_int_R : IsIntegral (RatFunc Fq) y := IsIntegral.of_finite (RatFunc Fq) y
    let S : IntermediateField (RatFunc Fq) K := IntermediateField.adjoin (RatFunc Fq) {y}
    have hS_finrank : Module.finrank (RatFunc Fq) ↥S = f.natDegree := by
      have h := IntermediateField.adjoin.finrank (K := RatFunc Fq) (x := y) hy_int_R
      rw [← hg_eq, hg_deg] at h
      exact h
    have hS_le_n : Module.finrank (RatFunc Fq) ↥S ≤ n := by
      have hle : S ≤ (⊤ : IntermediateField (RatFunc Fq) K) := le_top
      have h := IntermediateField.finrank_le_of_le_right (K := RatFunc Fq) (L := K) hle
      simpa [n] using h
    have hd_pos : 0 < f.natDegree := minpoly.natDegree_pos hy_int_Fq
    have hd_le_n : f.natDegree ≤ n := by
      rw [← hS_finrank]
      exact hS_le_n
    have hd_dvd_fact : f.natDegree ∣ n.factorial := Nat.dvd_factorial hd_pos hd_le_n
    have hdvd_pow_F : f ∣ (X : Fq[X]) ^ (Fintype.card Fq ^ n.factorial) - (X : Fq[X]) := by
      have h2 : f ∣ (X : Fq[X]) ^ Nat.card Fq ^ n.factorial - (X : Fq[X]) :=
        (Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X
          (k := Fq) (n := n.factorial) (f := f) hf_irr).mp hd_dvd_fact
      rwa [Nat.card_eq_fintype_card] at h2
    have hroot_F : Polynomial.aeval y ((X : Fq[X]) ^ (Fintype.card Fq ^ n.factorial) - (X : Fq[X])) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd_pow_F hf_aeval
    rw [map_sub, map_pow, Polynomial.aeval_X] at hroot_F
    exact sub_eq_zero.mp hroot_F

/-- Helper (E13-const-b): in characteristic `p`, `(-1)^(p^e) = -1`. -/
lemma neg_one_pow_prime_pow_const {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (e : ℕ) : (-1 : L) ^ (p ^ e) = -1 := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ, pow_mul, ih]
      rcases (Fact.out : p.Prime).eq_two_or_odd' with hp2 | hpodd
      · subst hp2
        rw [show (-1 : L) = 1 by rw [neg_one_eq_one_iff]; exact ringChar.eq L 2, one_pow]
      · exact Odd.neg_one_pow hpodd

/-- Helper (E13-const-b): in characteristic `p`, `(-z)^(p^e) = -z^(p^e)`. -/
lemma neg_pow_prime_pow_const {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (z : L) (e : ℕ) : (-z) ^ (p ^ e) = - z ^ (p ^ e) := by
  rw [neg_pow, neg_one_pow_prime_pow_const e]
  ring

/-- **E13-const-b. `σ` is a power of Frobenius on the constants.** By E13-const-a the constants
form a finite field `𝔽_{q^f}` (roots of `X^{q^F} − X`); `σ` restricts to an `𝔽_q`-automorphism of
it, and `Gal(𝔽_{q^f}/𝔽_q)` is generated by `x ↦ x^q`. -/
theorem exists_frobenius_power_on_constants [FiniteDimensional (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K) :
    ∃ n₀ : ℕ, ∀ y : K, (∃ m ≥ 1, y ^ (Fintype.card Fq ^ m) = y) →
      σ y = y ^ (Fintype.card Fq ^ n₀) := by
    classical
    letI : Algebra Fq K := RingHom.toAlgebra ((algebraMap Fq[X] K).comp (algebraMap Fq Fq[X]))
    haveI : IsScalarTower Fq Fq[X] K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower Fq (RatFunc Fq) K :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        change (algebraMap Fq[X] K) (algebraMap Fq Fq[X] c) =
          (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) c)
        rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
        congr 1)
    obtain ⟨p, hcp, n, hpn, hcard⟩ := FiniteField.card' Fq
    haveI : Fact p.Prime := ⟨hpn⟩
    haveI : CharP Fq p := hcp
    have h_inj_FqX_Rat : Function.Injective (algebraMap Fq[X] (RatFunc Fq)) :=
      IsFractionRing.injective Fq[X] (RatFunc Fq)
    have h_inj_Rat_K : Function.Injective (algebraMap (RatFunc Fq) K) :=
      RingHom.injective (algebraMap (RatFunc Fq) K)
    have h_inj_Fq_K : Function.Injective (algebraMap Fq K) := by
      have hfact : (algebraMap Fq K) =
          (algebraMap (RatFunc Fq) K).comp
            ((algebraMap Fq[X] (RatFunc Fq)).comp (algebraMap Fq Fq[X])) := by
        rw [show (algebraMap Fq K) = (algebraMap Fq[X] K).comp (algebraMap Fq Fq[X]) from rfl]
        rw [IsScalarTower.algebraMap_eq Fq[X] (RatFunc Fq) K]
        rfl
      have hC : Function.Injective (algebraMap Fq Fq[X]) := by
        intro a b h
        have := congrArg (fun q : Polynomial Fq => Polynomial.eval (0 : Fq) q) h
        simpa using this
      rw [hfact]
      exact h_inj_Rat_K.comp (h_inj_FqX_Rat.comp hC)
    haveI : CharP K p := charP_of_injective_algebraMap h_inj_Fq_K p
    obtain ⟨F, hF1, hF⟩ := exists_constant_exponent (Fq := Fq) (K := K)
    let Q : ℕ := Fintype.card Fq ^ F
    let e : ℕ := (n : ℕ) * F
    have hQe : Q = p ^ e := by
      dsimp [Q, e]
      rw [hcard, ← pow_mul]
    have hQpos : 0 < Q := by
      have hq : 0 < Fintype.card Fq := Fintype.card_pos
      exact pow_pos hq F
    have hQne : Q ≠ 0 := Nat.ne_of_gt hQpos
    let S : Subfield K :=
      { carrier := {y | y ^ Q = y}
        mul_mem' := fun {x y} hx hy => by
          change (x * y) ^ Q = x * y
          rw [mul_pow, hx, hy]
        one_mem' := by change (1 : K) ^ Q = 1; rw [one_pow]
        add_mem' := fun {x y} hx hy => by
          change (x + y) ^ Q = x + y
          have hx' : x ^ p ^ e = x := by rwa [← hQe]
          have hy' : y ^ p ^ e = y := by rwa [← hQe]
          rw [hQe, add_pow_char_pow x y p e, hx', hy']
        zero_mem' := by change (0 : K) ^ Q = 0; exact zero_pow hQne
        neg_mem' := fun {x} hx => by
          change (-x) ^ Q = -x
          rw [hQe, neg_pow_prime_pow_const x e]
          have hx' : x ^ p ^ e = x := by rwa [← hQe]
          rw [hx']
        inv_mem' := fun {x} hx => by
          change x⁻¹ ^ Q = x⁻¹
          rw [inv_pow, hx] }
    have hFq_mem : ∀ c : Fq, algebraMap Fq K c ∈ S := by
      intro c
      change (algebraMap Fq K c) ^ Q = algebraMap Fq K c
      have hc1 : (algebraMap Fq K c) ^ Fintype.card Fq = algebraMap Fq K c := by
        rw [← map_pow]
        congr 1
        exact FiniteField.pow_card c
      exact hF (algebraMap Fq K c) ⟨1, le_rfl, by simpa using hc1⟩
    let incS : Fq →+* S := (algebraMap Fq K).codRestrict S hFq_mem
    letI : Algebra Fq S := incS.toAlgebra
    have hpoly_ne : (Polynomial.X ^ Q - Polynomial.X : Polynomial K) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow (by omega : F ≠ 0) Fintype.one_lt_card)
    have hfin_roots : {x : K | (Polynomial.X ^ Q - Polynomial.X : Polynomial K).IsRoot x}.Finite :=
      Polynomial.finite_setOf_isRoot hpoly_ne
    have hS_subset : (S : Set K) ⊆
        {x : K | (Polynomial.X ^ Q - Polynomial.X : Polynomial K).IsRoot x} := by
      intro y hy
      change Polynomial.eval y (Polynomial.X ^ Q - Polynomial.X) = 0
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hy
    have hfinS : (S : Set K).Finite := hfin_roots.subset hS_subset
    haveI : Finite ↥S := Set.Finite.to_subtype hfinS
    have hSσ : ∀ y : K, y ∈ S → σ y ∈ S := by
      intro y hy
      change (σ y) ^ Q = σ y
      rw [show (σ y) ^ Q = σ (y ^ Q) from (map_pow σ y Q).symm, hy]
    have hSσ_symm : ∀ y : K, y ∈ S → σ.symm y ∈ S := by
      intro y hy
      change (σ.symm y) ^ Q = σ.symm y
      rw [show (σ.symm y) ^ Q = σ.symm (y ^ Q) from (map_pow σ.symm y Q).symm, hy]
    have hσ_fix : ∀ c : Fq, σ (algebraMap Fq K c) = algebraMap Fq K c := by
      intro c
      rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K c]
      exact σ.commutes _
    let τ : ↥S ≃ₐ[Fq] ↥S :=
      { toFun := fun y => ⟨σ y.1, hSσ y.1 y.2⟩
        invFun := fun y => ⟨σ.symm y.1, hSσ_symm y.1 y.2⟩
        left_inv := fun y => Subtype.ext (σ.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1)
        map_mul' := fun x y => Subtype.ext (map_mul σ x.1 y.1)
        map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1)
        commutes' := fun c => by
          apply Subtype.ext
          change σ (algebraMap Fq K c) = algebraMap Fq K c
          exact hσ_fix c }
    obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow Fq p ↥S τ
    refine ⟨i, fun y hy => ?_⟩
    have hyS : y ∈ S := by
      change y ^ Q = y
      exact hF y hy
    have hτ := hi ⟨y, hyS⟩
    have hK : σ y = (⟨y, hyS⟩ : ↥S) ^ (Nat.card Fq ^ i) := by
      exact congrArg Subtype.val hτ
    simpa using hK

/-- **E13-const. `σ` acts on constants as a power of Frobenius.** The constants of `K` (roots of
some `y^{q^m} = y`) form a finite field `𝔽_{q^f}` with `f ≤ [K:k]`; `σ` restricts to
`y ↦ y^{q^{n₀}}` on it, hence acts as `y ↦ y^{q^N}` for every `N ≡ n₀ (mod f)`. *asm*: E13-const-a/b with `f₀ = F`. -/
theorem exists_frobenius_progression [FiniteDimensional (RatFunc Fq) K] (σ : K ≃ₐ[RatFunc Fq] K) :
    ∃ n₀ f₀ : ℕ, 1 ≤ f₀ ∧ ∀ N, N % f₀ = n₀ % f₀ →
      ∀ y : K, (∃ m ≥ 1, y ^ (Fintype.card Fq ^ m) = y) → σ y = y ^ (Fintype.card Fq ^ N) := by
  obtain ⟨F, hF1, hF⟩ := exists_constant_exponent (Fq := Fq) (K := K)
  obtain ⟨n₀, hn₀⟩ := exists_frobenius_power_on_constants (Fq := Fq) (K := K) σ
  refine ⟨n₀, F, hF1, fun N hN y hy => ?_⟩
  have hyF : y ^ (Fintype.card Fq ^ F) = y := hF y hy
  have hshift : ∀ k : ℕ,
      y ^ (Fintype.card Fq ^ (k + F)) = y ^ (Fintype.card Fq ^ k) := by
    intro k
    induction k with
    | zero => simpa using hyF
    | succ k ih =>
      calc y ^ (Fintype.card Fq ^ (k + 1 + F))
          = y ^ (Fintype.card Fq ^ ((k + F) + 1)) := by
              rw [show k + 1 + F = (k + F) + 1 by omega]
        _ = (y ^ (Fintype.card Fq ^ (k + F))) ^ Fintype.card Fq := by
              rw [pow_succ, ← pow_mul]
        _ = (y ^ (Fintype.card Fq ^ k)) ^ Fintype.card Fq := by rw [ih]
        _ = y ^ (Fintype.card Fq ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  have hperiod : ∀ m r : ℕ,
      y ^ (Fintype.card Fq ^ (F * m + r)) = y ^ (Fintype.card Fq ^ r) := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih =>
      calc y ^ (Fintype.card Fq ^ (F * (m + 1) + r))
          = y ^ (Fintype.card Fq ^ ((F * m + r) + F)) := by
              rw [show F * (m + 1) + r = (F * m + r) + F by ring]
        _ = y ^ (Fintype.card Fq ^ (F * m + r)) := hshift (F * m + r)
        _ = y ^ (Fintype.card Fq ^ r) := ih
  have hN1 : y ^ (Fintype.card Fq ^ N) = y ^ (Fintype.card Fq ^ (N % F)) := by
    conv_lhs => rw [← Nat.div_add_mod N F]
    exact hperiod (N / F) (N % F)
  have hN2 : y ^ (Fintype.card Fq ^ n₀) = y ^ (Fintype.card Fq ^ (N % F)) := by
    conv_lhs => rw [← Nat.div_add_mod n₀ F]
    rw [hN.symm]
    exact hperiod (n₀ / F) (N % F)
  rw [hn₀ y hy]
  exact hN2.trans hN1.symm

/-! ### Local analysis at one prime -/

/-- **E13c-0a. `T = [N]` is a uniformizer at unramified `P` above `π`, `deg π = N`.** `π ∣ [N]`
(F1), `[N]` squarefree (F2), so `[N] = π·w` with `π ∤ w`, hence `w ∉ P`. -/
theorem bracket_mem_not_mem_sq [IsDedekindDomain (integralClosure Fq[X] K)] (N : ℕ) (hN : 1 ≤ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hun : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2) :
    algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket Fq N) ∈ P ∧
      algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket Fq N) ∉ P ^ 2 := by
  have hπ : π ∣ Carlitz.bracket Fq N := (irreducible_dvd_bracket_iff N hN hm hi).mpr (by rw [hd])
  obtain ⟨w, hw⟩ := hπ
  have hnw : ¬ π ∣ w := fun h =>
    hi.not_isUnit ((bracket_squarefree (Fq := Fq) N hN) π (hw ▸ mul_dvd_mul_left π h))
  have hπP : algebraMap Fq[X] (integralClosure Fq[X] K) π ∈ P := by
    have : π ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
      rw [hPπ]; exact Ideal.mem_span_singleton_self π
    exact this
  have hwP : algebraMap Fq[X] (integralClosure Fq[X] K) w ∉ P := fun h => hnw (by
    have : w ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := h
    rwa [hPπ, Ideal.mem_span_singleton] at this)
  refine ⟨?_, fun hsq => ?_⟩
  · rw [hw, map_mul]; exact P.mul_mem_right _ hπP
  · rw [hw, map_mul] at hsq
    have hinj : Function.Injective (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
      intro a b hab
      have h1 : algebraMap Fq[X] K a = algebraMap Fq[X] K b := congrArg Subtype.val hab
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K a,
        IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K b] at h1
      exact IsFractionRing.injective Fq[X] (RatFunc Fq) ((algebraMap (RatFunc Fq) K).injective h1)
    have hP0 : P ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mem_bot] at hπP
      exact hi.ne_zero (hinj (hπP.trans (map_zero _).symm))
    haveI hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 ‹P.IsPrime›
    obtain ⟨u, t, ht, hut⟩ := hmax.exists_inv hwP
    apply hun
    have e : algebraMap Fq[X] (integralClosure Fq[X] K) π =
        u * (algebraMap Fq[X] (integralClosure Fq[X] K) π *
          algebraMap Fq[X] (integralClosure Fq[X] K) w) +
          algebraMap Fq[X] (integralClosure Fq[X] K) π * t := by
      calc algebraMap Fq[X] (integralClosure Fq[X] K) π
          = algebraMap Fq[X] (integralClosure Fq[X] K) π * (u * algebraMap Fq[X] (integralClosure Fq[X] K) w + t) := by
            rw [hut, mul_one]
        _ = _ := by ring
    rw [e]
    exact (P ^ 2).add_mem ((P ^ 2).mul_mem_left _ hsq)
      (by rw [pow_two]; exact Ideal.mul_mem_mul hπP ht)

/-- **E13c-0b. `U` is a unit at `P`.** `U ≡ π′ (mod π)` (S4e `prod_Tpow_sub_modEq_derivative`) and
`π ∤ π′` (`π` separable: irreducible over a finite field). -/
theorem U_not_mem (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π}) :
    algebraMap Fq[X] (integralClosure Fq[X] K)
      (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j)) ∉ P := by
  intro hmem
  have h1 : (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j)) ∈
      P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hmem
  rw [hPπ, Ideal.mem_span_singleton] at h1
  have h2 := prod_Tpow_sub_modEq_derivative (Fq := Fq) N hN hm hi hd
  have h3 : π ∣ derivative π := by
    have := dvd_sub h1 h2
    simpa using this
  have hsep : IsCoprime π (derivative π) := PerfectField.separable_of_irreducible hi
  exact hi.not_isUnit (hsep.isUnit_of_dvd' (dvd_refl π) h3)

/-- Helper (E13c-2): the maximal-ideal predicate is closed under subtraction. -/
theorem inPrime_sub' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x y : K}
    (hx : InPrime P x) (hy : InPrime P y) : InPrime P (x - y) := by
  rw [sub_eq_add_neg]; exact inPrime_add hx (inPrime_neg hy)

/-- Helper (E13c-2): finite sums of elements of the maximal ideal stay in it. -/
theorem inPrime_sum' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {ι : Type*} (s : Finset ι)
    (f : ι → K) (h : ∀ i ∈ s, InPrime P (f i)) : InPrime P (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (InPrime P) (fun _ _ hx hy => inPrime_add hx hy) inPrime_zero h

/-- Helper (E13c-2): elements of the maximal ideal are integral. -/
theorem integralAt_of_inPrime {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (h : InPrime P x) : IntegralAt P x := by
  obtain ⟨a, b, -, hb, hbx⟩ := h
  exact ⟨a, b, hb, hbx⟩

/-- Helper (E13c-2): an element of `P` lies in the maximal ideal at `P`. -/
theorem inPrime_of_mem {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (T : integralClosure Fq[X] K) (hT : T ∈ P) : InPrime P (T : K) :=
  ⟨T, 1, hT, fun h => (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h), by simp⟩

/-- Helper (E13c-2): elements of `O_K` are integral at `P`. -/
theorem integralAt_of_mem {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (T : integralClosure Fq[X] K) : IntegralAt P (T : K) :=
  ⟨T, 1, fun h => (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h), by simp⟩

/-- Helper (E13c-2): positive powers of elements of the maximal ideal stay in it. -/
theorem inPrime_pow' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K} (hx : InPrime P x)
    {n : ℕ} (hn : 1 ≤ n) : InPrime P (x ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  exact inPrime_mul_left (integralAt_pow (integralAt_of_inPrime hx) k) hx

/-- Helper (E13c-1): `-1` is integral at `P`. -/
theorem integralAt_neg_one' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] :
    IntegralAt P (-1 : K) :=
  ⟨-1, 1, fun h => (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h), by simp⟩

/-- Helper (E13c-1): `0` is integral at `P`. -/
theorem integralAt_zero' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] :
    IntegralAt P (0 : K) :=
  ⟨0, 1, fun h => (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr h), by simp⟩

/-- Helper (E13c-1): finite sums of integral elements are integral. -/
theorem integralAt_sum' {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {ι : Type*}
    (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IntegralAt P (f i)) : IntegralAt P (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (IntegralAt P) (fun _ _ hx hy => integralAt_add hx hy) integralAt_zero' h

/-- Helper (E13c-1): a nonzero-in-`P`-squared element `T ∈ P ∖ P²` is nonzero in `K`. -/
theorem coe_ne_zero_of_not_mem_sq {P : Ideal (integralClosure Fq[X] K)}
    (T : integralClosure Fq[X] K) (hT2 : T ∉ P ^ 2) : (T : K) ≠ 0 := by
  intro h
  apply hT2
  have : T = 0 := Subtype.ext h
  rw [this]; exact Ideal.zero_mem _

/-- **E13c-1. Leading term of one expansion.** With `T ∈ P ∖ P²`, `U` a unit at `P`, `V_h`
integral, `V_h^e ≡ H_h`, and `H_h ∈ 𝔪_P` for `h < h₀`: `T^{e−h₀}·X ≡ (−1)^{h₀} U^{−e} H_{h₀}`,
where `X = Σ_{h<e} (−1)^h U^{−e} V_h^e / T^{e−h}`. Terms `h > h₀` carry a factor `T`; terms `h < h₀`
have `V_h^e ∈ 𝔪_P`, so `V_h^e/T^e` is integral (S4c `integralAt_pow_div_of_inPrime`). -/
theorem inPrime_shifted_expansion [IsDedekindDomain (integralClosure Fq[X] K)]
    [IsFractionRing (integralClosure Fq[X] K) K] (p m : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (hP : P ≠ ⊥)
    (T : integralClosure Fq[X] K) (hT : T ∈ P) (hT2 : T ∉ P ^ 2) (U : K)
    (hU : IntegralAt P U) (hU' : IntegralAt P U⁻¹) (V H : ℕ → K)
    (hV : ∀ h < p ^ m, IntegralAt P (V h)) (hVH : ∀ h < p ^ m, InPrime P (V h ^ (p ^ m) - H h))
    (h₀ : ℕ) (hh₀ : h₀ < p ^ m) (hlow : ∀ h < h₀, InPrime P (H h)) :
    InPrime P ((T : K) ^ (p ^ m - h₀) *
        (∑ h ∈ Finset.range (p ^ m), (-1) ^ h * U⁻¹ ^ (p ^ m) * V h ^ (p ^ m) / (T : K) ^ (p ^ m - h)) -
      (-1) ^ h₀ * U⁻¹ ^ (p ^ m) * H h₀) := by
  classical
  have hTK : (T : K) ≠ 0 := coe_ne_zero_of_not_mem_sq (P := P) T hT2
  have hTk : InPrime P (T : K) := inPrime_of_mem T hT
  set e := p ^ m with he
  let g : ℕ → K := fun h => (T : K) ^ (e - h₀) * ((-1) ^ h * U⁻¹ ^ e * V h ^ e / (T : K) ^ (e - h))
  let c : ℕ → K := fun h => if h = h₀ then (-1) ^ h₀ * U⁻¹ ^ e * H h₀ else 0
  have hsum : (T : K) ^ (e - h₀) *
      (∑ h ∈ Finset.range e, (-1) ^ h * U⁻¹ ^ e * V h ^ e / (T : K) ^ (e - h)) -
      (-1) ^ h₀ * U⁻¹ ^ e * H h₀ = ∑ h ∈ Finset.range e, (g h - c h) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    simp only [c]
    rw [Finset.sum_ite_eq' (Finset.range e) h₀ (fun _ => (-1) ^ h₀ * U⁻¹ ^ e * H h₀)]
    simp [Finset.mem_range, hh₀]
  rw [hsum]
  refine inPrime_sum' _ _ fun h hh => ?_
  have hh' : h < e := Finset.mem_range.mp hh
  have hVint : IntegralAt P (V h ^ e) := integralAt_pow (hV h hh') e
  have hconst : IntegralAt P ((-1) ^ h * U⁻¹ ^ e) :=
    integralAt_mul (integralAt_pow integralAt_neg_one' h) (integralAt_pow hU' _)
  rcases lt_trichotomy h h₀ with hlt | heq | hgt
  · -- `h < h₀`: `V_h^e ∈ 𝔪`, so `V_h^e / T^e` is integral and a positive power of `T` remains
    have hc : c h = 0 := by simp only [c, if_neg hlt.ne]
    rw [hc, sub_zero]
    have hVe : InPrime P (V h ^ e) := by
      have := inPrime_add (hVH h hh') (hlow h hlt)
      simpa using this
    have hdiv := integralAt_pow_div_of_inPrime p m P hP T hT hT2 (V h) hVe
    have hid : g h = ((-1) ^ h * U⁻¹ ^ e) * (V h ^ e / (T : K) ^ e) * (T : K) ^ (e - h₀ + h) := by
      have h1 : (T : K) ^ e = (T : K) ^ (e - h) * (T : K) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hh'.le]
      simp only [g]
      rw [h1, pow_add]
      field_simp
    rw [hid]
    have := inPrime_mul_left (integralAt_mul hconst hdiv) (inPrime_pow' hTk (show 1 ≤ e - h₀ + h by omega))
    exact this
  · -- `h = h₀`
    subst heq
    have hc : c h = (-1) ^ h * U⁻¹ ^ e * H h := by simp only [c, if_pos rfl]
    rw [hc]
    have hid : g h - (-1) ^ h * U⁻¹ ^ e * H h = ((-1) ^ h * U⁻¹ ^ e) * (V h ^ e - H h) := by
      simp only [g]
      field_simp
    rw [hid]
    exact inPrime_mul_left hconst (hVH h hh')
  · -- `h > h₀`: an extra factor `T^{h-h₀}`
    have hc : c h = 0 := by simp only [c, if_neg hgt.ne']
    rw [hc, sub_zero]
    have hid : g h = ((-1) ^ h * U⁻¹ ^ e * V h ^ e) * (T : K) ^ (h - h₀) := by
      have h1 : (T : K) ^ (e - h₀) = (T : K) ^ (e - h) * (T : K) ^ (h - h₀) := by
        rw [← pow_add]; congr 1; omega
      simp only [g]
      rw [h1]
      field_simp
    rw [hid]
    exact inPrime_mul_left (integralAt_mul hconst hVint) (inPrime_pow' hTk (show 1 ≤ h - h₀ by omega))

/-- **E13c-1'. No pole when all jets vanish at `P`.** Same setting, `H_h ∈ 𝔪_P` for all `h < e`:
the expansion is integral. -/
theorem integralAt_expansion [IsDedekindDomain (integralClosure Fq[X] K)]
    [IsFractionRing (integralClosure Fq[X] K) K] (p m : ℕ) [Fact p.Prime] [CharP K p]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (hP : P ≠ ⊥)
    (T : integralClosure Fq[X] K) (hT : T ∈ P) (hT2 : T ∉ P ^ 2) (U : K)
    (hU : IntegralAt P U) (hU' : IntegralAt P U⁻¹) (V H : ℕ → K)
    (hV : ∀ h < p ^ m, IntegralAt P (V h)) (hVH : ∀ h < p ^ m, InPrime P (V h ^ (p ^ m) - H h))
    (hall : ∀ h < p ^ m, InPrime P (H h)) :
    IntegralAt P
      (∑ h ∈ Finset.range (p ^ m), (-1) ^ h * U⁻¹ ^ (p ^ m) * V h ^ (p ^ m) / (T : K) ^ (p ^ m - h)) := by
  have hTK : (T : K) ≠ 0 := coe_ne_zero_of_not_mem_sq (P := P) T hT2
  refine integralAt_sum' _ _ fun h hh => ?_
  have hh' : h < p ^ m := Finset.mem_range.mp hh
  have hVe : InPrime P (V h ^ (p ^ m)) := by
    have := inPrime_add (hVH h hh') (hall h hh')
    simpa using this
  have hdiv := integralAt_pow_div_of_inPrime p m P hP T hT hT2 (V h) hVe
  have e : (-1) ^ h * U⁻¹ ^ (p ^ m) * V h ^ (p ^ m) / (T : K) ^ (p ^ m - h) =
      (-1) ^ h * U⁻¹ ^ (p ^ m) * (T : K) ^ h * (V h ^ (p ^ m) / (T : K) ^ (p ^ m)) := by
    have hle : h ≤ p ^ m := hh'.le
    have : (T : K) ^ (p ^ m) = (T : K) ^ (p ^ m - h) * (T : K) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this]
    field_simp
  rw [e]
  exact integralAt_mul (integralAt_mul (integralAt_mul (integralAt_pow integralAt_neg_one' h)
    (integralAt_pow hU' _)) (integralAt_pow (integralAt_of_mem T) h)) hdiv

/-- **E13c-2. Collision of leading terms.** If `Σ_{i∈I} Xᵢ^{p^i}` is integral, `Xᵢ` is integral
for `i ∉ J₀`, and `T^{e−hᵢ} Xᵢ ≡ Leadᵢ` (integral) for `i ∈ J₀`, then the leading terms of maximal
pole order `M = max p^i(e − hᵢ)` cancel: `Σ_{i∈J} Leadᵢ^{p^i} ∈ 𝔪_P`, `J` the indices attaining
`M`. Multiply the sum by `T^M`; use `(a + t)^{p^i} = a^{p^i} + t^{p^i}`. -/
theorem inPrime_collision (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (T : integralClosure Fq[X] K) (hT : T ∈ P)
    (I J₀ : Finset ℕ) (hJ₀ : J₀ ⊆ I) (hne : J₀.Nonempty) (X Lead : ℕ → K) (hf : ℕ → ℕ)
    (hhf : ∀ i ∈ J₀, hf i < e)
    (hlead : ∀ i ∈ J₀, InPrime P ((T : K) ^ (e - hf i) * X i - Lead i))
    (hLint : ∀ i ∈ J₀, IntegralAt P (Lead i))
    (hint : ∀ i ∈ I, i ∉ J₀ → IntegralAt P (X i))
    (hsum : IntegralAt P (∑ i ∈ I, X i ^ (p ^ i))) :
    InPrime P (∑ i ∈ J₀.filter (fun i => p ^ i * (e - hf i) = J₀.sup (fun i => p ^ i * (e - hf i))),
      Lead i ^ (p ^ i)) := by
  classical
  set M := J₀.sup (fun i => p ^ i * (e - hf i)) with hM
  obtain ⟨i₀, hi₀, hMi₀⟩ := Finset.exists_mem_eq_sup J₀ hne (fun i => p ^ i * (e - hf i))
  have hpos : ∀ i, 1 ≤ p ^ i := fun i => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hM1 : 1 ≤ M := by
    rw [hM, hMi₀]
    exact Nat.mul_pos (hpos i₀) (by have := hhf i₀ hi₀; omega)
  have hTk : InPrime P (T : K) := inPrime_of_mem T hT
  have hTM : InPrime P ((T : K) ^ M) := inPrime_pow' hTk hM1
  let Y : ℕ → K := fun i => (T : K) ^ M * X i ^ (p ^ i)
  let c : ℕ → K := fun i => if p ^ i * (e - hf i) = M then Lead i ^ (p ^ i) else 0
  have hJ : ∑ i ∈ J₀.filter (fun i => p ^ i * (e - hf i) = M), Lead i ^ (p ^ i) = ∑ i ∈ J₀, c i := by
    rw [Finset.sum_filter]
  -- terms outside `J₀`
  have hout : ∀ i ∈ I \ J₀, InPrime P (Y i) := by
    intro i hi
    have hiI : i ∈ I ∧ i ∉ J₀ := Finset.mem_sdiff.mp hi
    have := inPrime_mul_left (integralAt_pow (hint i hiI.1 hiI.2) (p ^ i)) hTM
    simpa only [Y, mul_comm] using this
  -- terms in `J₀`
  have hin : ∀ i ∈ J₀, InPrime P (Y i - c i) := by
    intro i hi
    have hle : p ^ i * (e - hf i) ≤ M := Finset.le_sup (f := fun i => p ^ i * (e - hf i)) hi
    have hdiff : InPrime P (((T : K) ^ (e - hf i) * X i) ^ (p ^ i) - Lead i ^ (p ^ i)) := by
      rw [← sub_pow_char_pow]
      exact inPrime_pow' (hlead i hi) (hpos i)
    have hYeq : Y i = (T : K) ^ (M - p ^ i * (e - hf i)) * ((T : K) ^ (e - hf i) * X i) ^ (p ^ i) := by
      show (T : K) ^ M * X i ^ (p ^ i) = _
      rw [mul_pow, ← pow_mul, mul_comm (e - hf i) (p ^ i), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle]
    by_cases heq : p ^ i * (e - hf i) = M
    · have hc : c i = Lead i ^ (p ^ i) := by simp only [c, if_pos heq]
      rw [hc, hYeq, heq, Nat.sub_self, pow_zero, one_mul]
      exact hdiff
    · have hc : c i = 0 := by simp only [c, if_neg heq]
      rw [hc, sub_zero, hYeq]
      have hd : 1 ≤ M - p ^ i * (e - hf i) := by omega
      have hint' : IntegralAt P (((T : K) ^ (e - hf i) * X i) ^ (p ^ i)) := by
        have h1 := integralAt_add (integralAt_of_inPrime hdiff) (integralAt_pow (hLint i hi) (p ^ i))
        simpa using h1
      have := inPrime_mul_left hint' (inPrime_pow' hTk hd)
      simpa only [mul_comm] using this
  have hS : InPrime P ((T : K) ^ M * ∑ i ∈ I, X i ^ (p ^ i)) := by
    have := inPrime_mul_left hsum hTM
    simpa only [mul_comm] using this
  have hsplit : ∑ i ∈ J₀, Y i = (T : K) ^ M * ∑ i ∈ I, X i ^ (p ^ i) - ∑ i ∈ I \ J₀, Y i := by
    have h1 := Finset.sum_sdiff hJ₀ (f := Y)
    have h2 : ∑ i ∈ I, Y i = (T : K) ^ M * ∑ i ∈ I, X i ^ (p ^ i) := by
      rw [Finset.mul_sum]
    rw [← h2, ← h1]; ring
  have hfinal : ∑ i ∈ J₀, c i = (T : K) ^ M * ∑ i ∈ I, X i ^ (p ^ i) - ∑ i ∈ I \ J₀, Y i -
      ∑ i ∈ J₀, (Y i - c i) := by
    rw [Finset.sum_sub_distrib, hsplit]; ring
  rw [hJ, hfinal]
  exact inPrime_sub' (inPrime_sub' hS (inPrime_sum' _ _ hout)) (inPrime_sum' _ _ hin)

/-- **E13c-3a. The expansion identity** (S4b with `θ = y^e − T`, and `D_N = T·U`, S4e). -/
theorem expansion_identity (p m : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ) (hN : 1 ≤ N)
    (hdiv : p ^ m ∣ Fintype.card Fq ^ N) {r : ℕ} (γ : Fin r → ℕ → K) (b : Fin r → K) :
    (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ m) *
        ∑ ν, (∑ ℓ ∈ Finset.range (p ^ m),
          γ ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) * b ν ^ (Fintype.card Fq ^ N) =
      ∑ h ∈ Finset.range (p ^ m), (-1) ^ h *
        (algebraMap Fq[X] K (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j)))⁻¹ ^ (p ^ m) *
        (∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
          ((algebraMap (RatFunc Fq) K RatFunc.X) ^ (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
          ∑ ν, γ ν ℓ * b ν ^ (Fintype.card Fq ^ N / p ^ m)) ^ (p ^ m) /
        (algebraMap Fq[X] K (Carlitz.bracket Fq N)) ^ (p ^ m - h) := by
  classical
  set Q := Fintype.card Fq ^ N with hQ
  set e := p ^ m with he
  set θ : K := algebraMap (RatFunc Fq) K RatFunc.X with hθ
  set T : K := algebraMap Fq[X] K (Carlitz.bracket Fq N) with hTdef
  set U : K := algebraMap Fq[X] K (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j)) with hUdef
  have hQe : Q / e * e = Q := Nat.div_mul_cancel hdiv
  have hfrob_sum : ∀ {ι : Type} (s : Finset ι) (u : ι → K), (∑ i ∈ s, u i) ^ e = ∑ i ∈ s, u i ^ e := by
    intro ι s u
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius K p m) u s
  have hT : T = θ ^ Q - θ := by
    rw [hTdef, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
    simp [Carlitz.bracket, Carlitz.q, hθ, RatFunc.algebraMap_X, hQ]
  have hD : algebraMap (RatFunc Fq) K (Dk Fq N) = T * U := by
    have h1 : Dk Fq N = algebraMap Fq[X] (RatFunc Fq) (Carlitz.D (Fq := Fq) N) := rfl
    rw [h1, ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, D_eq_bracket_mul N hN, map_mul]
  have hDne : algebraMap (RatFunc Fq) K (Dk Fq N) ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap (RatFunc Fq) K).injective]
    have h1 : Dk Fq N = algebraMap Fq[X] (RatFunc Fq) (Carlitz.D (Fq := Fq) N) := rfl
    rw [h1]
    exact fun h0 => Carlitz.D_ne_zero Fintype.one_lt_card N
      (IsFractionRing.injective Fq[X] (RatFunc Fq) (h0.trans (map_zero _).symm))
  have hTU : T ≠ 0 ∧ U ≠ 0 := by
    rw [hD] at hDne; exact mul_ne_zero_iff.mp hDne
  obtain ⟨hT0, hU0⟩ := hTU
  -- the inner sum as `Σ_ℓ θ^ℓ W_ℓ^e`
  have hinner : ∑ ν, (∑ ℓ ∈ Finset.range e, γ ν ℓ ^ e * θ ^ ℓ) * b ν ^ Q =
      ∑ ℓ ∈ Finset.range e, (θ ^ Q - T) ^ ℓ * (∑ ν, γ ν ℓ * b ν ^ (Q / e)) ^ e := by
    have hθT : θ ^ Q - T = θ := by rw [hT]; ring
    simp only [hθT]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hfrob_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_pow, ← pow_mul, hQe]; ring
  have hS4b := sum_pow_mul_pow_eq (R := K) p m (θ ^ (Q / e)) T (fun ℓ => ∑ ν, γ ν ℓ * b ν ^ (Q / e))
  have hy : (θ ^ (Q / e)) ^ e = θ ^ Q := by rw [← pow_mul, hQe]
  rw [hy] at hS4b
  rw [hinner, hS4b, map_inv₀, hD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' : h < e := Finset.mem_range.mp hh
  have hle : h ≤ e := hh'.le
  have hTe : T ^ e = T ^ (e - h) * T ^ h := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mul_inv, mul_pow, neg_pow]
  have h1 : T⁻¹ ^ e * T ^ h = (T ^ (e - h))⁻¹ := by
    rw [inv_pow, hTe, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hT0), mul_one]
  rw [div_eq_mul_inv, ← h1]
  ring

/-- **E13c-3b. `V_h^e ≡ H_h(σ)` at a Frobenius prime.** `y^e = θ^{q^N} ≡ θ` (as `π ∣ [N]`), and
`Σ γ^e b^{q^N} ≡ Σ γ^e σ(b)` (S4d `frobenius_congr`). -/
theorem inPrime_pow_sub_jetH (p m : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ) (hN : 1 ≤ N)
    (hdiv : p ^ m ∣ Fintype.card Fq ^ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {r : ℕ} (γ : Fin r → ℕ → K) (b : Fin r → K) (hγ : ∀ ν ℓ, IntegralAt P (γ ν ℓ))
    (hb : ∀ ν, IntegralAt P (b ν)) (h : ℕ) :
    InPrime P ((∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
          ((algebraMap (RatFunc Fq) K RatFunc.X) ^ (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
          ∑ ν, γ ν ℓ * b ν ^ (Fintype.card Fq ^ N / p ^ m)) ^ (p ^ m) - jetH p m γ b σ h) := by
  classical
  set Q := Fintype.card Fq ^ N with hQ
  set e := p ^ m with he
  set θ : K := algebraMap (RatFunc Fq) K RatFunc.X with hθ
  have hfrob_sum : ∀ {ι : Type} (s : Finset ι) (u : ι → K), (∑ i ∈ s, u i) ^ e = ∑ i ∈ s, u i ^ e := by
    intro ι s u
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius K p m) u s
  have hQe : Q / e * e = Q := Nat.div_mul_cancel hdiv
  -- `θ^Q ≡ θ` modulo the maximal ideal
  have hθP : IntegralAt P θ := by
    have h1 : IntegralAt P ((algebraMap Fq[X] (integralClosure Fq[X] K) Polynomial.X : integralClosure Fq[X] K) : K) :=
      integralAt_of_mem _
    have h2 : ((algebraMap Fq[X] (integralClosure Fq[X] K) Polynomial.X : integralClosure Fq[X] K) : K) = θ := by
      show algebraMap Fq[X] K Polynomial.X = θ
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
    rwa [h2] at h1
  have hθQ : InPrime P (θ ^ Q - θ) := by
    have hπP : algebraMap Fq[X] (integralClosure Fq[X] K) π ∈ P := by
      have : π ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
        rw [hPπ]; exact Ideal.mem_span_singleton_self π
      exact this
    have hπN : π ∣ Carlitz.bracket Fq N := (irreducible_dvd_bracket_iff N hN hm hi).mpr (by rw [hd])
    obtain ⟨w, hw⟩ := hπN
    have hmem : algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket Fq N) ∈ P := by
      rw [hw, map_mul]; exact P.mul_mem_right _ hπP
    have h1 := inPrime_of_mem _ hmem
    have h2 : ((algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket Fq N) :
        integralClosure Fq[X] K) : K) = θ ^ Q - θ := by
      show algebraMap Fq[X] K (Carlitz.bracket Fq N) = θ ^ Q - θ
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
      simp [Carlitz.bracket, Carlitz.q, hθ, RatFunc.algebraMap_X, hQ]
    rwa [h2] at h1
  -- expand the `e`-th power
  have hexp : (∑ ℓ ∈ Finset.range e, (Nat.choose ℓ h : K) * (θ ^ (Q / e)) ^ (ℓ - h) *
        ∑ ν, γ ν ℓ * b ν ^ (Q / e)) ^ e =
      ∑ ℓ ∈ Finset.range e, (Nat.choose ℓ h : K) * (θ ^ Q) ^ (ℓ - h) *
        ∑ ν, γ ν ℓ ^ e * b ν ^ Q := by
    rw [hfrob_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hc : (Nat.choose ℓ h : K) ^ e = (Nat.choose ℓ h : K) := by
      simpa only [iterateFrobenius_def] using map_natCast (iterateFrobenius K p m) (Nat.choose ℓ h)
    have hθe : ((θ ^ (Q / e)) ^ (ℓ - h)) ^ e = (θ ^ Q) ^ (ℓ - h) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : Q / e * ((ℓ - h) * e) = Q * (ℓ - h) := by
        calc Q / e * ((ℓ - h) * e) = (Q / e * e) * (ℓ - h) := by ring
          _ = Q * (ℓ - h) := by rw [hQe]
      rw [h1]
    have hb : (∑ ν, γ ν ℓ * b ν ^ (Q / e)) ^ e = ∑ ν, γ ν ℓ ^ e * b ν ^ Q := by
      rw [hfrob_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [mul_pow, ← pow_mul, hQe]
    rw [mul_pow, mul_pow, hc, hθe, hb]
  rw [hexp]
  unfold jetH
  rw [← Finset.sum_sub_distrib]
  refine inPrime_sum' _ _ fun ℓ hℓ => ?_
  have hC : IntegralAt P (Nat.choose ℓ h : K) := by
    have := integralAt_of_mem (P := P) (K := K) ((Nat.choose ℓ h : integralClosure Fq[X] K))
    simpa using this
  have hA : IntegralAt P (∑ ν, γ ν ℓ ^ e * b ν ^ Q) :=
    integralAt_sum' _ _ fun ν _ => integralAt_mul (integralAt_pow (hγ ν ℓ) _) (integralAt_pow (hb ν) _)
  have hcong := frobenius_congr (P := P) σ N e hfrob (fun ν => γ ν ℓ) b (fun ν => hγ ν ℓ) hb
  -- `(θ^Q)^k - θ^k = (θ^Q - θ) * geometric sum`
  have hgeom : InPrime P ((θ ^ Q) ^ (ℓ - h) - θ ^ (ℓ - h)) := by
    rw [← (Commute.all (θ ^ Q) θ).geom_sum₂_mul (ℓ - h)]
    refine inPrime_mul_left (integralAt_sum' _ _ fun i _ => integralAt_mul
      (integralAt_pow (integralAt_pow hθP _) _) (integralAt_pow hθP _)) hθQ
  have hid : (Nat.choose ℓ h : K) * (θ ^ Q) ^ (ℓ - h) * ∑ ν, γ ν ℓ ^ e * b ν ^ Q -
      (Nat.choose ℓ h : K) * θ ^ (ℓ - h) * ∑ ν, γ ν ℓ ^ e * σ (b ν) =
      (Nat.choose ℓ h : K) * (((θ ^ Q) ^ (ℓ - h) - θ ^ (ℓ - h)) * ∑ ν, γ ν ℓ ^ e * b ν ^ Q +
        θ ^ (ℓ - h) * (∑ ν, γ ν ℓ ^ e * b ν ^ Q - ∑ ν, γ ν ℓ ^ e * σ (b ν))) := by ring
  rw [hid]
  refine inPrime_mul_left hC (inPrime_add ?_ ?_)
  · rw [mul_comm]; exact inPrime_mul_left hA hgeom
  · exact inPrime_mul_left (integralAt_pow hθP _) hcong

/-- **E13c-3c. Frobenius in `O_K` form gives Frobenius for integral elements.** The H1 condition
(`σ y ≡ y^{q^N}` for `y ∈ O_K`) extends to all `y` integral at `P` (write `y = a/s`, `s ∉ P`). -/
theorem frob_of_frob_OK [IsFractionRing (integralClosure Fq[X] K) K] (N : ℕ)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (σ : K ≃ₐ[RatFunc Fq] K)
    (hσ : ∀ y : integralClosure Fq[X] K, ∃ z : integralClosure Fq[X] K,
      (z : K) = σ (y : K) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P) :
    ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)) := by
  rintro y ⟨a, b, hb, hby⟩
  obtain ⟨za, hza1, hza2⟩ := hσ a
  obtain ⟨zb, hzb1, hzb2⟩ := hσ b
  set Q := Fintype.card Fq ^ N with hQ
  have hbQ : b ^ Q ∉ P := fun h => hb (‹P.IsPrime›.mem_of_pow_mem _ h)
  have hzb : zb ∉ P := by
    intro h
    apply hbQ
    have := P.sub_mem h hzb2
    simpa using this
  refine ⟨(za - a ^ Q) * b ^ Q - a ^ Q * (zb - b ^ Q), zb * b ^ Q,
    P.sub_mem (P.mul_mem_right _ hza2) (P.mul_mem_left _ hzb2), fun h => ?_, ?_⟩
  · rcases ‹P.IsPrime›.mem_or_mem h with h | h
    · exact hzb h
    · exact hbQ h
  · have h1 : (zb : K) * σ y = za := by
      rw [hzb1, hza1, ← map_mul, hby]
    have h2 : ((b : K)) ^ Q * y ^ Q = (a : K) ^ Q := by
      rw [← mul_pow, hby]
    push_cast
    calc ((zb : K) * (b : K) ^ Q) * (σ y - y ^ Q)
        = (b : K) ^ Q * ((zb : K) * σ y) - (zb : K) * ((b : K) ^ Q * y ^ Q) := by ring
      _ = (b : K) ^ Q * (za : K) - (zb : K) * (a : K) ^ Q := by rw [h1, h2]
      _ = _ := by ring

/-! ### Descent to `𝔽_q[θ]` and assembly -/

/-- **E13b-1. The Galois product of conjugates descends to `𝔽_q[θ][Z]`.** With `d ≠ 0` such that
`d·τ(c)` is integral for all coefficients `c` of `G` and all `τ`, the product
`Π_τ d·τ(G)` is `Gal`-invariant (so in `k[Z]`) and integral (so in `𝔽_q[θ][Z]`, as `𝔽_q[θ]` is
integrally closed), and nonzero. -/
theorem exists_galois_norm_poly [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Fintype (K ≃ₐ[RatFunc Fq] K)] (G : Polynomial K) (hG : G ≠ 0) :
    ∃ (d : Fq[X]) (G' : Polynomial (Polynomial Fq)), d ≠ 0 ∧ G' ≠ 0 ∧
      G'.map (algebraMap Fq[X] K) = ∏ τ : K ≃ₐ[RatFunc Fq] K,
        Polynomial.C (algebraMap Fq[X] K d) * G.map (τ : K →+* K) ∧
      ∀ (τ : K ≃ₐ[RatFunc Fq] K) (n : ℕ),
        IsIntegral Fq[X] (algebraMap Fq[X] K d * τ (G.coeff n)) := by
  classical
  letI algebraicK : Algebra.IsAlgebraic (RatFunc Fq) K :=
    Algebra.IsAlgebraic.of_finite (RatFunc Fq) K
  letI algebraicA : Algebra.IsAlgebraic Fq[X] K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Fq[X]) (K := RatFunc Fq) (C := K)).mpr algebraicK
  let s : Finset ((K ≃ₐ[RatFunc Fq] K) × ℕ) :=
    Finset.univ.product (Finset.range (G.natDegree + 1))
  let d : Fq[X] := ∏ i ∈ s, Algebra.denominator Fq[X] (i.1 (G.coeff i.2))
  have hd : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact (Algebra.IsAlgebraic.isAlgebraic (i.1 (G.coeff i.2))).denominator_ne_zero
  have hint (τ : K ≃ₐ[RatFunc Fq] K) (n : ℕ) :
      IsIntegral Fq[X] (algebraMap Fq[X] K d * τ (G.coeff n)) := by
    by_cases hn : n ≤ G.natDegree
    · let i : (K ≃ₐ[RatFunc Fq] K) × ℕ := (τ, n)
      have hi : i ∈ s := by simp [i, s, hn]
      have hdiv : Algebra.denominator Fq[X] (τ (G.coeff n)) ∣ d := by
        simpa [d, i] using (Finset.dvd_prod_of_mem
          (fun j : (K ≃ₐ[RatFunc Fq] K) × ℕ => Algebra.denominator Fq[X] (j.1 (G.coeff j.2))) hi)
      have hInt := (Algebra.denominator_dvd_iff (R := Fq[X]) (S := K)).mp hdiv
      simpa [Algebra.smul_def, mul_comm] using hInt
    · have hzero : G.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn)
      rw [hzero, map_zero, mul_zero]
      exact isIntegral_zero
  let O := integralClosure Fq[X] K
  let fK (τ : K ≃ₐ[RatFunc Fq] K) : Polynomial K :=
    Polynomial.C (algebraMap Fq[X] K d) * G.map (τ : K →+* K)
  let fO (τ : K ≃ₐ[RatFunc Fq] K) : Polynomial O :=
    G.sum fun n _ => Polynomial.C ⟨algebraMap Fq[X] K d * τ (G.coeff n), hint τ n⟩ * Polynomial.X ^ n
  have hmapG (τ : K ≃ₐ[RatFunc Fq] K) :
      G.map (τ : K →+* K) = G.sum fun n c => Polynomial.C (τ c) * Polynomial.X ^ n := by
    have hsum : G = ∑ n ∈ G.support, Polynomial.C (G.coeff n) * Polynomial.X ^ n :=
      Polynomial.as_sum_support_C_mul_X_pow G
    calc
      G.map (τ : K →+* K) =
          (∑ n ∈ G.support, Polynomial.C (G.coeff n) * Polynomial.X ^ n).map
            (τ : K →+* K) := congrArg (Polynomial.map (τ : K →+* K)) hsum
      _ = ∑ n ∈ G.support, (Polynomial.C (G.coeff n) * Polynomial.X ^ n).map τ :=
            Polynomial.map_sum _ _ _
      _ = ∑ n ∈ G.support, Polynomial.C (τ (G.coeff n)) * Polynomial.X ^ n := by
            simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      _ = G.sum (fun n c => Polynomial.C (τ c) * Polynomial.X ^ n) := by
            simp only [Polynomial.sum_def]
  have hfO (τ : K ≃ₐ[RatFunc Fq] K) :
      (fO τ).map (algebraMap O K) = fK τ := by
    dsimp [fO, fK]
    rw [Polynomial.sum_def, Polynomial.map_sum]
    rw [hmapG τ]
    rw [Polynomial.sum_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp [map_mul, map_C, map_X, mul_assoc]
  let HO : Polynomial O := ∏ τ : K ≃ₐ[RatFunc Fq] K, fO τ
  let H : Polynomial K := ∏ τ : K ≃ₐ[RatFunc Fq] K, fK τ
  have hmapH : HO.map (algebraMap O K) = H := by
    dsimp [HO, H]
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro τ hτ
    exact hfO τ
  have hAK : Function.Injective (algebraMap Fq[X] K) := by
    intro a b hab
    have h : algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) a) =
        algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) b) := by
      simpa only [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K] using hab
    exact IsFractionRing.injective Fq[X] (RatFunc Fq) ((algebraMap (RatFunc Fq) K).injective h)
  have hdk : algebraMap Fq[X] K d ≠ 0 := by
    intro h
    apply hd
    exact hAK (by simpa using h)
  have hHne : H ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro τ hτ
    apply mul_ne_zero
    · exact Polynomial.C_ne_zero.mpr hdk
    · exact (Polynomial.map_ne_zero_iff τ.injective).mpr hG
  have hfixd (σ : K ≃ₐ[RatFunc Fq] K) :
      σ (algebraMap Fq[X] K d) = algebraMap Fq[X] K d := by
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K d]
    exact σ.commutes _
  have hfKmap (σ τ : K ≃ₐ[RatFunc Fq] K) :
      (fK τ).map (σ : K →+* K) = fK (σ * τ) := by
    dsimp [fK]
    rw [Polynomial.map_mul, Polynomial.map_C]
    have hfixd' : (σ : K →+* K) (algebraMap Fq[X] K d) = algebraMap Fq[X] K d := by
      simpa using hfixd σ
    rw [hfixd', Polynomial.map_map]
    have hcomp : (σ : K →+* K).comp (τ : K →+* K) = (σ * τ : K ≃ₐ[RatFunc Fq] K) := by
      ext x
      rfl
    rw [hcomp]
  have hHfixed (σ : K ≃ₐ[RatFunc Fq] K) : H.map (σ : K →+* K) = H := by
    dsimp [H]
    rw [Polynomial.map_prod]
    calc
      (∏ τ : K ≃ₐ[RatFunc Fq] K, (fK τ).map (σ : K →+* K)) =
          ∏ τ : K ≃ₐ[RatFunc Fq] K, fK (σ * τ) := by
            apply Finset.prod_congr rfl
            intro τ hτ
            exact hfKmap σ τ
      _ = ∏ τ : K ≃ₐ[RatFunc Fq] K, fK τ := by
            exact Finset.prod_bijective (fun τ => σ * τ) (Group.mulLeft_bijective σ)
              (by simp) (by intro τ hτ; rfl)
  have hCoeffInt (n : ℕ) : IsIntegral Fq[X] (H.coeff n) := by
    rw [← hmapH, Polynomial.coeff_map]
    exact (HO.coeff n).property
  have hCoeffRange (n : ℕ) : ∃ a : Fq[X], algebraMap Fq[X] K a = H.coeff n := by
    have hfixed : ∀ σ : K ≃ₐ[RatFunc Fq] K, σ (H.coeff n) = H.coeff n := by
      intro σ
      have h := congrArg (fun p : Polynomial K => p.coeff n) (hHfixed σ)
      rw [Polynomial.coeff_map] at h
      change (σ : K →+* K) (H.coeff n) = H.coeff n
      exact h
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (F := RatFunc Fq) (E := K) (H.coeff n)).2 hfixed
    have hcInt : IsIntegral Fq[X] c := by
      apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq[X] (RatFunc Fq) K)
        (algebraMap (RatFunc Fq) K).injective).mp
      simpa [hc] using hCoeffInt n
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hcInt
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K a, ha, hc]
  let a (n : ℕ) : Fq[X] := Classical.choose (hCoeffRange n)
  have ha (n : ℕ) : algebraMap Fq[X] K (a n) = H.coeff n := Classical.choose_spec (hCoeffRange n)
  let G' : Polynomial (Polynomial Fq) := H.sum fun n _ => Polynomial.C (a n) * Polynomial.X ^ n
  have hGmap : G'.map (algebraMap Fq[X] K) = H := by
    dsimp [G']
    simp [Polynomial.sum_def, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, ha]
    exact Polynomial.sum_C_mul_X_pow_eq H
  have hG'ne : G' ≠ 0 := by
    intro hzero
    apply hHne
    simpa [hzero] using hGmap.symm
  exact ⟨d, G', hd, hG'ne, hGmap, hint⟩

/-- Helper (E13b-2): evaluating a polynomial with all coefficients integral over `𝔽_q[θ]` at an
integral element stays integral. -/
lemma isIntegral_eval_of_coeff (q : Polynomial K)
    (hq : ∀ n, IsIntegral Fq[X] (q.coeff n)) {x : K} (hx : IsIntegral Fq[X] x) :
    IsIntegral Fq[X] (Polynomial.eval x q) := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsIntegral.sum _ fun n _ => ?_
  exact IsIntegral.mul (hq n) (hx.pow n)

/-- **E13b-2. Divisibility.** In the setting of E13b-1, `G(π′) ∈ 𝔪_P` forces `π ∣ G'(π′)`: the
factor `τ = 1` times `d` lies in `P`, the others are integral, the product lies in
`P ∩ 𝔽_q[θ] = (π)`. -/
theorem dvd_eval_of_inPrime [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Fintype (K ≃ₐ[RatFunc Fq] K)] (G : Polynomial K) (d : Fq[X])
    (G' : Polynomial (Polynomial Fq))
    (hG' : G'.map (algebraMap Fq[X] K) = ∏ τ : K ≃ₐ[RatFunc Fq] K,
        Polynomial.C (algebraMap Fq[X] K d) * G.map (τ : K →+* K))
    (hint : ∀ (τ : K ≃ₐ[RatFunc Fq] K) (n : ℕ),
        IsIntegral Fq[X] (algebraMap Fq[X] K d * τ (G.coeff n)))
    (π : Fq[X]) (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (h : InPrime P (G.eval (algebraMap Fq[X] K (derivative π)))) :
    π ∣ G'.eval (derivative π) := by
    classical
    let π' := derivative π
    let B := integralClosure Fq[X] K
    let z : K := Polynomial.eval (algebraMap Fq[X] K π') G
    have hzIn : InPrime P z := h
    have hfix : ∀ τ : K ≃ₐ[RatFunc Fq] K, τ (algebraMap Fq[X] K π') = algebraMap Fq[X] K π' := by
      intro τ
      rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K π']
      exact τ.commutes _
    have heval_map : ∀ (τ : K ≃ₐ[RatFunc Fq] K) (q : Polynomial K) (x : K),
        Polynomial.eval (τ x) (q.map (τ : K →+* K)) = τ (Polynomial.eval x q) := by
      intro τ q x
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (τ : K →+* K) x
    have hevalGτ : ∀ τ : K ≃ₐ[RatFunc Fq] K,
        Polynomial.eval (algebraMap Fq[X] K π') (G.map (τ : K →+* K)) = τ z := by
      intro τ
      rw [← hfix τ]
      exact heval_map τ G (algebraMap Fq[X] K π')
    have hprod : algebraMap Fq[X] K (Polynomial.eval π' G') =
        ∏ τ : K ≃ₐ[RatFunc Fq] K, (algebraMap Fq[X] K d * τ z) := by
      rw [← Polynomial.eval_map_apply (f := algebraMap Fq[X] K) (x := π') (p := G')]
      rw [hG']
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, hevalGτ τ]
    have hπ_int : IsIntegral Fq[X] (algebraMap Fq[X] K π') := isIntegral_algebraMap
    have hq_int : ∀ (τ : K ≃ₐ[RatFunc Fq] K) (n : ℕ),
        IsIntegral Fq[X] ((Polynomial.C (algebraMap Fq[X] K d) * G.map (τ : K →+* K)).coeff n) := by
      intro τ n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      exact hint τ n
    have hfactor_int : ∀ τ : K ≃ₐ[RatFunc Fq] K, IsIntegral Fq[X] (algebraMap Fq[X] K d * τ z) := by
      intro τ
      have hq : Polynomial.eval (algebraMap Fq[X] K π')
          (Polynomial.C (algebraMap Fq[X] K d) * G.map (τ : K →+* K)) =
          algebraMap Fq[X] K d * τ z := by
        rw [Polynomial.eval_mul, Polynomial.eval_C, hevalGτ τ]
      rw [← hq]
      exact isIntegral_eval_of_coeff _ (hq_int τ) hπ_int
    have intAt_of_IsInt : ∀ {x : K}, IsIntegral Fq[X] x → IntegralAt P x := by
      intro x hx
      have hmem : x ∈ B := (mem_integralClosure_iff Fq[X] K).mpr hx
      simpa using integralAt_of_mem (P := P) (⟨x, hmem⟩ : B)
    have hfactor_at : ∀ τ : K ≃ₐ[RatFunc Fq] K, IntegralAt P (algebraMap Fq[X] K d * τ z) :=
      fun τ => intAt_of_IsInt (hfactor_int τ)
    have hdint : IntegralAt P (algebraMap Fq[X] K d) := by
      rw [IsScalarTower.algebraMap_apply Fq[X] B K d]
      exact integralAt_of_mem (P := P) (algebraMap Fq[X] B d)
    have hfactor1_in : InPrime P (algebraMap Fq[X] K d * z) :=
      inPrime_mul_left hdint hzIn
    have hprod_in : InPrime P (∏ τ : K ≃ₐ[RatFunc Fq] K, (algebraMap Fq[X] K d * τ z)) := by
      let f : (K ≃ₐ[RatFunc Fq] K) → K := fun τ => algebraMap Fq[X] K d * τ z
      have hrest : IntegralAt P (∏ τ ∈ Finset.univ.erase (1 : K ≃ₐ[RatFunc Fq] K), f τ) :=
        Finset.prod_induction f (IntegralAt P) (fun x y hx hy => integralAt_mul hx hy) integralAt_one
          (fun τ _ => hfactor_at τ)
      have h1 : InPrime P (f 1) := by
        simpa [f] using hfactor1_in
      have h2 := inPrime_mul_left hrest h1
      have h2' : InPrime P (f 1 * ∏ τ ∈ Finset.univ.erase (1 : K ≃ₐ[RatFunc Fq] K), f τ) := by
        simpa [mul_comm] using h2
      have hprod_eq := (Finset.mul_prod_erase Finset.univ f
        (Finset.mem_univ (1 : K ≃ₐ[RatFunc Fq] K)))
      rw [← hprod_eq]
      exact h2'
    have hG'_in : InPrime P (algebraMap Fq[X] K (Polynomial.eval π' G')) := by
      rw [hprod]
      exact hprod_in
    obtain ⟨a, b, haP, hbP, hbx⟩ := hG'_in
    let a' : B := algebraMap Fq[X] B (Polynomial.eval π' G')
    have hba : b * a' = a := by
      apply Subtype.ext
      change (b : K) * (a' : K) = (a : K)
      have ha'K : (a' : K) = algebraMap Fq[X] K (Polynomial.eval π' G') := by
        change (a' : K) = algebraMap ↥B K (algebraMap Fq[X] ↥B (Polynomial.eval π' G'))
        exact (IsScalarTower.algebraMap_apply Fq[X] ↥B K (Polynomial.eval π' G')).symm
      rw [ha'K]
      exact hbx
    have ha'P : a' ∈ P := by
      have hmem : b * a' ∈ P := by rw [hba]; exact haP
      rcases ‹P.IsPrime›.mem_or_mem hmem with hb | ha'
      · exact absurd hb hbP
      · exact ha'
    have hcomap : Polynomial.eval π' G' ∈ P.comap (algebraMap Fq[X] B) :=
      Ideal.mem_comap.mpr ha'P
    rw [hPπ] at hcomap
    exact Ideal.mem_span_singleton.mp hcomap

/-- **E13b. Descended collision polynomial.** For `0 ≠ G ∈ K[Z]` there is `0 ≠ G̃ ∈ 𝔽_q[θ][Z]`
such that `G(π′) ∈ 𝔪_P` for a prime `P` above `π` forces `π ∣ G̃(π′)`. Take `d ∈ 𝔽_q[θ] ∖ 0` with
`d·τ(G)` integral for all `τ ∈ Gal(K/k)`, and `G̃ = Π_τ d·τ(G)` (Galois-invariant, so in `k[Z]`, and
integral, so in `𝔽_q[θ][Z]`); the factor `τ = 1` lies in `P`. Helpers: `collision_norm_nonzero`
and `algebra_norm_ne_zero_of_ne_zero` (norm version) are available. *asm*: E13b-1, E13b-2
(`Fintype` of the Galois group via `Fintype.ofFinite`). -/
theorem exists_descended_poly [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (G : Polynomial K) (hG : G ≠ 0) :
    ∃ G' : Polynomial (Polynomial Fq), G' ≠ 0 ∧
      ∀ (π : Fq[X]) (P : Ideal (integralClosure Fq[X] K)), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        InPrime P (G.eval (algebraMap Fq[X] K (derivative π))) → π ∣ G'.eval (derivative π) := by
  classical
  haveI : Fintype (K ≃ₐ[RatFunc Fq] K) := Fintype.ofFinite _
  obtain ⟨d, G', _, hG'0, hmap, hint⟩ :=
    exists_galois_norm_poly (Fq := Fq) (K := K) G hG
  refine ⟨G', hG'0, fun π P hP hPπ h => ?_⟩
  haveI : P.IsPrime := hP
  exact dvd_eval_of_inPrime (Fq := Fq) (K := K) G d G' hmap hint π P hPπ h

/-- First index `h < e` with a nonzero jet (or `0`). -/
noncomputable def firstJet (p m : ℕ) {r : ℕ} (γ : Fin r → ℕ → K) (b : Fin r → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : ℕ := by
  classical
  exact if h : ∃ h, h < p ^ m ∧ jetH p m γ b σ h ≠ 0 then Nat.find h else 0

/-- Indices `i ∈ I` with some nonzero jet. -/
noncomputable def jetSupport (p m : ℕ) (I : Finset ℕ) {r : ℕ} (γ : ℕ → Fin r → ℕ → K)
    (b : ℕ → Fin r → K) (σ : K ≃ₐ[RatFunc Fq] K) : Finset ℕ := by
  classical
  exact I.filter (fun i => ∃ h, h < p ^ m ∧ jetH p m (γ i) (b i) σ h ≠ 0)

/-- The collision polynomial `G(Z) = Σ_{i∈J} (−1)^{hᵢp^i} H_{ihᵢ}^{p^i} Z^{e(E − p^i)}`, where
`hᵢ = firstJet`, `J` = indices of `jetSupport` with maximal `p^i(e − hᵢ)`, `E = max_{i∈J} p^i`. -/
noncomputable def collisionPoly (p m : ℕ) (I : Finset ℕ) {r : ℕ} (γ : ℕ → Fin r → ℕ → K)
    (b : ℕ → Fin r → K) (σ : K ≃ₐ[RatFunc Fq] K) : Polynomial K := by
  classical
  let J₀ := jetSupport p m I γ b σ
  let hf : ℕ → ℕ := fun i => firstJet p m (γ i) (b i) σ
  let M := J₀.sup (fun i => p ^ i * (p ^ m - hf i))
  let J := J₀.filter (fun i => p ^ i * (p ^ m - hf i) = M)
  let E := J.sup (fun i => p ^ i)
  exact ∑ i ∈ J, Polynomial.C ((-1) ^ (hf i * p ^ i) * jetH p m (γ i) (b i) σ (hf i) ^ (p ^ i)) *
    Polynomial.X ^ (p ^ m * (E - p ^ i))

/-- **E13-local-a. The collision polynomial is nonzero** if some jet is nonzero (distinct
exponents `e(E − p^i)`; `collision_polynomial_ne_zero` / `polynomial_sum_monomials_ne_zero`). -/
theorem collisionPoly_ne_zero (p m : ℕ) [Fact p.Prime] [CharP K p] (I : Finset ℕ) {r : ℕ}
    (γ : ℕ → Fin r → ℕ → K) (b : ℕ → Fin r → K) (σ : K ≃ₐ[RatFunc Fq] K) (i₀ : ℕ)
    (hi₀ : i₀ ∈ I) (h₀ : ℕ) (hh₀ : h₀ < p ^ m) (hH : jetH p m (γ i₀) (b i₀) σ h₀ ≠ 0) :
    collisionPoly p m I γ b σ ≠ 0 := by
  classical
  let J₀ := jetSupport p m I γ b σ
  let hf : ℕ → ℕ := fun i => firstJet p m (γ i) (b i) σ
  let M := J₀.sup (fun i => p ^ i * (p ^ m - hf i))
  let J := J₀.filter (fun i => p ^ i * (p ^ m - hf i) = M)
  let E := J.sup (fun i => p ^ i)
  change (∑ i ∈ J, Polynomial.C ((-1) ^ (hf i * p ^ i) *
      jetH p m (γ i) (b i) σ (hf i) ^ (p ^ i)) *
    Polynomial.X ^ (p ^ m * (E - p ^ i))) ≠ 0
  have hmem_i0 : i₀ ∈ J₀ := by
    show i₀ ∈ jetSupport p m I γ b σ
    simp only [jetSupport, Finset.mem_filter]
    exact ⟨hi₀, h₀, hh₀, hH⟩
  have hJ0ne : J₀.Nonempty := ⟨i₀, hmem_i0⟩
  obtain ⟨j, hjJ0, hjM⟩ :=
    Finset.exists_mem_eq_sup J₀ hJ0ne (fun i => p ^ i * (p ^ m - hf i))
  have hjJ : j ∈ J := by
    simp only [J, Finset.mem_filter]
    exact ⟨hjJ0, hjM.symm⟩
  have hjet_ex : ∃ h, h < p ^ m ∧ jetH p m (γ j) (b j) σ h ≠ 0 := by
    have hj := hjJ0
    simp only [J₀, jetSupport, Finset.mem_filter] at hj
    exact hj.2
  have hf_eq : hf j = Nat.find hjet_ex := by
    simp only [hf, firstJet, dif_pos hjet_ex]
  have hf_lt : hf j < p ^ m := by
    rw [hf_eq]
    exact (Nat.find_spec hjet_ex).1
  have hf_ne : jetH p m (γ j) (b j) σ (hf j) ≠ 0 := by
    rw [hf_eq]
    exact (Nat.find_spec hjet_ex).2
  have hJne : J.Nonempty := ⟨j, hjJ⟩
  have hinj : Set.InjOn (fun i => p ^ m * (E - p ^ i)) ↑J := by
    intro i hi l hl heq
    have hpi : p ^ i ≤ E :=
      Finset.le_sup (f := fun i => p ^ i) hi
    have hpl : p ^ l ≤ E :=
      Finset.le_sup (f := fun i => p ^ i) hl
    have hpm0 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have hsub : E - p ^ i = E - p ^ l := by
      exact Nat.mul_left_cancel hpm0 heq
    have hp : p ^ i = p ^ l := by omega
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hp
  refine polynomial_sum_monomials_ne_zero (K := K) J
    (fun i => p ^ m * (E - p ^ i))
    (fun i => (-1) ^ (hf i * p ^ i) *
      jetH p m (γ i) (b i) σ (hf i) ^ (p ^ i)) hinj ⟨j, hjJ, ?_⟩
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ hf_ne)

/-- **E13-local-b1. One exclusion threshold.** For finitely many elements `xs` that must be
integral and finitely many nonzero `ys` that must be units, and for unramifiedness and
`e ∣ q^N`, a single `N₁` works for all primes above all degree-`N ≥ N₁` primes
(E13-int-a/b, E13-unram; `q = p^f` with `f ≥ 1`). -/
theorem exists_exclusion_threshold [FiniteDimensional (RatFunc Fq) K]
    [Algebra.IsSeparable (RatFunc Fq) K] (p m : ℕ) [Fact p.Prime] (hp : p = ringChar Fq)
    (xs ys : Finset K) (hys : ∀ y ∈ ys, y ≠ 0) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N ≥ N₁, p ^ m ∣ Fintype.card Fq ^ N ∧
      ∀ π : Fq[X], Irreducible π → π.natDegree = N →
        ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
          P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
            (∀ x ∈ xs, IntegralAt P x) ∧ (∀ y ∈ ys, ¬ InPrime P y) ∧
            algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2 := by
  classical
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  let Nx : ℕ := xs.sup fun x => Classical.choose
    (eventually_integralAt (Fq := Fq) (K := K) x)
  let Ny : ℕ := ys.attach.sup fun y => Classical.choose
    (eventually_not_inPrime (Fq := Fq) (K := K) y.1 (hys y.1 y.2))
  let Nu : ℕ := Classical.choose (eventually_unramified (Fq := Fq) (K := K))
  let Np : ℕ := m + 1
  let N₁ : ℕ := max Np (max Nx (max Ny (max Nu 1)))
  refine ⟨N₁, ?_, fun N hN => ?_⟩
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have hNp : Np ≤ N := le_trans (le_max_left _ _) hN
    have hNx : Nx ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have hNy : Ny ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hN))
    have hNu : Nu ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))
    have h1 : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))
    refine ⟨?_, fun π hπ hdeg P hP hPπ => ⟨?_, ?_, ?_⟩⟩
    · have hqeq : Fintype.card Fq = p ^ (n : ℕ) := by
        rw [hcard, ← hp]
      rw [hqeq, ← pow_mul]
      refine pow_dvd_pow p ?_
      have hnpos : 0 < (n : ℕ) := n.pos
      exact le_trans (by omega) (Nat.le_mul_of_pos_left N hnpos)
    · intro x hx
      have hle : Classical.choose (eventually_integralAt (Fq := Fq) (K := K) x) ≤
          π.natDegree := by
        rw [hdeg]
        exact le_trans (Finset.le_sup (f := fun x => Classical.choose
          (eventually_integralAt (Fq := Fq) (K := K) x)) hx) hNx
      exact Classical.choose_spec (eventually_integralAt (Fq := Fq) (K := K) x)
        π hπ hle P hP hPπ
    · intro y hy
      have hle : Classical.choose
          (eventually_not_inPrime (Fq := Fq) (K := K) y (hys y hy)) ≤ π.natDegree := by
        rw [hdeg]
        have := Finset.le_sup (f := fun y : {y // y ∈ ys} => Classical.choose
          (eventually_not_inPrime (Fq := Fq) (K := K) y.1 (hys y.1 y.2)))
          (Finset.mem_attach ys ⟨y, hy⟩)
        exact le_trans this hNy
      exact Classical.choose_spec (eventually_not_inPrime (Fq := Fq) (K := K) y (hys y hy))
        π hπ hle P hP hPπ
    · have hle : Nu ≤ π.natDegree := by
        rw [hdeg]
        exact hNu
      exact Classical.choose_spec (eventually_unramified (Fq := Fq) (K := K))
        π hπ hle P hP hPπ

/-- **E13-local-b2. Replacing `U` by `π′`.** If `U` is a unit at `P` with `U ≡ u′` (mod `𝔪_P`), the
`cᵢ` are integral and `p^i ≤ E`, then `Σ_{i∈J} cᵢ U^{−e p^i} ∈ 𝔪_P` implies
`Σ_{i∈J} cᵢ u′^{e(E − p^i)} ∈ 𝔪_P` (multiply by `U^{eE}`, then `U^k ≡ u′^k`). -/
theorem inPrime_replace_unit (p : ℕ) (e E : ℕ) (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (U u' : K) (hU0 : U ≠ 0) (hU : IntegralAt P U) (hU' : IntegralAt P U⁻¹)
    (hUu : InPrime P (U - u'))
    (J : Finset ℕ) (c : ℕ → K) (hc : ∀ i ∈ J, IntegralAt P (c i)) (hE : ∀ i ∈ J, p ^ i ≤ E)
    (h : InPrime P (∑ i ∈ J, c i * U⁻¹ ^ (e * p ^ i))) :
    InPrime P (∑ i ∈ J, c i * u' ^ (e * (E - p ^ i))) := by
  classical
  have int_neg : ∀ {x : K}, IntegralAt P x → IntegralAt P (-x) := by
    rintro x ⟨a, b, hb, hbx⟩
    exact ⟨-a, b, hb, by push_cast; rw [mul_neg, hbx]⟩
  have hUu_int : IntegralAt P (U - u') := integralAt_of_inPrime hUu
  have hu_int : IntegralAt P u' := by
    have h := integralAt_add hU (int_neg hUu_int)
    simpa [sub_eq_add_neg] using h
  have hpowdiff : ∀ k : ℕ, InPrime P (U ^ k - u' ^ k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using inPrime_zero (P := P)
    · have hgeom : IntegralAt P (∑ i ∈ Finset.range k, U ^ i * u' ^ (k - 1 - i)) :=
        integralAt_sum' _ _ fun i _ =>
          integralAt_mul (integralAt_pow hU i) (integralAt_pow hu_int (k - 1 - i))
      have hd := inPrime_mul_left hgeom hUu
      rwa [Commute.geom_sum₂_mul (Commute.all U u') k] at hd
  have hterm : ∀ i ∈ J,
      U ^ (e * E) * (c i * U⁻¹ ^ (e * p ^ i)) = c i * U ^ (e * (E - p ^ i)) := by
    intro i hi
    have hpi : p ^ i ≤ E := hE i hi
    have hle : e * p ^ i ≤ e * E := Nat.mul_le_mul_left e hpi
    have hpow : U ^ (e * E) * (U⁻¹) ^ (e * p ^ i) = U ^ (e * (E - p ^ i)) := by
      rw [inv_pow, ← pow_sub₀ U hU0 hle]
      congr 1
      exact (Nat.mul_sub_left_distrib e E (p ^ i)).symm
    calc U ^ (e * E) * (c i * U⁻¹ ^ (e * p ^ i))
        = c i * (U ^ (e * E) * (U⁻¹) ^ (e * p ^ i)) := by ring
      _ = c i * U ^ (e * (E - p ^ i)) := by rw [hpow]
  have hMS : InPrime P (∑ i ∈ J, c i * U ^ (e * (E - p ^ i))) := by
    have hmul := inPrime_mul_left (integralAt_pow hU (e * E)) h
    have heq : U ^ (e * E) * ∑ i ∈ J, c i * U⁻¹ ^ (e * p ^ i) =
        ∑ i ∈ J, c i * U ^ (e * (E - p ^ i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    rwa [heq] at hmul
  have hdiff : InPrime P ((∑ i ∈ J, c i * U ^ (e * (E - p ^ i))) -
      ∑ i ∈ J, c i * u' ^ (e * (E - p ^ i))) := by
    rw [← Finset.sum_sub_distrib]
    refine inPrime_sum' _ _ fun i hi => ?_
    have hd := inPrime_mul_left (hc i hi) (hpowdiff (e * (E - p ^ i)))
    have heq : c i * U ^ (e * (E - p ^ i)) - c i * u' ^ (e * (E - p ^ i))
        = c i * (U ^ (e * (E - p ^ i)) - u' ^ (e * (E - p ^ i))) := by ring
    rw [heq]
    exact hd
  have := inPrime_sub' hMS hdiff
  rwa [sub_sub_cancel] at this

/-- **E13-local-b. The collision at every Frobenius prime.** For large `N`, every prime `P` above a
degree-`N` prime `π` at which `σ` is a Frobenius has `G(π′) ∈ 𝔪_P`. Route: exclude finitely many
`π` (E13-int-a for `γ, b, θ`; E13-int-b for the nonzero jets; E13-unram; `e ∣ q^N`); then
E13c-3c (Frobenius for integral elements), E13c-0a/0b (`T`, `U`), E13c-3a (expansion), E13c-3b
(`V^e ≡ H`), E13c-1/1' (each `Xᵢ`), E13c-2 (collision), multiply by `U^{eE}` and use
`U ≡ π′` (S4e). *asm*: E13-local-b1 (with `xs` = all `γ`, `b`, `θ`, jets; `ys` = nonzero jets),
the E13c leaves, E13-local-b2 with `u′ = π′`. -/
theorem inPrime_collisionPoly_eval [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hp : p = ringChar Fq)
    (I : Finset ℕ) {r : ℕ} (γ : ℕ → Fin r → ℕ → K) (b : ℕ → Fin r → K)
    (hint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        IntegralAt P (∑ i ∈ I, ((algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ m) *
          ∑ ν, (∑ ℓ ∈ Finset.range (p ^ m),
            γ i ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) *
            b i ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (σ : K ≃ₐ[RatFunc Fq] K) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        (∀ y : integralClosure Fq[X] K, ∃ z : integralClosure Fq[X] K,
          (z : K) = σ (y : K) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P) →
        InPrime P ((collisionPoly p m I γ b σ).eval (algebraMap Fq[X] K (derivative π))) := by
  classical
  haveI : IsDedekindDomain (integralClosure Fq[X] K) :=
    isDedekindDomain_OK (Fq := Fq) (K := K)
  haveI : IsFractionRing (integralClosure Fq[X] K) K :=
    isFractionRing_OK (Fq := Fq) (K := K)
  let xs : Finset K :=
    insert (algebraMap (RatFunc Fq) K RatFunc.X)
      (I.biUnion (fun i =>
          (Finset.univ : Finset (Fin r × Fin (p ^ m))).image
            (fun q => γ i q.1 q.2)) ∪
        I.biUnion (fun i =>
          (Finset.range (p ^ m)).image
            (fun h => jetH p m (γ i) (b i) σ h)) ∪
        I.biUnion (fun i =>
          (Finset.univ : Finset (Fin r)).image (fun ν => b i ν)))
  have hθ_xs : algebraMap (RatFunc Fq) K RatFunc.X ∈ xs := by
    simp [xs]
  have hγ_xs : ∀ i ∈ I, ∀ ν ℓ, ℓ < p ^ m → γ i ν ℓ ∈ xs := by
    intro i hi ν ℓ hℓ
    simp only [xs, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl (Or.inl ⟨i, hi, (ν, ⟨ℓ, hℓ⟩), rfl⟩))
  have hH_xs : ∀ i ∈ I, ∀ h, h < p ^ m → jetH p m (γ i) (b i) σ h ∈ xs := by
    intro i hi h hh
    simp only [xs, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl (Or.inr ⟨i, hi, h, Finset.mem_range.mpr hh, rfl⟩))
  have hb_xs : ∀ i ∈ I, ∀ ν : Fin r, b i ν ∈ xs := by
    intro i hi ν
    simp only [xs, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨i, hi, ν, rfl⟩)
  obtain ⟨N₁, hN₁pos, hN₁⟩ :=
    exists_exclusion_threshold (Fq := Fq) (K := K) p m hp xs ∅ (by simp)
  obtain ⟨N₀, hN₀⟩ := hint
  refine ⟨max N₁ N₀, fun N hN π hm hi hd P hP hPπ hfrob => ?_⟩
  have hNN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNN0 : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans hN₁pos hNN1
  haveI : P.IsPrime := hP
  obtain ⟨hdiv, hN1prop⟩ := hN₁ N hNN1
  obtain ⟨hxint, -, hunram⟩ := hN1prop π hi hd P hP hPπ
  have hγint : ∀ i ∈ I, ∀ ν ℓ, ℓ < p ^ m → IntegralAt P (γ i ν ℓ) :=
    fun i hi ν ℓ hℓ => hxint _ (hγ_xs i hi ν ℓ hℓ)
  have hbint : ∀ i ∈ I, ∀ ν : Fin r, IntegralAt P (b i ν) :=
    fun i hi ν => hxint _ (hb_xs i hi ν)
  have hH_int : ∀ i ∈ I, ∀ h, h < p ^ m → IntegralAt P (jetH p m (γ i) (b i) σ h) :=
    fun i hi h hh => hxint _ (hH_xs i hi h hh)
  have hθ_int : IntegralAt P (algebraMap (RatFunc Fq) K RatFunc.X) := hxint _ hθ_xs
  have hinjOK : Function.Injective (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
    intro a b hab
    have h1 : algebraMap Fq[X] K a = algebraMap Fq[X] K b := congrArg Subtype.val hab
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K a,
      IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K b] at h1
    exact IsFractionRing.injective Fq[X] (RatFunc Fq) ((algebraMap (RatFunc Fq) K).injective h1)
  have hπP : algebraMap Fq[X] (integralClosure Fq[X] K) π ∈ P := by
    have : π ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
      rw [hPπ]; exact Ideal.mem_span_singleton_self π
    exact this
  have hPne : P ≠ ⊥ := by
    intro hP0
    apply hi.ne_zero
    apply hinjOK
    rw [hP0] at hπP
    rw [map_zero]
    exact Ideal.mem_bot.mp hπP
  let T : integralClosure Fq[X] K :=
    algebraMap Fq[X] (integralClosure Fq[X] K) (Carlitz.bracket Fq N)
  let Uv : K := algebraMap Fq[X] K
    (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j))
  let u0 : integralClosure Fq[X] K :=
    algebraMap Fq[X] (integralClosure Fq[X] K)
      (∏ j ∈ Finset.Ico 1 N, (Carlitz.Tpow Fq N - Carlitz.Tpow Fq j))
  obtain ⟨hTmem, hT2⟩ :=
    bracket_mem_not_mem_sq (Fq := Fq) (K := K) N hN1 hm hi hd P hPπ hunram
  have hUnotP : u0 ∉ P := U_not_mem (Fq := Fq) (K := K) N hN1 hm hi hd P hPπ
  have hUv_eq : Uv = (u0 : K) := by
    dsimp only [Uv, u0]
    rfl
  have hUv_int : IntegralAt P Uv := by
    rw [hUv_eq]; exact integralAt_of_mem u0
  have hUv_ne : Uv ≠ 0 := by
    intro h0
    apply hUnotP
    have hzero : (u0 : K) = 0 := by rw [← hUv_eq, h0]
    have hzero' : u0 = 0 := by
      apply Subtype.ext
      simpa using hzero
    rw [hzero']
    exact P.zero_mem
  have hUvinv_int : IntegralAt P Uv⁻¹ := by
    refine ⟨1, u0, hUnotP, ?_⟩
    rw [← hUv_eq]
    simp [hUv_ne]
  have hfrob_int : ∀ y : K, IntegralAt P y →
      InPrime P (σ y - y ^ (Fintype.card Fq ^ N)) :=
    frob_of_frob_OK (Fq := Fq) (K := K) N P σ hfrob
  let V : ℕ → ℕ → K := fun i h =>
    ∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
      ((algebraMap (RatFunc Fq) K RatFunc.X) ^ (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
      ∑ ν : Fin r, γ i ν ℓ * b i ν ^ (Fintype.card Fq ^ N / p ^ m)
  let H : ℕ → ℕ → K := fun i h => jetH p m (γ i) (b i) σ h
  have hV_int : ∀ i ∈ I, ∀ h, h < p ^ m → IntegralAt P (V i h) := by
    intro i hiI h hh
    refine integralAt_sum' _ _ fun ℓ hℓ => ?_
    have hℓ' : ℓ < p ^ m := Finset.mem_range.mp hℓ
    have hC : IntegralAt P (Nat.choose ℓ h : K) := by
      have := integralAt_of_mem (P := P) (K := K)
        ((Nat.choose ℓ h : integralClosure Fq[X] K))
      simpa using this
    have htheta : IntegralAt P
        (((algebraMap (RatFunc Fq) K RatFunc.X) ^ (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h)) :=
      integralAt_pow (integralAt_pow hθ_int _) _
    have hinner : IntegralAt P
        (∑ ν : Fin r, γ i ν ℓ * b i ν ^ (Fintype.card Fq ^ N / p ^ m)) := by
      refine integralAt_sum' _ _ fun ν _ => ?_
      exact integralAt_mul (hγint i hiI ν ℓ hℓ')
        (integralAt_pow (hbint i hiI ν) _)
    exact integralAt_mul (integralAt_mul hC htheta) hinner
  have hVH : ∀ i ∈ I, ∀ h, h < p ^ m → InPrime P (V i h ^ (p ^ m) - H i h) := by
    intro i hiI h hh
    let γi : Fin r → ℕ → K := fun ν ℓ => if ℓ < p ^ m then γ i ν ℓ else 0
    have hγi_apply : ∀ ν ℓ, ℓ < p ^ m → γi ν ℓ = γ i ν ℓ := by
      intro ν ℓ hℓ; simp only [γi, if_pos hℓ]
    have hγi_int : ∀ ν ℓ, IntegralAt P (γi ν ℓ) := by
      intro ν ℓ
      by_cases hℓ : ℓ < p ^ m
      · rw [hγi_apply ν ℓ hℓ]; exact hγint i hiI ν ℓ hℓ
      · simp only [γi, if_neg hℓ]; exact integralAt_zero'
    have hres := inPrime_pow_sub_jetH (Fq := Fq) (K := K) p m N hN1 hdiv hm hi hd
      P hPπ σ hfrob_int γi (b i) hγi_int (fun ν => hbint i hiI ν) h
    have hVeq : (∑ ℓ ∈ Finset.range (p ^ m), (Nat.choose ℓ h : K) *
        ((algebraMap (RatFunc Fq) K RatFunc.X) ^ (Fintype.card Fq ^ N / p ^ m)) ^ (ℓ - h) *
        ∑ ν, γi ν ℓ * b i ν ^ (Fintype.card Fq ^ N / p ^ m)) = V i h := by
      dsimp only [V]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓlt : ℓ < p ^ m := Finset.mem_range.mp hℓ
      have hinner : (∑ ν : Fin r, γi ν ℓ * b i ν ^ (Fintype.card Fq ^ N / p ^ m)) =
          ∑ ν : Fin r, γ i ν ℓ * b i ν ^ (Fintype.card Fq ^ N / p ^ m) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hγi_apply ν ℓ hℓlt]
      rw [hinner]
    have hHeq : jetH p m γi (b i) σ h = H i h := by
      dsimp only [H]
      unfold jetH
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓlt : ℓ < p ^ m := Finset.mem_range.mp hℓ
      have hinner : (∑ ν : Fin r, γi ν ℓ ^ (p ^ m) * σ (b i ν)) =
          ∑ ν : Fin r, γ i ν ℓ ^ (p ^ m) * σ (b i ν) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hγi_apply ν ℓ hℓlt]
      rw [hinner]
    rwa [hVeq, hHeq] at hres
  let Xi : ℕ → K := fun i =>
    ∑ h ∈ Finset.range (p ^ m), (-1) ^ h * Uv⁻¹ ^ (p ^ m) *
      V i h ^ (p ^ m) / (T : K) ^ (p ^ m - h)
  have hXi_eq : ∀ i : ℕ,
      (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ m) *
        ∑ ν : Fin r, (∑ ℓ ∈ Finset.range (p ^ m), γ i ν ℓ ^ (p ^ m) *
          (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) * b i ν ^ (Fintype.card Fq ^ N) =
      Xi i := by
    intro i
    dsimp only [Xi, V, Uv, T]
    exact expansion_identity (Fq := Fq) (K := K) p m N hN1 hdiv (γ i) (b i)
  have hsum_int : IntegralAt P (∑ i ∈ I, Xi i ^ (p ^ i)) := by
    have h0 := hN₀ N hNN0 π hm hi hd P hP hPπ
    convert h0 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hXi_eq i]
  let J₀ : Finset ℕ := jetSupport p m I γ b σ
  let hf : ℕ → ℕ := fun i => firstJet p m (γ i) (b i) σ
  let J : Finset ℕ := J₀.filter (fun i => p ^ i * (p ^ m - hf i) =
    J₀.sup (fun i => p ^ i * (p ^ m - hf i)))
  let E0 : ℕ := J.sup (fun i => p ^ i)
  have hhf : ∀ i ∈ J₀, hf i < p ^ m := by
    intro i hi
    have hex : ∃ h, h < p ^ m ∧ jetH p m (γ i) (b i) σ h ≠ 0 :=
      (Finset.mem_filter.mp hi).2
    simp only [hf, firstJet]
    rw [dif_pos hex]
    exact (Nat.find_spec hex).1
  have hlead : ∀ i ∈ J₀,
      InPrime P ((T : K) ^ (p ^ m - hf i) * Xi i -
        (-1) ^ (hf i) * Uv⁻¹ ^ (p ^ m) * H i (hf i)) := by
    intro i hiJ0
    have hiI : i ∈ I := (Finset.mem_filter.mp hiJ0).1
    have hex : ∃ h, h < p ^ m ∧ jetH p m (γ i) (b i) σ h ≠ 0 :=
      (Finset.mem_filter.mp hiJ0).2
    have hf_eq : hf i = Nat.find hex := by
      simp only [hf, firstJet]
      rw [dif_pos hex]
    have hf_lt : hf i < p ^ m := by
      rw [hf_eq]; exact (Nat.find_spec hex).1
    have hlow : ∀ h < hf i, InPrime P (H i h) := by
      intro h hh
      have hzero : H i h = 0 := by
        by_contra hne
        have hprop : h < p ^ m ∧ jetH p m (γ i) (b i) σ h ≠ 0 :=
          ⟨lt_trans hh hf_lt, hne⟩
        have := Nat.find_min' hex hprop
        omega
      rw [hzero]
      exact inPrime_zero
    have hsh := inPrime_shifted_expansion (Fq := Fq) (K := K) p m P hPne T hTmem hT2
      Uv hUv_int hUvinv_int (fun h => V i h) (fun h => H i h)
      (fun h hh => hV_int i hiI h hh) (fun h hh => hVH i hiI h hh)
      (hf i) hf_lt hlow
    simpa only [Xi] using hsh
  have hint_coll : ∀ i ∈ I, i ∉ J₀ → IntegralAt P (Xi i) := by
    intro i hiI hiJ
    have hHzero : ∀ h < p ^ m, H i h = 0 := by
      intro h hh
      by_contra hne
      apply hiJ
      simp only [J₀, jetSupport, Finset.mem_filter]
      exact ⟨hiI, h, hh, hne⟩
    have hall : ∀ h < p ^ m, InPrime P (H i h) := by
      intro h hh; rw [hHzero h hh]; exact inPrime_zero
    have hsh := integralAt_expansion (Fq := Fq) (K := K) p m P hPne T hTmem hT2
      Uv hUv_int hUvinv_int (fun h => V i h) (fun h => H i h)
      (fun h hh => hV_int i hiI h hh) (fun h hh => hVH i hiI h hh) hall
    simpa only [Xi] using hsh
  have hLint : ∀ i ∈ J₀,
      IntegralAt P ((-1) ^ (hf i) * Uv⁻¹ ^ (p ^ m) * H i (hf i)) := by
    intro i hiJ0
    have hiI : i ∈ I := (Finset.mem_filter.mp hiJ0).1
    have hsign : IntegralAt P ((-1) ^ (hf i) * Uv⁻¹ ^ (p ^ m)) :=
      integralAt_mul (integralAt_pow integralAt_neg_one' _) (integralAt_pow hUvinv_int _)
    exact integralAt_mul hsign (hH_int i hiI (hf i) (hhf i hiJ0))
  by_cases hJ0ne : J₀.Nonempty
  · have hJsub : J₀ ⊆ I := fun i hi => (Finset.mem_filter.mp hi).1
    let Lead : ℕ → K := fun i => (-1) ^ (hf i) * Uv⁻¹ ^ (p ^ m) * H i (hf i)
    have hlead' : ∀ i ∈ J₀, InPrime P ((T : K) ^ (p ^ m - hf i) * Xi i - Lead i) :=
      fun i hi => by simpa only [Lead] using hlead i hi
    have hLint' : ∀ i ∈ J₀, IntegralAt P (Lead i) :=
      fun i hi => by simpa only [Lead] using hLint i hi
    have hcol := inPrime_collision (Fq := Fq) (K := K) p (p ^ m) P T hTmem I J₀
      hJsub hJ0ne Xi Lead hf hhf hlead' hLint' hint_coll hsum_int
    have hMS0 : InPrime P (∑ i ∈ J, Lead i ^ (p ^ i)) := by
      simpa only [J] using hcol
    let c : ℕ → K := fun i => (-1) ^ (hf i * p ^ i) * H i (hf i) ^ (p ^ i)
    have hterm : ∀ i ∈ J, Lead i ^ (p ^ i) = c i * Uv⁻¹ ^ (p ^ m * p ^ i) := by
      intro i hi
      dsimp only [Lead, c]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    have hMS : InPrime P (∑ i ∈ J, c i * Uv⁻¹ ^ (p ^ m * p ^ i)) := by
      have hsum_eq : (∑ i ∈ J, c i * Uv⁻¹ ^ (p ^ m * p ^ i)) =
          ∑ i ∈ J, Lead i ^ (p ^ i) :=
        Finset.sum_congr rfl fun i hi => (hterm i hi).symm
      rwa [hsum_eq]
    have hUv_deriv : InPrime P (Uv - algebraMap Fq[X] K (derivative π)) := by
      obtain ⟨w, hw⟩ := prod_Tpow_sub_modEq_derivative (Fq := Fq) N hN1 hm hi hd
      have hw_eq : Uv - algebraMap Fq[X] K (derivative π) =
          algebraMap Fq[X] K (π * w) := by
        dsimp only [Uv]
        rw [← map_sub, hw]
      rw [hw_eq]
      have hπ_inPrime : InPrime P (algebraMap Fq[X] K π) := by
        have h := inPrime_of_mem (P := P)
          (algebraMap Fq[X] (integralClosure Fq[X] K) π) hπP
        simpa only [show ((algebraMap Fq[X] (integralClosure Fq[X] K) π :
            integralClosure Fq[X] K) : K) = algebraMap Fq[X] K π from rfl] using h
      have hw_int : IntegralAt P (algebraMap Fq[X] K w) := by
        have h := integralAt_of_mem (P := P)
          (algebraMap Fq[X] (integralClosure Fq[X] K) w)
        simpa only [show ((algebraMap Fq[X] (integralClosure Fq[X] K) w :
            integralClosure Fq[X] K) : K) = algebraMap Fq[X] K w from rfl] using h
      rw [map_mul, mul_comm (algebraMap Fq[X] K π)]
      exact inPrime_mul_left hw_int hπ_inPrime
    have hc : ∀ i ∈ J, IntegralAt P (c i) := by
      intro i hi
      have hiJ0 : i ∈ J₀ := (Finset.mem_filter.mp hi).1
      have hiI : i ∈ I := (Finset.mem_filter.mp hiJ0).1
      dsimp only [c]
      exact integralAt_mul (integralAt_pow integralAt_neg_one' _)
        (integralAt_pow (hH_int i hiI (hf i) (hhf i hiJ0)) _)
    have hE : ∀ i ∈ J, p ^ i ≤ E0 :=
      fun i hi => Finset.le_sup (f := fun i => p ^ i) hi
    have hrep := inPrime_replace_unit (Fq := Fq) (K := K) p (p ^ m) E0 P Uv
      (algebraMap Fq[X] K (derivative π)) hUv_ne hUv_int hUvinv_int hUv_deriv
      J c hc hE hMS
    have heval : (collisionPoly p m I γ b σ).eval (algebraMap Fq[X] K (derivative π)) =
        ∑ i ∈ J, c i * (algebraMap Fq[X] K (derivative π)) ^ (p ^ m * (E0 - p ^ i)) := by
      dsimp only [collisionPoly, J, hf, J₀, E0, c, H]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    rw [heval]
    exact hrep
  · have hjs_empty : jetSupport p m I γ b σ = ∅ := by
      have hJ0empty : J₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ0ne
      exact hJ0empty
    have hGzero : collisionPoly p m I γ b σ = 0 := by
      dsimp only [collisionPoly]
      rw [hjs_empty]
      simp
    simpa [hGzero] using (inPrime_zero (P := P) (K := K))

/-- **E13-local. One collision polynomial for all Frobenius-`σ` primes.** Under the integrality
hypothesis of `separation_normalized` (with `aᵢ_ν = Σ γ^e θ^ℓ`), if some jet `H_{i₀h₀}(σ) ≠ 0`,
there is `0 ≠ G̃` with `π ∣ G̃(π′)` for every `π` of large degree `N` having a prime above it at
which `σ` is a Frobenius. Route: `hᵢ` = first `h` with `jetH ≠ 0`, `J₀` = indices with some
nonzero jet, `J` = those of maximal `p^i(e − hᵢ)`, `G = Σ_{i∈J} (−1)^{hᵢp^i} H_{ihᵢ}^{p^i}
Z^{e(p^{max} − p^i)}` (`collision_polynomial_ne_zero`), `G̃` from E13b. For large `N` (E13-int,
E13-unram, `e ∣ q^N`): E13c-0a/0b/3a/3b/3c feed E13c-1/1'/2, and multiplying the collision by
`U^{e p^{max}}` with `U ≡ π′` gives `G(π′) ∈ 𝔪_P`. *asm*: E13-local-a, E13-local-b, E13b. -/
theorem exists_collision_poly [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hp : p = ringChar Fq)
    (I : Finset ℕ) {r : ℕ} (γ : ℕ → Fin r → ℕ → K) (b : ℕ → Fin r → K)
    (hint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        IntegralAt P (∑ i ∈ I, ((algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ m) *
          ∑ ν, (∑ ℓ ∈ Finset.range (p ^ m),
            γ i ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) *
            b i ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (σ : K ≃ₐ[RatFunc Fq] K) (i₀ : ℕ) (hi₀ : i₀ ∈ I) (h₀ : ℕ) (hh₀ : h₀ < p ^ m)
    (hH : jetH p m (γ i₀) (b i₀) σ h₀ ≠ 0) :
    ∃ G : Polynomial (Polynomial Fq), G ≠ 0 ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ π : Fq[X], π.Monic →
      Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        (∀ y : integralClosure Fq[X] K, ∃ z : integralClosure Fq[X] K,
          (z : K) = σ (y : K) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P) →
        π ∣ G.eval (derivative π) := by
  classical
  have hcol : collisionPoly p m I γ b σ ≠ 0 :=
    collisionPoly_ne_zero (Fq := Fq) (K := K) p m I γ b σ i₀ hi₀ h₀ hh₀ hH
  obtain ⟨G', hG'0, hdesc⟩ :=
    exists_descended_poly (Fq := Fq) (K := K) (collisionPoly p m I γ b σ) hcol
  obtain ⟨N₁, hN₁⟩ :=
    inPrime_collisionPoly_eval (Fq := Fq) (K := K) p m hp I γ b hint σ
  refine ⟨G', hG'0, N₁, fun N hN π hm hi hd P hP hPπ hfrob => ?_⟩
  exact hdesc π P hP hPπ (hN₁ N hN π hm hi hd P hP hPπ hfrob)

/-- **L2.S4. Separation of principal parts, Frobenius-normalized** (separation lemma for one
rank, after `x ↦ x^e`, `e = p^m`). `K/k` is finite Galois. Fix a finite index set `I` and lists
`a i ν, b i ν ∈ K`. Suppose that for all large `N`, every prime `P` of `O_K` above every monic
irreducible `π` of degree `N` makes `Σ_{i∈I} (d_N^e · Σ_ν a_{iν} b_{iν}^{q^N})^{p^i}` integral,
with `d_N = D_N⁻¹`. Then `Σ_ν a_{iν} ⊗ b_{iν} = 0` in `K ⊗_{kₑ} K` for every `i ∈ I`. -/
/- **E13 assembly route.** Suppose a tensor `i₀` is nonzero. E13-0 writes every `a i ν` as
`Σ γ^e θ^ℓ`; E13a `exists_nonzero_H_of_tensor_ne_zero` (with `c = γ^e`) gives `σ, h₀` with a nonzero
jet (bridge `Fin`/`range` sums to `jetH`); E13-local gives `G̃`. At arbitrarily large degrees
`N`, the cofinal count gives at least `c·q^N/N` primes `π` of degree `N` with a
Frobenius-`σ` prime above them, all satisfy `π ∣ G̃(π′)`, so C4 `card_bad_primes_le` bounds their
number by `c(q^{N−⌈N/p⌉} + q^{⌈N/p⌉})`; E13d `eventually_count_lt` contradicts. -/
theorem separation_normalized_of_cofinalCount [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (hCofinal : ∀ σ : K ≃ₐ[RatFunc Fq] K, FrobeniusCountCofinal σ)
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hp : p = ringChar Fq)
    (I : Finset ℕ) {r : ℕ} (a b : ℕ → Fin r → K)
    (hint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        IntegralAt P (∑ i ∈ I, ((algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ m) *
          ∑ ν, a i ν * b i ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i))) :
    ∀ i ∈ I, (∑ ν, a i ν ⊗ₜ[kPow Fq K p m] b i ν : K ⊗[kPow Fq K p m] K) = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀, hne⟩ := hcon
  have hpq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hγ := fun i ν => exists_pow_coeffs (Fq := Fq) (K := K) p m (a i ν)
  choose γ hγ using hγ
  have hc : ∀ ν (ℓ : Fin (p ^ m)), γ i₀ ν ℓ ^ (p ^ m) ∈ (iterateFrobenius K p m).fieldRange :=
    fun ν ℓ => ⟨γ i₀ ν ℓ, by simp [iterateFrobenius_def]⟩
  have ha : ∀ ν, a i₀ ν = ∑ ℓ : Fin (p ^ m), γ i₀ ν ℓ ^ (p ^ m) *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ) := by
    intro ν
    rw [hγ i₀ ν, Finset.sum_range (fun ℓ => γ i₀ ν ℓ ^ (p ^ m) *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)]
  obtain ⟨σ, h, hjet⟩ := exists_nonzero_H_of_tensor_ne_zero (Fq := Fq) (K := K) p m (a i₀) (b i₀)
    (fun ν ℓ => γ i₀ ν ℓ ^ (p ^ m)) hc ha hne
  have hjetH : jetH p m (γ i₀) (b i₀) σ h ≠ 0 := by
    intro h0
    apply hjet
    refine Eq.trans ?_ h0
    unfold jetH
    rw [Finset.sum_range (fun ℓ => (Nat.choose ℓ h.val : K) *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h.val) * ∑ ν, γ i₀ ν ℓ ^ (p ^ m) * σ (b i₀ ν))]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs with hle
    · rfl
    · have hlt : (ℓ : ℕ) < (h : ℕ) := not_le.mp hle
      rw [Nat.choose_eq_zero_of_lt hlt]; simp
  have hint' : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        IntegralAt P (∑ i ∈ I, ((algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ m) *
          ∑ ν, (∑ ℓ ∈ Finset.range (p ^ m),
            γ i ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) *
            b i ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)) := by
    obtain ⟨N₀, hN₀⟩ := hint
    refine ⟨N₀, fun N hN π hm hi hd P hP hPπ => ?_⟩
    have := hN₀ N hN π hm hi hd P hP hPπ
    simpa only [hγ] using this
  obtain ⟨G, hG0, N₁, hN₁⟩ := exists_collision_poly (Fq := Fq) (K := K) p m hp I γ b hint' σ i₀ hi₀
    h.val h.2 hjetH
  obtain ⟨c₂, hc₂⟩ := card_bad_primes_le (Fq := Fq) G hG0
  obtain ⟨c, hcpos, hCofinalσ⟩ := hCofinal σ
  obtain ⟨N₃, hN₃⟩ := eventually_count_lt (Fintype.card Fq) p c₂ hpq (Fact.out : p.Prime).two_le c hcpos
  obtain ⟨N, hN, hcount⟩ := hCofinalσ (max (max N₁ N₃) 1)
  have hsub : {π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
      ∃ P : Ideal (integralClosure Fq[X] K), P.IsPrime ∧
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} ∧
        ∀ y : integralClosure Fq[X] K, ∃ z : integralClosure Fq[X] K,
          (z : K) = σ (y : K) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P} ⊆
      {π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧ π ∣ G.eval (derivative π)} := by
    rintro π ⟨hm, hi, hd, P, hP, hPπ, hfrob⟩
    exact ⟨hm, hi, hd, hN₁ N (by omega) π hm hi hd P hP hPπ hfrob⟩
  have hfinN : ({π : Fq[X] | π.Monic ∧ π.natDegree = N} : Set Fq[X]).Finite := by
    haveI : Finite (Polynomial.degreeLT Fq (N + 1)) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq (N + 1)).symm.toEquiv
    refine (Set.toFinite ((Polynomial.degreeLT Fq (N + 1) : Submodule Fq Fq[X]) : Set Fq[X])).subset ?_
    rintro π ⟨hm, hd⟩
    rw [SetLike.mem_coe, Polynomial.mem_degreeLT]
    have : π ≠ 0 := hm.ne_zero
    rw [Polynomial.degree_eq_natDegree this, hd]
    exact_mod_cast Nat.lt_succ_self N
  have hfin : {π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
      π ∣ G.eval (derivative π)}.Finite :=
    hfinN.subset fun π hπ => ⟨hπ.1, hπ.2.2.1⟩
  have h1 := Set.ncard_le_ncard hsub hfin
  have h2 := hc₂ N (by omega)
  rw [← hp] at h2
  have hcast : ((({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
      π ∣ G.eval (derivative π)} : Set Fq[X]).ncard : ℕ) : ℝ) ≤
      (c₂ : ℝ) * (((Fintype.card Fq : ℝ)) ^ (N - (N + p - 1) / p) +
        ((Fintype.card Fq : ℝ)) ^ ((N + p - 1) / p)) := by
    exact_mod_cast h2
  have hlt := hN₃ N (by omega)
  have hcount' : c * (Fintype.card Fq : ℝ) ^ N / N ≤ ((({π : Fq[X] | π.Monic ∧ Irreducible π ∧
      π.natDegree = N ∧ π ∣ G.eval (derivative π)} : Set Fq[X]).ncard : ℕ) : ℝ) :=
    le_trans hcount (by exact_mod_cast h1)
  linarith

end CarlitzAxSchanuel.Arithmetic
