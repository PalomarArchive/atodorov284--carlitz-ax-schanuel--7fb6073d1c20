module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.LeadingCollision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankConjugateSeparation
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ConstantFieldEmbedding
public import CarlitzAxSchanuel.MixedRank.Arithmetic.PrimeFactorBridge
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CollisionDivisibility
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CollisionCount
public import CarlitzAxSchanuel.MixedRank.Arithmetic.NormPolynomial

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# SEP setup from a detected nonzero tensor

Given the data of the separation statement and a nonzero normalized tensor at the top
derivative order `bmax r₀`, we expand every coefficient `a r i b ν` in the `θ`-basis using
`exists_pow_coeffs`, apply `exists_nonzero_H_of_tensor_ne_zero_rank` to obtain a
rank-fixing Galois conjugate `σ` and a nonzero binomial jet, and assemble the `γ`-family and
the active triple for the leading collision analysis of `LeadingCollision.lean`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

/-- SEP setup from a detected nonzero tensor: expand the coefficients `a` in
the `θ`-basis via `exists_pow_coeffs`, obtain `σ` and a nonzero rank jet, and produce
the data `γ`, `r₀`, `i₀` and the active triple needed for `leading_collision_fixed`. -/
theorem exists_sepSetup_of_tensor_ne_zero
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m : ℕ) [Fact p.Prime] [CharP K p]
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r)
    (hconst : ∀ r ∈ R,
      ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard = qRank (Fq := Fq) r)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (htensor : ∃ r ∈ R, ∃ i ∈ I,
      ((∑ ν : Fin (n r), a r i (bmax r) ν ⊗ₜ[kRankPow (Fq := Fq) K p m r]
          c r i (bmax r) ν) : K ⊗[kRankPow (Fq := Fq) K p m r] K) ≠ 0) :
    ∃ (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
      (σ : K ≃ₐ[RatFunc Fq] K) (r₀ : ℕ) (i₀ : ℕ) (h : Fin (p ^ m)),
      r₀ ∈ R ∧ i₀ ∈ I ∧
      (∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
        a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
          γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) ∧
      (∀ z : K, z ^ (qRank (Fq := Fq) r₀) = z → σ z = z) ∧
      rankJetHf (Fq := Fq) (K := K) p m r₀ i₀ (bmax r₀) γ c σ h.val ≠ 0 ∧
      activeF (Fq := Fq) (K := K) p m γ c σ r₀ i₀ (bmax r₀) ∧
      (r₀, i₀, bmax r₀) ∈ allTripleSet bmax R I := by
  classical
  -- Expand every coefficient `a r i b ν` in the `θ`-basis over the `p^m`-th power subfield.
  have hexp : ∀ (r i b : ℕ) (ν : Fin (n r)), ∃ γ : ℕ → K,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ :=
    fun r i b ν => CarlitzAxSchanuel.Arithmetic.exists_pow_coeffs (Fq := Fq) (K := K) p m (a r i b ν)
  let γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K := fun r i b ν =>
    Classical.choose (hexp r i b ν)
  have hγspec : ∀ (r i b : ℕ) (ν : Fin (n r)),
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ :=
    fun r i b ν => Classical.choose_spec (hexp r i b ν)
  obtain ⟨r₀, hr₀, i₀, hi₀, hne⟩ := htensor
  have hr₀pos : 0 < r₀ := hRpos r₀ hr₀
  let γ₀ : Fin (n r₀) → ℕ → K := γ r₀ i₀ (bmax r₀)
  let a' : Fin (n r₀) → K := fun ν => a r₀ i₀ (bmax r₀) ν
  let b' : Fin (n r₀) → K := fun ν => c r₀ i₀ (bmax r₀) ν
  let c' : Fin (n r₀) → Fin (p ^ m) → K := fun ν ℓ => (γ₀ ν ℓ.val) ^ (p ^ m)
  have hc' : ∀ ν ℓ, c' ν ℓ ∈ (iterateFrobenius K p m).fieldRange := by
    intro ν ℓ
    refine RingHom.mem_fieldRange.mpr ⟨γ₀ ν ℓ.val, ?_⟩
    exact iterateFrobenius_def p m (γ₀ ν ℓ.val)
  have ha' : ∀ ν, a' ν = ∑ ℓ : Fin (p ^ m), c' ν ℓ *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ) := by
    intro ν
    change a r₀ i₀ (bmax r₀) ν = _
    rw [hγspec r₀ i₀ (bmax r₀) ν]
    symm
    have hsum := Fin.sum_univ_eq_sum_range (fun ℓ : ℕ =>
      (γ r₀ i₀ (bmax r₀) ν ℓ) ^ (p ^ m) *
        (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) (p ^ m)
    simpa [c', γ₀] using hsum
  obtain ⟨σ, h, hfix, hjet⟩ :=
    exists_nonzero_H_of_tensor_ne_zero_rank (Fq := Fq) (K := K) (p := p)
      m r₀ hr₀pos (hconst r₀ hr₀) a' b' c' hc' ha' hne
  -- Identify the binomial jet of with `rankJetHf`.
  have hjet_range :
      (∑ ℓ : Fin (p ^ m),
        if h ≤ ℓ then
          (Nat.choose ℓ.val h.val : K) *
            (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ.val - h.val) *
            (∑ ν, c' ν ℓ * σ (b' ν))
        else 0) =
      ∑ ℓ ∈ Finset.range (p ^ m),
        (Nat.choose ℓ h.val : K) *
          (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h.val) *
          (∑ ν, γ₀ ν ℓ ^ (p ^ m) * σ (b' ν)) := by
    let F : ℕ → K := fun ℓ =>
      (Nat.choose ℓ h.val : K) *
        (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h.val) *
        (∑ ν, γ₀ ν ℓ ^ (p ^ m) * σ (b' ν))
    have hstep1 :
        (∑ ℓ : Fin (p ^ m),
          if h ≤ ℓ then
            (Nat.choose ℓ.val h.val : K) *
              (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ.val - h.val) *
              (∑ ν, c' ν ℓ * σ (b' ν))
          else 0) =
        ∑ ℓ : Fin (p ^ m), if h.val ≤ ℓ.val then F ℓ.val else 0 := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hle : h ≤ ℓ
      · have hle' : h.val ≤ ℓ.val := Fin.le_def.mp hle
        rw [if_pos hle, if_pos hle']
      · have hle' : ¬ h.val ≤ ℓ.val := fun h' => hle (Fin.le_def.mpr h')
        rw [if_neg hle, if_neg hle']
    have hstep2 :
        (∑ ℓ : Fin (p ^ m), if h.val ≤ ℓ.val then F ℓ.val else 0) =
        ∑ ℓ ∈ Finset.range (p ^ m), if h.val ≤ ℓ then F ℓ else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ => if h.val ≤ ℓ then F ℓ else 0)]
    have hstep3 :
        (∑ ℓ ∈ Finset.range (p ^ m), if h.val ≤ ℓ then F ℓ else 0) =
        ∑ ℓ ∈ Finset.range (p ^ m), F ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rcases le_or_gt h.val ℓ with hle | hlt
      · rw [if_pos hle]
      · have hch : ℓ.choose h.val = 0 := Nat.choose_eq_zero_of_lt hlt
        rw [if_neg (not_le.mpr hlt)]
        simp only [F, hch, Nat.cast_zero, zero_mul]
    exact hstep1.trans (hstep2.trans hstep3)
  have hrank_ne : rankJetHf (Fq := Fq) (K := K) p m r₀ i₀ (bmax r₀) γ c σ h.val ≠ 0 := by
    unfold rankJetHf CarlitzAxSchanuel.Arithmetic.jetH
    rw [← hjet_range]
    exact hjet
  refine ⟨γ, σ, r₀, i₀, h, hr₀, hi₀, ?_, hfix, hrank_ne, ?_, ?_⟩
  · intro r hr i hi b hb ν
    exact hγspec r i b ν
  · exact ⟨h.val, h.isLt, hrank_ne⟩
  · exact mem_allTripleSet.mpr ⟨hr₀, hi₀, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩

/-- Twist of an irreducible polynomial remains irreducible. -/
lemma frobTwistPoly_irreducible {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (a : ℕ) {g : Fql[X]} (hg : Irreducible g) :
    Irreducible (frobTwistPoly (Fq := Fq) a g) := by
  let ψ : Fql ≃ₐ[Fq] Fql := (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
  simpa [frobTwistPoly, ψ] using
    (Irreducible.map (Polynomial.mapEquiv ψ.toRingEquiv) hg)

/-- At a prime `P` above `π`, the value `π(θ)` lies in the maximal ideal. -/
lemma inPrime_aeval_theta_pi
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [Algebra Fq K]
    [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    {π : Fq[X]} (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π}) :
    InPrime P (Polynomial.aeval (R := Fq) (A := K)
      (algebraMap (RatFunc Fq) K RatFunc.X) π) := by
  have hmem : algebraMap Fq[X] (integralClosure Fq[X] K) π ∈ P := by
    have : π ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := by
      rw [hPπ]; exact Ideal.mem_span_singleton.mpr dvd_rfl
    exact this
  have h := inPrime_of_mem (P := P) (algebraMap Fq[X] (integralClosure Fq[X] K) π) hmem
  have hcoee : ((algebraMap Fq[X] (integralClosure Fq[X] K) π :
      integralClosure Fq[X] K) : K) = algebraMap Fq[X] K π := by
    rw [IsScalarTower.algebraMap_apply Fq[X] (integralClosure Fq[X] K) K]
    rfl
  rw [hcoee] at h
  rw [aeval_theta_eq_algebraMap (Fq := Fq) (K := K) π]
  exact h

/-- **Factorization at a prime.** For a prime `P` of `O_K` above `π`, there is a
monic irreducible degree-`N/l` factor `g` of `π` over `Fql` with `g(θ) ∈ 𝔪_P`. -/
theorem exists_factor_inPrime
    {Fql K : Type*} [Field Fql] [Fintype Fql] [Field K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra Fql K] [Algebra Fq[X] K] [Algebra Fq K]
    [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq Fql K] [IsScalarTower Fq Fq[X] K]
    [IsScalarTower Fq (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (l N : ℕ) (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π}) :
    ∃ g : Fql[X], Irreducible g ∧ g.Monic ∧ g.natDegree = N / l ∧
      g ∣ π.map (algebraMap Fq Fql) ∧
      InPrime P (Polynomial.aeval (R := Fql) (A := K)
        (algebraMap (RatFunc Fq) K RatFunc.X) g) := by
  classical
  obtain ⟨g0, hg0irr, hg0monic, hg0deg, hg0dvd⟩ :=
    exists_frobTwistPoly_factor_dvd (Fq := Fq) l N hl hlN hfinrank hm hi hd
  have horbit := frobTwistPoly_orbit_product_eq (Fq := Fq) l N hl hlN hfinrank
    hm hi hd hg0irr hg0monic hg0deg hg0dvd
  have hπaeval : InPrime P (Polynomial.aeval (R := Fq) (A := K)
      (algebraMap (RatFunc Fq) K RatFunc.X) π) :=
    inPrime_aeval_theta_pi (Fq := Fq) (K := K) P hPπ
  have hprod' : InPrime P (Polynomial.aeval (R := Fql) (A := K)
      (algebraMap (RatFunc Fq) K RatFunc.X)
      (∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g0)) := by
    have hmap : Polynomial.aeval (R := Fql) (A := K)
        (algebraMap (RatFunc Fq) K RatFunc.X)
        (Polynomial.map (algebraMap Fq Fql) π) =
        Polynomial.aeval (R := Fq) (A := K) (algebraMap (RatFunc Fq) K RatFunc.X) π :=
      Polynomial.aeval_map_algebraMap (R := Fq) (A := Fql) (B := K)
        (x := algebraMap (RatFunc Fq) K RatFunc.X) π
    rw [← horbit, hmap]
    exact hπaeval
  -- convert to ideal membership of integral lifts
  let w : ℕ → integralClosure Fq[X] K := fun a =>
    aevalIC (Fq := Fq) (Fql := Fql) (K := K) (frobTwistPoly (Fq := Fq) a g0)
  have haevalIC_prod : aevalIC (Fq := Fq) (Fql := Fql) (K := K)
      (∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g0) =
      ∏ a ∈ Finset.range l, w a := by
    apply Subtype.ext
    rw [aevalIC_coe]
    have hcoe : ((∏ a ∈ Finset.range l, w a : integralClosure Fq[X] K) : K) =
        ∏ a ∈ Finset.range l, (w a : K) :=
      map_prod (Subalgebra.val _) w (Finset.range l)
    rw [hcoe, map_prod]
    refine Finset.prod_congr rfl fun a ha => ?_
    exact (aevalIC_coe (Fq := Fq) (Fql := Fql) (K := K)
      (frobTwistPoly (Fq := Fq) a g0)).symm
  have hmem_prod : (∏ a ∈ Finset.range l, w a) ∈ P := by
    have hin := (inPrime_iff_mem_of_integral (Fq := Fq) (Fql := Fql) (K := K) (P := P)
      (∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a g0)).mp hprod'
    rw [haevalIC_prod] at hin
    exact hin
  have hmem_exists : ∃ a ∈ Finset.range l, w a ∈ P := by
    have key : ∀ s : Finset ℕ, (∏ a ∈ s, w a) ∈ P → ∃ a ∈ s, w a ∈ P := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro h
          simp only [Finset.prod_empty] at h
          exact absurd ((Ideal.eq_top_iff_one P).mpr h) (Ideal.IsPrime.ne_top ‹P.IsPrime›)
      | insert b s hb ih =>
          intro h
          rw [Finset.prod_insert hb] at h
          rcases (‹P.IsPrime›).mem_or_mem h with hb' | hs'
          · exact ⟨b, Finset.mem_insert_self b s, hb'⟩
          · obtain ⟨a, ha, hwa⟩ := ih hs'
            exact ⟨a, Finset.mem_insert_of_mem ha, hwa⟩
    exact key (Finset.range l) hmem_prod
  obtain ⟨a, ha, hwa⟩ := hmem_exists
  refine ⟨frobTwistPoly (Fq := Fq) a g0, frobTwistPoly_irreducible a hg0irr,
    frobTwistPoly_monic a hg0monic, ?_, ?_, ?_⟩
  · rw [frobTwistPoly_natDegree a hg0irr.ne_zero, hg0deg]
  · rw [horbit]
    exact Finset.dvd_prod_of_mem _ ha
  · exact (inPrime_iff_mem_of_integral (Fq := Fq) (Fql := Fql) (K := K) (P := P)
      (frobTwistPoly (Fq := Fq) a g0)).mpr (by simpa [w] using hwa)

/-- Divisibility of the norm collision polynomial at a prime `P` attached to the
degree-`N/l` factor `g` of `π`.  From the leading cancellation equation at `P`, the denominator congruence, the clearing identity, and the norm/specialization identity,
one obtains `g ∣ evalConj l G g`.  The place hypothesis `hP_g` records that `P` corresponds to
the factor `g` (i.e. contraction of `P` to `Fql[θ]` is generated by `g`). -/
theorem g_dvd_evalConj_of_refined_collision
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l N : ℕ) [Fact p.Prime] [CharP K p]
    (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N)
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ allTripleSet bmax R I,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hInactive : InPrime P
      (∑ x ∈ inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
        hasseNormExpansion (Fq := Fq) (K := K) p m N x.1 x.2.1 x.2.2 γ c ^
          (p ^ x.2.1)))
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql))
    (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (G : MvPolynomial (Option (Fin l)) Fql)
    (hGdecomp : G = clearedNormPolynomial (Fql := Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))
    (hcoeff_int : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
      IsIntegral (Polynomial Fql)
        (algebraMap (Polynomial Fql) K d * τ (
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ).coeff μ)))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) ↔ g ∣ h) :
    g ∣ evalConj (Fq := Fq) l G g := by
  classical
  obtain ⟨x0, hx0, hactx0⟩ := hact
  have hx0ts : x0 ∈ tripleSet bmax R I N := by
    rw [tripleSet_eq_allTripleSet bmax R I N hRdvd]
    exact hx0
  have hact_ts : ∃ x ∈ tripleSet bmax R I N,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 :=
    ⟨x0, hx0ts, hactx0⟩
  have hLead : InPrime P
      (∑ x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
        ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
          leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
            (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
          (p ^ x.2.1)) := by
    have h := inPrime_leading_pole_equation_refined (Fq := Fq) (K := K)
      p m N hN hdiv hm hi hd P hPπ hunram σ hfrob R hRpos hRdvd n bmax I a c γ
      ha hγ hc hint hact_ts hInactive
    rwa [activeTopWeightSet_eq_topCollisionSet (Fq := Fq) (K := K) p m N bmax R I
      γ c σ hRdvd] at h
  let P0 : MvPolynomial (Fin l) K :=
    normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  let Gs : MvPolynomial (Option (Fin l)) K :=
    collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  have hno_gs : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → Gs.coeff μ = 0 := by
    intro μ hμ
    dsimp only [Gs, collisionPolyOption]
    exact noNone_rename_some P0 μ hμ
  have hnorm' : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K) Gs := by
    simpa only [Gs] using hnorm
  have hno : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0 :=
    noNone_coeff_of_norm_eq (Fql := Fql) (K := K) (l := l) d G' Gs hno_gs hnorm'
  have hEvalP : InPrime P (MvPolynomial.aeval
      (fun o : Option (Fin l) => match o with
        | none => algebraMap (RatFunc Fq) K RatFunc.X
        | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
            ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))) Gs) := by
    exact inPrime_aeval_normalizedCollisionPolynomial (Fq := Fq) (Fql := Fql) (K := K)
      p m l N hl hfinrank hlN hN hdiv bmax R I hRpos hrlR hRdvd P a c γ hγ hc
      hm hi hd hPπ hunram σ hfrob hgirr hgmonic hgdeg hgdvd hθeq hFqcompat hP_g hLead
  have hdint : IntegralAt P (algebraMap (Polynomial Fql) K d) :=
    integralAt_of_isIntegral_poly_Fql (Fql := Fql) (K := K) (P := P) hFqcompat hθeq
      (isIntegral_algebraMap (R := Polynomial Fql) (A := K) (x := d))
  have hfacint : ∀ τ : K ≃ₐ[RatFunc Fql] K,
      IntegralAt P (algebraMap (Polynomial Fql) K d *
        τ (MvPolynomial.aeval
          (fun o : Option (Fin l) => match o with
            | none => algebraMap (RatFunc Fq) K RatFunc.X
            | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
                ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))) := by
    intro τ
    exact integralAt_norm_factor_aeval (Fql := Fql) (K := K) (Fq := Fq)
      hθeq hFqcompat P d
      (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ)
      hcoeff_int τ
  exact dvd_evalConj_of_inPrime_aeval (Fq := Fq) (Fql := Fql) (K := K)
    p m l hl bmax R I γ c σ d G' G P g hGdecomp hnorm hno hθeq hdint
    hEvalP hfacint (fun h hh => (hP_g h).mp hh)




/-- **Per-prime collision-to-divisibility.** Assemble the prime-factor
correspondence, the refined leading collision equation, and the norm
polynomial divisibility criterion of at a single prime `P` above `π`: there is a monic
irreducible factor `g` of `π` over `Fql` of degree `N / l` with `g(θ) ∈ 𝔪_P` and
`g ∣ evalConj l G g`. -/
theorem perPrime_factor_dvd_evalConj_of_refined_collision
    {Fql K : Type*} [Field Fql] [Fintype Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [Algebra Fq K]
    [Algebra Fq Fql]
    [IsScalarTower Fq Fql K]
    [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l N : ℕ) [Fact p.Prime] [CharP K p]
    (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N)
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ allTripleSet bmax R I,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hInactive : InPrime P
      (∑ x ∈ inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
        hasseNormExpansion (Fq := Fq) (K := K) p m N x.1 x.2.1 x.2.2 γ c ^
          (p ^ x.2.1)))
    (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (G : MvPolynomial (Option (Fin l)) Fql)
    (hGdecomp : G = clearedNormPolynomial (Fql := Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))
    (hcoeff_int : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
      IsIntegral (Polynomial Fql)
        (algebraMap (Polynomial Fql) K d * τ (
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ).coeff μ)))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a)) :
    ∃ g : Fql[X], Irreducible g ∧ g.Monic ∧ g.natDegree = N / l ∧
      g ∣ π.map (algebraMap Fq Fql) ∧
      g ∣ evalConj (Fq := Fq) l G g := by
  obtain ⟨g, hgirr, hgmonic, hgdeg, hgdvd, hgmem⟩ :=
    exists_factor_inPrime (Fq := Fq) (Fql := Fql) (K := K) l N hl hfinrank hlN
      hm hi hd P hPπ
  have hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (R := Fql) (A := K)
        (θK (Fq := Fq) (K := K)) h) ↔ g ∣ h :=
    inPrime_aeval_iff_dvd (Fq := Fq) (Fql := Fql) (K := K) P hgirr hgmem
  have hP_g' : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (R := K) (A := K)
        (algebraMap (RatFunc Fq) K RatFunc.X) (h.map (algebraMap Fql K))) ↔ g ∣ h := by
    intro h
    rw [Polynomial.aeval_map_algebraMap (R := Fql) (A := K) (B := K)
      (x := algebraMap (RatFunc Fq) K RatFunc.X) h]
    exact hP_g h
  refine ⟨g, hgirr, hgmonic, hgdeg, hgdvd, ?_⟩
  exact g_dvd_evalConj_of_refined_collision (Fq := Fq) (Fql := Fql) (K := K)
    p m l N hl hfinrank hlN hN hdiv bmax R I hRpos hrlR hRdvd P hm hi hd hPπ
    hunram σ hfrob a c γ ha hγ hc hint hact hInactive hgirr hgmonic hgdeg hgdvd
    d G' G hGdecomp hnorm hcoeff_int hθeq hFqcompat hP_g'


/-! ### Compatibility data for the constant-field embedding -/

section ConstantFieldCompat

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [Algebra Fq K]
  [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]
variable {l : ℕ}

/-- The constant subfield `Fql ⊆ K` is scalar-compatible with `RatFunc Fql`. -/
lemma constantFieldEmbedding_isScalarTower_fql (C : ConstantFieldEmbedding Fq K p l) :
    IsScalarTower C.Fql (RatFunc C.Fql) K := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  have hC : algebraMap C.Fql (RatFunc C.Fql) c =
      algebraMap (Polynomial C.Fql) (RatFunc C.Fql) (Polynomial.C c) := by
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  rw [hC, C.algebraRatFunc_poly_compat (Polynomial.C c)]
  simp

attribute [instance] constantFieldEmbedding_isScalarTower_fql

/-- Canonical `Polynomial Fql`-algebra structure on `K` induced by `RatFunc C.Fql → K`. -/
noncomputable instance constantFieldEmbedding_polyAlgebra
    (C : ConstantFieldEmbedding Fq K p l) : Algebra (Polynomial C.Fql) K :=
  ((algebraMap (RatFunc C.Fql) K).comp
    (algebraMap (Polynomial C.Fql) (RatFunc C.Fql))).toAlgebra

/-- The polynomial and rational-function algebra structures on `K` form a tower. -/
noncomputable instance constantFieldEmbedding_isScalarTower_poly
    (C : ConstantFieldEmbedding Fq K p l) :
    IsScalarTower (Polynomial C.Fql) (RatFunc C.Fql) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma constantFieldEmbedding_theta_eq (C : ConstantFieldEmbedding Fq K p l) :
    algebraMap (Polynomial C.Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X := by
  change algebraMap (RatFunc C.Fql) K
    (algebraMap (Polynomial C.Fql) (RatFunc C.Fql) Polynomial.X) = _
  rw [RatFunc.algebraMap_X]
  exact C.theta_compat

lemma constantFieldEmbedding_fqX_compat (C : ConstantFieldEmbedding Fq K p l) (a : Fq) :
    algebraMap C.Fql K (algebraMap Fq C.Fql a) =
      algebraMap Fq[X] K (Polynomial.C a) := by
  rw [← IsScalarTower.algebraMap_apply Fq C.Fql K a,
    IsScalarTower.algebraMap_apply Fq Fq[X] K a]
  congr 1

end ConstantFieldCompat

/-- **Via the constant-field embedding.** Per-prime collision-to-divisibility
wrapped in the data `C: ConstantFieldEmbedding Fq K p l`: the factor `g` lives over
`C.Fql` and the compatibility hypotheses `hθeq`, `hFqcompat` are discharged from `C`. -/
theorem perPrime_factor_dvd_evalConj_of_constantFieldEmbedding
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [Algebra Fq K]
    [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (p m : ℕ) [Fact p.Prime] [CharP K p]
    {l : ℕ}
    (C : ConstantFieldEmbedding Fq K p l)
    (N : ℕ) (hl : 0 < l) (hlN : l ∣ N)
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ allTripleSet bmax R I,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hInactive : InPrime P
      (∑ x ∈ inactiveTopWeightSet (Fq := Fq) (K := K) p m N bmax R I γ c σ,
        hasseNormExpansion (Fq := Fq) (K := K) p m N x.1 x.2.1 x.2.2 γ c ^
          (p ^ x.2.1)))
    (d : Polynomial C.Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial C.Fql))
    (G : MvPolynomial (Option (Fin l)) C.Fql)
    (hGdecomp : G = clearedNormPolynomial (Fql := C.Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial C.Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc C.Fql] K,
        MvPolynomial.C (algebraMap (Polynomial C.Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))
    (hcoeff_int : ∀ (τ : K ≃ₐ[RatFunc C.Fql] K) (μ : Option (Fin l) →₀ ℕ),
      IsIntegral (Polynomial C.Fql)
        (algebraMap (Polynomial C.Fql) K d * τ (
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ).coeff μ))) :
    ∃ g : C.Fql[X], Irreducible g ∧ g.Monic ∧ g.natDegree = N / l ∧
      g ∣ π.map (algebraMap Fq C.Fql) ∧
      g ∣ evalConj (Fq := Fq) l G g := by
  classical
  exact perPrime_factor_dvd_evalConj_of_refined_collision (Fq := Fq) (Fql := C.Fql) (K := K)
    p m l N hl C.finrank_eq hlN hN hdiv bmax R I hRpos hrlR hRdvd P hm hi hd hPπ
    hunram σ hfrob a c γ ha hγ hc hint hact hInactive d G' G hGdecomp hnorm hcoeff_int
    (constantFieldEmbedding_theta_eq C) (constantFieldEmbedding_fqX_compat C)


/-! ### Eventual integrality of fixed algebraic elements at all primes of large degree -/

section EventuallyIntegral

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]

/-- Any fixed algebraic element of `K` is integral at every prime `P` above every monic
irreducible `π` of sufficiently large degree. -/
lemma eventually_integralAt_of_algebraic (x : K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        IntegralAt P x := by
  have hxalg : IsAlgebraic (RatFunc Fq) x := IsAlgebraic.of_finite (RatFunc Fq) x
  obtain ⟨N₀, hN₀⟩ := eventually_integralAway (Fq := Fq) (K := K) x hxalg
  refine ⟨N₀, fun N hN π hm hi hd P hP hPπ => ?_⟩
  have hIA : IntegralAway (Fq := Fq) π x := hN₀ π hi (by omega)
  exact integralAt_of_integralAway (Fq := Fq) (K := K) K (AlgHom.id (RatFunc Fq) K)
    hi x (by simpa using hIA) P hPπ

/-- Finite versions of `eventually_integralAt_of_algebraic` hold simultaneously for a finite
set of fixed algebraic elements. -/
lemma eventually_integralAt_finset (S : Finset K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        ∀ x ∈ S, IntegralAt P x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun N _ π _ _ _ P _ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
      obtain ⟨Na, hNa⟩ := eventually_integralAt_of_algebraic (Fq := Fq) (K := K) a
      obtain ⟨Ns, hNs⟩ := ih
      refine ⟨max Na Ns, fun N hN π hm hi hd P hP hPπ x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hNa N (le_of_max_le_left hN) π hm hi hd P hP hPπ
      · exact hNs N (le_of_max_le_right hN) π hm hi hd P hP hPπ x hxs

end EventuallyIntegral

/-- **With constant-field data.** Contradiction from a cofinal degree progression and
per-prime factor-divisibility into `evalConj l G g`, taking the base constant field `Fql` from
the embedding `C`. -/
theorem contradiction_of_cofinal_progression_of_constantFieldEmbedding
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [Algebra Fq K]
    [IsScalarTower Fq Fq[X] K] [IsScalarTower Fq (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    (p l : ℕ) [Fact p.Prime] [CharP K p] (hp : p = ringChar Fq) (hl : 0 < l)
    (C : ConstantFieldEmbedding Fq K p l)
    (G : MvPolynomial (Option (Fin l)) C.Fql) (hG : G ≠ 0)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (c : ℝ) (hc : 0 < c)
    (hcount : ∀ N₀ : ℕ, ∃ N ≥ N₀, 0 < N ∧ l ∣ N ∧
      c * (Fintype.card Fq : ℝ) ^ N / N ≤
        (frobPrimes (Fq := Fq) K σ N).ncard)
    (hdiv : ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → l ∣ N →
      ∀ π ∈ frobPrimes (Fq := Fq) K σ N,
        ∃ g : C.Fql[X], g.Monic ∧ g.natDegree = N / l ∧
          g ∣ Polynomial.map (algebraMap Fq C.Fql) π ∧
          g ∣ evalConj (Fq := Fq) l G g) :
    False := by
  exact contradiction_of_cofinal_progression (Fq := Fq) (Fql := C.Fql) (K := K)
    p l hp hl C.finrank_eq G hG σ c hc hcount hdiv

end CarlitzAxSchanuel
