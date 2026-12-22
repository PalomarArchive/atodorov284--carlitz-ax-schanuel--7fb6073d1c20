module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullTopBridge
public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullCollision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullDivisibility
public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullLocalCollision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationAssembly
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankFrobeniusParity
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Progression
public import CarlitzAxSchanuel.MixedRank.Arithmetic.CollisionCount
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Comparison
public import CarlitzAxSchanuel.MixedRank.Arithmetic.PrimeFactorBridge
public import CarlitzAxSchanuel.MixedRank.Arithmetic.LocalJetInterface

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Complete proof of normalized multi-rank separation via full local jets

Proves `separation_multi_normalized_of_cofinalCount_full` with no inactivity hypothesis. The local expansion at a prime comes from
`nonempty_localExpansion` in `Arithmetic/LocalJetInterface.lean`.
-/

namespace CarlitzAxSchanuel

open Polynomial
open scoped TensorProduct
open CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Helper: `Fintype.card Fq = p ^ f` for some `f: ℕ` when `p = ringChar Fq` is prime. -/
private lemma exists_card_eq_prime_pow {p : ℕ} [Fact p.Prime] (hp : p = ringChar Fq) :
    ∃ f : ℕ, Fintype.card Fq = p ^ f := by
  haveI : CharP Fq p := by subst hp; exact inferInstance
  obtain ⟨f, hf⟩ := FiniteField.card Fq p
  exact ⟨f.val, hf.2⟩

/-- Helper: the finite set of algebraic elements in `K` that need to be integral at `P`
for the full local-jet collision argument. -/
noncomputable def sepIntegralSet
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (R' I : Finset ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) : Finset K := by
  classical
  exact R'.biUnion fun r =>
    I.biUnion fun i =>
      (Finset.range (bmax r + 1)).biUnion fun b =>
        (Finset.univ : Finset (Fin (n r))).biUnion fun ν =>
          {a r i b ν, c r i b ν, σ (c r i b ν)} ∪
            (Finset.range (B + 1)).image (fun j => J.jet (a r i b ν) j)

/-- **Multi-rank separation of principal parts (normalized), full local-jet proof.**

No inactivity hypothesis is needed; the local expansions come from
`nonempty_localExpansion`. -/
theorem separation_multi_normalized_of_cofinalCount_full
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (hCofinal : ∀ σ : K ≃ₐ[RatFunc Fq] K,
      CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinal σ)
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hp : p = ringChar Fq)
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r)
    (hconst : ∀ r ∈ R,
      ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard = qRank (Fq := Fq) r)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (hint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] K), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} →
        CarlitzAxSchanuel.Arithmetic.IntegralAt P
          (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
            (∑ b ∈ Finset.range (bmax r + 1),
              (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
              ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i))) :
    ∀ r ∈ R, ∀ i ∈ I,
      ((∑ ν : Fin (n r), a r i (bmax r) ν ⊗ₜ[kRankPow (Fq := Fq) K p m r]
          c r i (bmax r) ν) : K ⊗[kRankPow (Fq := Fq) K p m r] K) = 0 := by
  classical
  -- Establish the canonical `Fq`-algebra tower on `K`.
  letI : Algebra Fq K := (algebraMap Fq[X] K |>.comp (algebraMap Fq Fq[X])).toAlgebra
  haveI : IsScalarTower Fq Fq[X] K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Fq (RatFunc Fq) K :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq) x,
        ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K]
      rfl
  by_contra hnot
  push_neg at hnot
  -- Step 1: Extract a Galois conjugate `σ` and a nonzero top binomial jet.
  obtain ⟨γ, σ, r₀, i₀, h, hr₀R, hi₀I, ha, hfix₀, hjet, -, -⟩ :=
    exists_sepSetup_of_tensor_ne_zero (Fq := Fq) (K := K) p m R hRpos hconst n bmax I a c hnot
  -- Step 2: Extract a cofinal Frobenius progression with fixed active rank pattern.
  obtain ⟨c₀, hc₀, a₀, hprog⟩ :=
    exists_frobenius_progression_fixed_active_ranks (Fq := Fq) (K := K) σ (hCofinal σ) R hRpos
  let R' : Finset ℕ := R.filter (fun r => r ∣ a₀.val)
  have hR'sub : R' ⊆ R := Finset.filter_subset _ _
  have hR'pos : ∀ r ∈ R', 0 < r := fun r hr => hRpos r (hR'sub hr)
  have hR'const : ∀ r ∈ R',
      ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard = qRank (Fq := Fq) r :=
    fun r hr => hconst r (hR'sub hr)
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hp_pow : ∃ f : ℕ, Fintype.card Fq = p ^ f := exists_card_eq_prime_pow hp
  -- Step 3: Show `r₀ ∈ R'` using rank parity at any Frobenius prime of `σ`.
  have hr₀_mem : r₀ ∈ R' := by
    obtain ⟨N₁, hN₁, hbound₁, hpat₁⟩ := hprog 1
    have hN₁pos : 0 < N₁ := by omega
    have hpos_rhs : (0 : ℝ) < c₀ * (Fintype.card Fq : ℝ) ^ N₁ / (N₁ : ℝ) := by
      have hqR : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card Fq)
      have hN₁R : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁pos
      positivity
    have hncard_pos : 0 < (frobPrimes (Fq := Fq) K σ N₁).ncard := by
      have : (0 : ℝ) < ((frobPrimes (Fq := Fq) K σ N₁).ncard : ℝ) := lt_of_lt_of_le hpos_rhs hbound₁
      exact_mod_cast this
    obtain ⟨π₁, hπ₁⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
    obtain ⟨-, -, -, P₁, hP₁prime, -, hwit₁⟩ := hπ₁
    letI : P₁.IsPrime := hP₁prime
    have hfrob₁ := inPrime_frob_sub_of_witness (Fq := Fq) σ P₁ hwit₁
    have hr₀_dvd_N₁ : r₀ ∣ N₁ :=
      (rank_dvd_iff_sigma_fixes (Fq := Fq) (K := K) p σ P₁ hfrob₁
        (hRpos r₀ hr₀R) hp_pow (hconst r₀ hr₀R)).mpr hfix₀
    exact Finset.mem_filter.mpr ⟨hr₀R, (hpat₁ r₀ hr₀R).mp hr₀_dvd_N₁⟩
  have hR'ne : R'.Nonempty := ⟨r₀, hr₀_mem⟩
  -- Step 4: Constant-field embedding `F_{q^l} ⊆ K` for `l = lcm R'`.
  let l : ℕ := Finset.lcm R' id
  have hl : 0 < l := active_lcm_pos R a₀.val hRpos
  have hrlR : ∀ r ∈ R', r ∣ l := fun r hr => Finset.dvd_lcm hr
  obtain ⟨C⟩ := exists_constantFieldEmbedding (Fq := Fq) (K := K) (p := p) hp R' hR'pos hR'ne hR'const
  haveI : Fintype (K ≃ₐ[RatFunc C.Fql] K) := Fintype.ofFinite _
  -- Step 5: Algebraic Taylor-shift jets of precision `B = max_{r ∈ R'} p^m (bmax r + 1)`.
  let B : ℕ := R'.sup (fun r => p ^ m * (bmax r + 1))
  have hB : ∀ r ∈ R', p ^ m * (bmax r + 1) ≤ B :=
    fun r hr => Finset.le_sup (f := fun r => p ^ m * (bmax r + 1)) hr
  obtain ⟨J⟩ := nonempty_thetaShiftJets (Fq := Fq) K B
  let Jc : ℕ → ℕ → ℕ → K := fullJetCoeff (Fq := Fq) B J p m bmax a c σ
  -- Step 6: The detected pair `(r₀, i₀)` is full-jet active, so the full top set is nonempty.
  have hjet_eq : ∑ ν : Fin (n r₀), J.jet (a r₀ i₀ (bmax r₀) ν) h.val * σ (c r₀ i₀ (bmax r₀) ν) =
      rankJetHf (Fq := Fq) (K := K) p m r₀ i₀ (bmax r₀) γ c σ h.val := by
    have hh_le_B : h.val ≤ B := by
      have h1 : h.val ≤ p ^ m := Nat.le_of_lt h.isLt
      have h2 : p ^ m ≤ p ^ m * (bmax r₀ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact (h1.trans h2).trans (hB r₀ hr₀_mem)
    exact sum_jet_eq_rankJetHf (Fq := Fq) B J p m bmax a c γ σ r₀ i₀ h.val h.isLt hh_le_B
      (fun ν => ha r₀ hr₀R i₀ hi₀I (bmax r₀) (Finset.mem_range.mpr (Nat.lt_succ_self _)) ν)
  have hact₀ : fullJetActive (Fq := Fq) B J p m bmax a c σ r₀ i₀ :=
    (pairTopRho_gt_mul_bmax_of_jet_ne_zero (Fq := Fq) B J p m bmax a c σ r₀ i₀ h.val h.isLt
      (by rwa [hjet_eq])).1
  have hex : ∃ r ∈ R', ∃ i ∈ I, fullJetActive (Fq := Fq) B J p m bmax a c σ r i :=
    ⟨r₀, hr₀_mem, i₀, hi₀I, hact₀⟩
  have hJne : (fullTopSet p m bmax R' I Jc).Nonempty := by
    rw [fullTopSet_eq_jetTopSet]
    exact jetTopSet_nonempty (Fq := Fq) B J p m bmax R' I a c σ hex
  -- Step 7: Norm descent to a fixed nonzero polynomial `G` over `C.Fql`.
  obtain ⟨d, G', G, hd, hG'0, hGne, hGdecomp, hnorm, hcoeff_int⟩ :=
    exists_cleared_norm_polynomial_full (K := K) (Fql := C.Fql)
      p m l hl bmax R' I hR'pos hrlR Jc hJne
  -- Step 8: Uniform bounds for integrality, unramifiedness, `hint`, and `q^N ≥ B`.
  let S : Finset K := sepIntegralSet B J R' I bmax a c σ
  obtain ⟨N_int, hN_int⟩ := eventually_integralAt_finset (Fq := Fq) (K := K) S
  obtain ⟨bad, hbad⟩ := exists_finite_unramified_excluded (Fq := Fq) (K := K)
  let N_unram : ℕ := bad.sup Polynomial.natDegree + 1
  obtain ⟨N_hint, hN_hint⟩ := hint
  let N_div : ℕ := max (max (max N_hint N_int) (max N_unram B)) 1
  -- Step 9: Compare upper bound and exponential comparison against cofinal count.
  obtain ⟨Cbad, hCbad⟩ :=
    ncard_conjugate_bad_le (Fq := Fq) (Fql := C.Fql) p l hp hl C.finrank_eq G hGne
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨N_sg, hsg⟩ :=
    eventually_conjugate_count_lt (Fintype.card Fq) p l hq2 hp2 hl (Cbad : ℝ) c₀ hc₀
  obtain ⟨N, hNmax, hlower, hpat⟩ := hprog (max N_div N_sg)
  have hNpos : 0 < N := by omega
  have hN_hint' : N_hint ≤ N := by omega
  have hN_int' : N_int ≤ N := by omega
  have hN_unram' : N_unram ≤ N := by omega
  have hN_B' : B ≤ N := by omega
  have hN_sg' : N_sg ≤ N := by omega
  have hfilt : R.filter (fun r => r ∣ N) = R' := by
    ext r
    simp only [R', Finset.mem_filter]
    constructor
    · rintro ⟨hr, hdiv⟩; exact ⟨hr, (hpat r hr).mp hdiv⟩
    · rintro ⟨hr, hdiv⟩; exact ⟨hr, (hpat r hr).mpr hdiv⟩
  have hlN : l ∣ N := activeRankLcm_dvd_of_pattern R a₀.val N hpat
  have hRdvd : ∀ r ∈ R', r ∣ N := fun r hr => (hpat r (hR'sub hr)).mpr (Finset.mem_filter.mp hr).2
  have hQ : ∀ r ∈ R', p ^ m * (bmax r + 1) ≤ Fintype.card Fq ^ N := by
    intro r hr
    have h1 : p ^ m * (bmax r + 1) ≤ N := (hB r hr).trans hN_B'
    have h2 : N ≤ Fintype.card Fq ^ N := by
      exact Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hq2 N)
    exact h1.trans h2
  -- Step 10: Every prime in `frobPrimes K σ N` is a conjugate bad prime for `G`.
  have hsubset : frobPrimes (Fq := Fq) K σ N ⊆ conjugateBadPrimes (Fq := Fq) l G N := by
    intro π hπ
    obtain ⟨hm, hi, hdeg, P, hPprime, hPπ, hwit⟩ := hπ
    letI : P.IsPrime := hPprime
    have hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)) :=
      inPrime_frob_sub_of_witness (Fq := Fq) σ P hwit
    have hnotbad : π ∉ bad := by
      intro hmem
      have hle : π.natDegree ≤ bad.sup Polynomial.natDegree :=
        Finset.le_sup (f := Polynomial.natDegree) hmem
      omega
    have hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2 :=
      hbad π hm hi hnotbad P hPprime hPπ
    have hSint : ∀ x ∈ S, IntegralAt P x := hN_int N hN_int' π hm hi hdeg P hPprime hPπ
    have ha_int : ∀ r ∈ R', ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (a r i b ν) := by
      intro r hr i hiI b hb ν
      refine hSint _ ?_
      simp only [S, sepIntegralSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_and]
      exact ⟨r, hr, i, hiI, b, by omega, ν, Or.inl (Or.inl rfl)⟩
    have hc_int : ∀ r ∈ R', ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (c r i b ν) := by
      intro r hr i hiI b hb ν
      refine hSint _ ?_
      simp only [S, sepIntegralSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_and]
      exact ⟨r, hr, i, hiI, b, by omega, ν, Or.inl (Or.inr (Or.inl rfl))⟩
    have hSig_int : ∀ r ∈ R', ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν, IntegralAt P (σ (c r i b ν)) := by
      intro r hr i hiI b hb ν
      refine hSint _ ?_
      simp only [S, sepIntegralSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_and]
      exact ⟨r, hr, i, hiI, b, by omega, ν, Or.inl (Or.inr (Or.inr rfl))⟩
    have hJet_int : ∀ r ∈ R', ∀ i ∈ I, ∀ b ≤ bmax r, ∀ j ≤ B, ∀ ν,
        IntegralAt P (J.jet (a r i b ν) j) := by
      intro r hr i hiI b hb j hj ν
      refine hSint _ ?_
      simp only [S, sepIntegralSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
        Finset.mem_union, Finset.mem_image, true_and]
      exact ⟨r, hr, i, hiI, b, by omega, ν, Or.inr ⟨j, by omega, rfl⟩⟩
    have hint_P : IntegralAt P (∑ r ∈ R'.filter (fun r => r ∣ N), ∑ i ∈ I,
        (∑ b ∈ Finset.range (bmax r + 1),
          hasseTerm (Fq := Fq) (K := K) p m N r i b a c) ^ (p ^ i)) := by
      have h1 := hN_hint N hN_hint' π hm hi hdeg P hPprime hPπ
      have hfilt' : R'.filter (fun r => r ∣ N) = R' :=
        Finset.filter_true_of_mem hRdvd
      rw [hfilt', ← hfilt]
      exact h1
    -- Construct local expansion at `P`.
    obtain ⟨L⟩ := nonempty_localExpansion (Fq := Fq) p P π hm hi hPπ hunram B J
    -- Full-top collision equation with NO `hInactive`.
    have hColl : InPrime P (∑ x ∈ fullTopSet p m bmax R' I Jc,
        (((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹) ^ (p ^ m) *
          Jc x.1 x.2.1 x.2.2) ^ (p ^ x.2.1)) := by
      rw [fullTopSet_eq_jetTopSet]
      exact inPrime_full_top_collision (Fq := Fq) p m N hNpos hm hi hdeg P hPπ B J L
        σ hfrob R' I hR'pos hRdvd bmax a c ha_int hc_int hJet_int hSig_int hB hQ hint_P hex
    have hJc_int : ∀ x ∈ fullTopSet p m bmax R' I Jc, IntegralAt P (Jc x.1 x.2.1 x.2.2) := by
      intro x hx
      rw [fullTopSet_eq_jetTopSet] at hx
      obtain ⟨hxR, hxI, -, -, -⟩ := (mem_jetTopSet B J p m bmax R' I a c σ).mp hx
      exact integralAt_fullJetCoeff P B J p m bmax a c σ x.1 x.2.1 x.2.2
        (hJet_int x.1 hxR x.2.1 hxI) (hSig_int x.1 hxR x.2.1 hxI) (hB x.1 hxR)
    -- Extract a monic degree-`N/l` factor `g` of `π` over `C.Fql` with `g(θ) ∈ 𝔪_P`.
    obtain ⟨g, hgirr, hgmonic, hgdeg, hgdvd, hgmem⟩ :=
      exists_factor_inPrime (Fq := Fq) (Fql := C.Fql) (K := K) l N hl C.finrank_eq hlN
        hm hi hdeg P hPπ
    have hP_g : ∀ f : C.Fql[X],
        InPrime P (Polynomial.aeval (R := C.Fql) (A := K)
          (algebraMap (RatFunc Fq) K RatFunc.X) f) ↔ g ∣ f :=
      inPrime_aeval_iff_dvd (Fq := Fq) (Fql := C.Fql) (K := K) P hgirr hgmem
    have hP_g' : ∀ f : C.Fql[X],
        InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
          (f.map (algebraMap C.Fql K))) ↔ g ∣ f := by
      intro f
      rw [Polynomial.aeval_map_algebraMap (R := C.Fql) (A := K) (B := K)
        (x := algebraMap (RatFunc Fq) K RatFunc.X) f]
      exact hP_g f
    -- Per-prime factor divisibility `g ∣ evalConj l G g` with NO `hInactive`.
    have hdvd_eval : g ∣ evalConj (Fq := Fq) l G g :=
      g_dvd_evalConj_of_full_collision (Fq := Fq) (Fql := C.Fql) (K := K) (n := n)
        p m l N hl C.finrank_eq hlN hNpos bmax R' I hR'pos hrlR hRdvd Jc
        P hm hi hdeg hPπ hgirr hgmonic hgdeg hgdvd d G' G hGdecomp hnorm hcoeff_int
        (constantFieldEmbedding_theta_eq C) (constantFieldEmbedding_fqX_compat C)
        hP_g' hJc_int hColl
    exact ⟨hm, hi, hdeg, g, hgmonic, hgdeg, hgdvd, hdvd_eval⟩
  -- Step 11: Final cardinality contradiction.
  have hBfin : (conjugateBadPrimes (Fq := Fq) l G N).Finite :=
    (finite_monic_natDegree (L := Fq) N).subset fun π hπ => ⟨hπ.1, hπ.2.2.1⟩
  have hNcard : (frobPrimes (Fq := Fq) K σ N).ncard ≤
      (conjugateBadPrimes (Fq := Fq) l G N).ncard :=
    Set.ncard_le_ncard hsubset hBfin
  have hNcardR : ((frobPrimes (Fq := Fq) K σ N).ncard : ℝ) ≤
      ((conjugateBadPrimes (Fq := Fq) l G N).ncard : ℝ) := by
    exact_mod_cast hNcard
  have hCNTreal : ((conjugateBadPrimes (Fq := Fq) l G N).ncard : ℝ) ≤
      (Cbad : ℝ) * ((Fintype.card Fq : ℝ) ^ (N - (N / l + p - 1) / p) +
        (Fintype.card Fq : ℝ) ^ (N - N / l + (N / l + p - 1) / p)) := by
    have h := hCbad N hNpos hlN
    exact_mod_cast h
  have hle : c₀ * (Fintype.card Fq : ℝ) ^ N / N ≤
      (Cbad : ℝ) * ((Fintype.card Fq : ℝ) ^ (N - (N / l + p - 1) / p) +
        (Fintype.card Fq : ℝ) ^ (N - N / l + (N / l + p - 1) / p)) :=
    hlower.trans (hNcardR.trans hCNTreal)
  exact (not_lt_of_ge hle) (hsg N hN_sg')

end CarlitzAxSchanuel
