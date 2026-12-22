module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count
public import CarlitzAxSchanuel.MixedRank.Arithmetic.Conjugate
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ExceptionalContribution
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RegularContribution

@[expose] public section

set_option warningAsError false

/-!
# Counting bad factors and bad primes

The conjugate-factor count. The partial contributions live in
`ExceptionalContribution.lean` and `RegularContribution.lean`; this file assembles them.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

private lemma s3f6b_prime_dvd_finset_prod {ι M : Type*} [CommMonoidWithZero M]
    (q : M) (hq : Prime q) (s : Finset ι) (f : ι → M)
    (hdiv : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp at hdiv
      exact False.elim (hq.not_isUnit (isUnit_of_dvd_one hdiv))
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hdiv
      rcases hq.dvd_mul.mp hdiv with hfa | hrest
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · rcases ih hrest with ⟨b, hb, hfb⟩
        exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

private theorem s3f6b_witness_irreducible {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {l N : ℕ} (hl : 0 < l) (hdiv : l ∣ N)
    (hdeg : Module.finrank Fq Fql = l) {π : Fq[X]}
    (hπmonic : π.Monic) (hπirr : Irreducible π) (hπdeg : π.natDegree = N)
    {g : Fql[X]} (hgmonic : g.Monic) (hgdeg : g.natDegree = N / l)
    (hgdvd : g ∣ π.map (algebraMap Fq Fql)) : Irreducible g := by
  classical
  have hNpos : 0 < N := by rw [← hπdeg]; exact hπirr.natDegree_pos
  have hvpos : 0 < N / l := Nat.div_pos (Nat.le_of_dvd hNpos hdiv) hl
  have hg0 : g ≠ 0 := hgmonic.ne_zero
  have hgnunit : ¬ IsUnit g := by
    intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hgdeg] at hdeg0
    omega
  obtain ⟨h, hIrr, hhdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgnunit hg0
  obtain ⟨f, hfIrr, hfMonic, hfDeg, hfdvd⟩ :=
    exists_frobTwistPoly_factor_dvd l N hl hdiv hdeg hπmonic hπirr hπdeg
  have horbit := frobTwistPoly_orbit_product_eq l N hl hdiv hdeg
    hπmonic hπirr hπdeg hfIrr hfMonic hfDeg hfdvd
  have hprime : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hprod : h ∣ ∏ a ∈ Finset.range l, frobTwistPoly (Fq := Fq) a f := by
    rw [← horbit]
    exact dvd_trans hhdvd hgdvd
  obtain ⟨a, ha, hhtwist⟩ := s3f6b_prime_dvd_finset_prod h hprime
    (Finset.range l) (fun a => frobTwistPoly (Fq := Fq) a f) hprod
  have htwistIrr : Irreducible (frobTwistPoly (Fq := Fq) a f) := by
    let ψ : Fql ≃ₐ[Fq] Fql := (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ a
    simpa [frobTwistPoly, ψ] using
      (Irreducible.map (Polynomial.mapEquiv ψ.toRingEquiv) hfIrr)
  have hassoc : Associated (frobTwistPoly (Fq := Fq) a f) h := by
    rcases (htwistIrr.dvd_iff).mp hhtwist with hu | hassoc
    · exact False.elim (hIrr.not_isUnit hu)
    · exact hassoc
  have hnormIrr : Irreducible (normalize h) := by
    exact (normalize_associated h).irreducible_iff.mpr hIrr
  have hnormMonic : (normalize h).Monic := Polynomial.monic_normalize hIrr.ne_zero
  have hnormAssoc : Associated (normalize h) h := normalize_associated h
  have hnormEq : normalize h = frobTwistPoly (Fq := Fq) a f :=
    Polynomial.eq_of_monic_of_associated hnormMonic
      (frobTwistPoly_monic (Fq := Fq) a hfMonic) (hnormAssoc.trans hassoc.symm)
  have hnormDeg : (normalize h).natDegree = N / l := by
    rw [hnormEq, frobTwistPoly_natDegree (Fq := Fq) a hfIrr.ne_zero, hfDeg]
  have hnormDvd : normalize h ∣ g := hnormAssoc.dvd_iff_dvd_left.mpr hhdvd
  have hgeq : g = normalize h := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hnormMonic hgmonic
      hnormDvd ?_
    rw [hgdeg, hnormDeg]
  rw [hgeq]
  exact hnormIrr

private theorem s3f6b_finite_monic_natDegree {K : Type*} [Field K] [Fintype K]
    (v : ℕ) : ({g : K[X] | g.Monic ∧ g.natDegree = v} : Set K[X]).Finite := by
  classical
  let B := Polynomial.degreeLT K (v + 1)
  letI : Finite B := Finite.of_equiv _ (Polynomial.degreeLTEquiv K (v + 1)).symm.toEquiv
  have hB : (B : Set K[X]).Finite := Set.toFinite _
  apply hB.subset
  intro g hg
  change g ∈ (Polynomial.degreeLT K (v + 1) : Submodule K K[X])
  rw [Polynomial.mem_degreeLT]
  have hg0 : g ≠ 0 := hg.1.ne_zero
  rw [Polynomial.degree_eq_natDegree hg0, hg.2]
  exact_mod_cast Nat.lt_succ_self v

/-- **Interface.** Every bad degree-`N` prime supplies an irreducible factor of
degree `N / l` that divides its evaluated conjugate polynomial. Such a factor determines at
most one bad prime, so the bad-prime set injects into the corresponding set of bad factors. -/
theorem s3f6b_conjugate_bad_ncard_le {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l N : ℕ) (hl : 0 < l) (hdiv : l ∣ N)
    (hdeg : Module.finrank Fq Fql = l)
    (G : MvPolynomial (Option (Fin l)) Fql) :
    (conjugateBadPrimes (Fq := Fq) l G N).ncard ≤
      ({g : Fql[X] | g.Monic ∧ Irreducible g ∧ g.natDegree = N / l ∧
        g ∣ evalConj (Fq := Fq) l G g} : Set Fql[X]).ncard := by
  classical
  let PSet := conjugateBadPrimes (Fq := Fq) l G N
  let FSet : Set Fql[X] := {g | g.Monic ∧ Irreducible g ∧
    g.natDegree = N / l ∧ g ∣ evalConj (Fq := Fq) l G g}
  have hPfinite : PSet.Finite := by
    apply (s3f6b_finite_monic_natDegree (K := Fq) N).subset
    intro π hπ
    change π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧ _ at hπ
    exact ⟨hπ.1, hπ.2.2.1⟩
  have hFfinite : FSet.Finite := by
    apply (s3f6b_finite_monic_natDegree (K := Fql) (N / l)).subset
    intro g hg
    change g.Monic ∧ Irreducible g ∧ g.natDegree = N / l ∧ _ at hg
    exact ⟨hg.1, hg.2.2.1⟩
  let PType := {π : Fq[X] // π ∈ PSet}
  let FType := {g : Fql[X] // g ∈ FSet}
  letI : Fintype PType := hPfinite.fintype
  letI : Fintype FType := hFfinite.fintype
  have hdata (π : PType) :
      π.1.Monic ∧ Irreducible π.1 ∧ π.1.natDegree = N ∧
        ∃ g : Fql[X], g.Monic ∧ g.natDegree = N / l ∧
          g ∣ π.1.map (algebraMap Fq Fql) ∧
          g ∣ evalConj (Fq := Fq) l G g := by
    exact π.2
  let badG (π : PType) : Fql[X] := Classical.choose (hdata π).2.2.2
  have hbadG (π : PType) :
      (badG π).Monic ∧ (badG π).natDegree = N / l ∧
        badG π ∣ π.1.map (algebraMap Fq Fql) ∧
        badG π ∣ evalConj (Fq := Fq) l G (badG π) :=
    Classical.choose_spec (hdata π).2.2.2
  let φ : PType → FType := fun π => ⟨badG π, by
    have hp := hdata π
    have hg := hbadG π
    refine ⟨hg.1, ?_, hg.2.1, hg.2.2.2⟩
    exact s3f6b_witness_irreducible hl hdiv hdeg hp.1 hp.2.1 hp.2.2.1
      hg.1 hg.2.1 hg.2.2.1⟩
  have hφinj : Function.Injective φ := by
    intro π π' hEq
    apply Subtype.ext
    have hgg : badG π = badG π' := congrArg Subtype.val hEq
    have hp := hdata π
    have hp' := hdata π'
    have hg := hbadG π
    have hg' := hbadG π'
    have hgi := s3f6b_witness_irreducible hl hdiv hdeg hp.1 hp.2.1 hp.2.2.1
      hg.1 hg.2.1 hg.2.2.1
    have hgi' := s3f6b_witness_irreducible hl hdiv hdeg hp'.1 hp'.2.1 hp'.2.2.1
      hg'.1 hg'.2.1 hg'.2.2.1
    have horbit := frobTwistPoly_orbit_product_eq l N hl hdiv hdeg
      hp.1 hp.2.1 hp.2.2.1 hgi hg.1 hg.2.1 hg.2.2.1
    have horbit' := frobTwistPoly_orbit_product_eq l N hl hdiv hdeg
      hp'.1 hp'.2.1 hp'.2.2.1 hgi' hg'.1 hg'.2.1 hg'.2.2.1
    have hmap : π.1.map (algebraMap Fq Fql) = π'.1.map (algebraMap Fq Fql) := by
      rw [horbit, hgg, ← horbit']
    exact (Polynomial.map_injective (algebraMap Fq Fql)
      (algebraMap Fq Fql).injective) hmap
  calc
    PSet.ncard = Fintype.card PType := (Set.fintypeCard_eq_ncard PSet).symm
    _ ≤ Fintype.card FType := Fintype.card_le_of_injective φ hφinj
    _ = FSet.ncard := Set.fintypeCard_eq_ncard FSet

/-- A nonzero collision polynomial has only the stated number of bad monic
irreducible factors of degree `v`. The constant may depend on `G`, `l`, and `p`, but not on `v`.
The two terms correspond to the regular derivative fibers and to exceptional tuples of the other
coefficient polynomials. -/
theorem s3f6a_bad_factor_count {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p l : ℕ) [Fact p.Prime] (hp : p = ringChar Fq) (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l)
    (G : MvPolynomial (Option (Fin l)) Fql) (hG : G ≠ 0) :
    ∃ C : ℕ, ∀ v : ℕ, 0 < v →
      ({g : Fql[X] | g.Monic ∧ Irreducible g ∧ g.natDegree = v ∧
        g ∣ evalConj (Fq := Fq) l G g} : Set Fql[X]).ncard ≤
        C * ((Fintype.card Fq) ^ (l * v - (v + p - 1) / p) +
          (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p)) := by
  classical
  obtain ⟨e, he0⟩ := s3f6a_exists_basis_one (Fq := Fq) l hl hdeg
  obtain ⟨C0, hC0⟩ := s3f6a_exceptional_contribution (Fq := Fq) (Fql := Fql)
    p l hp hl hdeg e he0 G hG
  obtain ⟨C1, hC1⟩ := s3f6a_regular_contribution (Fq := Fq) (Fql := Fql)
    p l hp hl hdeg e he0 G hG
  refine ⟨C0 + C1, ?_⟩
  intro v hv
  let Bset : Set Fql[X] :=
    {g | g.Monic ∧ Irreducible g ∧ g.natDegree = v ∧
      g ∣ evalConj (Fq := Fq) l G g}
  let Tset : Set (Fin v → Fin l → Fq) :=
    {c | let g : Fql[X] := s3f6aMonicOfTable (Fq := Fq) e c
      Irreducible g ∧ g.natDegree = v ∧ g ∣ evalConj (Fq := Fq) l G g}
  let Zfull : Set (Fin v → Fin l → Fq) :=
    {c | evalConj (Fq := Fq) l G (s3f6aMonicOfTable (Fq := Fq) e c) = 0}
  let Nfull : Set (Fin v → Fin l → Fq) :=
    {c | let g : Fql[X] := s3f6aMonicOfTable (Fq := Fq) e c
      Irreducible g ∧ g.natDegree = v ∧
        evalConj (Fq := Fq) l G g ≠ 0 ∧ g ∣ evalConj (Fq := Fq) l G g}
  have hback : ∀ (g : Fql[X]) (hg : g ∈ Bset),
      s3f6aMonicOfTable (Fq := Fq) e
        (monicLowerCoeffTable (Fq := Fq) l v e (Polynomial.MonicDegreeEq.mk g hg.1 hg.2.2.1)) = g := by
    intro g hg
    rw [s3f6aMonicOfTable]
    exact (s3f6a_monic_eq_Xpow_add_lower (Fq := Fq) e
      (Polynomial.MonicDegreeEq.mk g hg.1 hg.2.2.1)).symm
  have hBcard : Bset.ncard = Tset.ncard := by
    refine Set.ncard_congr
      (fun g hg => monicLowerCoeffTable (Fq := Fq) l v e (Polynomial.MonicDegreeEq.mk g hg.1 hg.2.2.1))
      ?_ ?_ ?_
    · intro g hg
      have hgback := hback g hg
      dsimp only [Tset]
      rw [Set.mem_ofPred_eq]
      rw [hgback]
      exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
    · intro g1 g2 hg1 hg2 hEq
      rw [← hback g1 hg1, ← hback g2 hg2]
      exact congrArg (fun c => s3f6aMonicOfTable (Fq := Fq) e c) hEq
    · intro c hc
      dsimp only [Tset] at hc
      refine ⟨s3f6aMonicOfTable (Fq := Fq) e c, ?_, ?_⟩
      · exact ⟨s3f6aMonicOfTable_monic (Fq := Fq) e c, hc.1, hc.2.1, hc.2.2⟩
      · simpa using s3f6aMonicOfTable_table (Fq := Fq) e c
  have hsub : Tset ⊆ Zfull ∪ Nfull := by
    intro c hc
    dsimp only [Tset] at hc
    by_cases hzero : evalConj (Fq := Fq) l G
        (s3f6aMonicOfTable (Fq := Fq) e c) = 0
    · left
      exact hzero
    · right
      dsimp only [Nfull]
      exact ⟨hc.1, hc.2.1, hzero, hc.2.2⟩
  have hdisj : Disjoint Zfull Nfull := by
    rw [Set.disjoint_left]
    intro c hz hn
    dsimp only [Zfull] at hz
    dsimp only [Nfull] at hn
    exact hn.2.2.1 hz
  have hTle : Tset.ncard ≤ Zfull.ncard + Nfull.ncard := by
    have h1 : Tset.ncard ≤ (Zfull ∪ Nfull).ncard := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hdisj] at h1
    exact h1
  have hZ : Zfull.ncard ≤ C0 * (Fintype.card Fq) ^
      (l * v - v + (v + p - 1) / p) := by
    simpa only [Zfull] using hC0 v hv
  have hN : Nfull.ncard ≤ C1 * (Fintype.card Fq) ^
      (l * v - (v + p - 1) / p) := by
    simpa only [Nfull] using hC1 v hv
  change Bset.ncard ≤ (C0 + C1) *
    ((Fintype.card Fq) ^ (l * v - (v + p - 1) / p) +
      (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p))
  calc
    Bset.ncard = Tset.ncard := hBcard
    _ ≤ Zfull.ncard + Nfull.ncard := hTle
    _ ≤ C0 * (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p) +
          C1 * (Fintype.card Fq) ^ (l * v - (v + p - 1) / p) :=
        Nat.add_le_add hZ hN
    _ ≤ (C0 + C1) * (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p) +
          (C0 + C1) * (Fintype.card Fq) ^ (l * v - (v + p - 1) / p) := by
        exact Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.le_add_right C0 C1))
          (Nat.mul_le_mul_right _ (Nat.le_add_left C1 C0))
    _ = (C0 + C1) *
        ((Fintype.card Fq) ^ (l * v - (v + p - 1) / p) +
          (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p)) := by
        rw [Nat.mul_add]
        rw [Nat.add_comm ((C0 + C1) *
          (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p))
          ((C0 + C1) * (Fintype.card Fq) ^ (l * v - (v + p - 1) / p))]

/-- **Conjugate-factor count** Uniform bound on the number of bad primes. -/
theorem ncard_conjugate_bad_le {Fql : Type*} [Field Fql] [Fintype Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p l : ℕ) [Fact p.Prime] (hp : p = ringChar Fq) (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l)
    (G : MvPolynomial (Option (Fin l)) Fql) (hG : G ≠ 0) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N → l ∣ N →
      (conjugateBadPrimes (Fq := Fq) l G N).ncard ≤
        c * ((Fintype.card Fq) ^ (N - (N / l + p - 1) / p) +
          (Fintype.card Fq) ^ (N - N / l + (N / l + p - 1) / p)) := by
  obtain ⟨C, hC⟩ := s3f6a_bad_factor_count p l hp hl hdeg G hG
  refine ⟨C, ?_⟩
  intro N hN hdiv
  have hle : l ≤ N := Nat.le_of_dvd hN hdiv
  have hv : 0 < N / l := Nat.div_pos hle hl
  have hfactor := hC (N / l) hv
  have hprime := s3f6b_conjugate_bad_ncard_le l N hl hdiv hdeg G
  calc
    (conjugateBadPrimes (Fq := Fq) l G N).ncard ≤
        ({g : Fql[X] | g.Monic ∧ Irreducible g ∧ g.natDegree = N / l ∧
          g ∣ evalConj (Fq := Fq) l G g} : Set Fql[X]).ncard := hprime
    _ ≤ C * ((Fintype.card Fq) ^ (l * (N / l) - (N / l + p - 1) / p) +
        (Fintype.card Fq) ^ (l * (N / l) - N / l + (N / l + p - 1) / p)) := hfactor
    _ = C * ((Fintype.card Fq) ^ (N - (N / l + p - 1) / p) +
        (Fintype.card Fq) ^ (N - N / l + (N / l + p - 1) / p)) := by
      rw [Nat.mul_div_cancel' hdiv]

end CarlitzAxSchanuel
