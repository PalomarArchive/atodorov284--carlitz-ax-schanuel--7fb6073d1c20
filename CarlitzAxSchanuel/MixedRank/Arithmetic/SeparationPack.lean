module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.IntegralityModel
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankTensor
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationWrapper

@[expose] public section

set_option warningAsError false

/-!
#: multi-rank algebraic trunc-integral pair vanishing

Packages (`activeTail_integralAway_of_truncIntegral`), the canonical separation
families `sepA`/`sepC`, (`separation_tensors_over_kRankPow_of_integralAway`) and (`tensor_eq_zero_of_pow_rank`) into `pairVanishes_multi_of_truncIntegral_of_cofinalCount`.
The conclusion is the pair-tensor vanishing for the top operator `U^{r,b_r}` at each
retained block, in the form consumed by (`UrankTop` paired with `blockRestrict`).
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]

private lemma iterateFrobeniusEquiv_symm_pow_eq' {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] [PerfectRing K p] (m i : ℕ) (him : i ≤ m) (y : K) :
    ((iterateFrobeniusEquiv K p i).symm y) ^ (p ^ m) = y ^ (p ^ (m - i)) := by
  let e := iterateFrobeniusEquiv K p i
  have h1 : (e.symm y) ^ (p ^ i) = y := by
    have h3 : e (e.symm y) = (e.symm y) ^ (p ^ i) := by
      dsimp only [e]
      rw [iterateFrobeniusEquiv_def]
    rw [← h3, e.apply_symm_apply]
  calc
    (e.symm y) ^ (p ^ m) = (e.symm y) ^ (p ^ i * p ^ (m - i)) := by
      rw [← pow_add, Nat.add_sub_cancel' him]
    _ = ((e.symm y) ^ (p ^ i)) ^ (p ^ (m - i)) := by rw [pow_mul]
    _ = y ^ (p ^ (m - i)) := by rw [h1]

private lemma sepA_eq_zero_of_bmaxRank_lt
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (α : Fin s) (v ℓ : ℕ) (r' : ℕ) (hr' : r' ∈ sepRanks B) (b : ℕ)
    (hb : bmaxRank B (L * Q) r' < b) (row : Fin B.totalOutputs) :
    sepA (Fq := Fq) B C p f L Q α v r' ℓ b row = 0 := by
  obtain ⟨i0, hi0⟩ := (mem_sepRanks_iff B r').mp hr'
  subst hi0
  rw [bmaxRank_eq_of_rank] at hb
  exact sepA_eq_zero_of_blockLeading_lt (Fq := Fq) B C p f L Q α v ℓ i0 b hb row

/-- Multi-rank algebraic trunc-integral pair vanishing from the cofinal
Chebotarev count, in the top-operator form. -/
theorem pairVanishes_multi_of_truncIntegral_of_cofinalCount
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
    (hp : p = ringChar Fq)
    (B : Blocks) (f : ℕ) (hf : Fintype.card Fq = p ^ f) {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries K p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries K p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B K p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B K p) * R = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f R) :
    ∀ i ∈ retainedBlocks B (L * Q),
      PairVanishesSubfield (Fq := Fq) (C := K) (p := p) (r := B.rank i)
        (fun α ν => UrankTop (Fq := Fq) p B (L * Q) i
          (bmaxRank B (L * Q) (B.rank i)) α ν)
        (fun ν β => R (B.inputEquiv ⟨i, ν⟩) β) := by
  classical
  letI : Algebra Fq[X] K :=
    ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq[X] (RatFunc Fq) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : PerfectRing K p := IsAlgClosed.perfectRing K p
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  have hLa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((L i j).coeff t) :=
    fun i j t => isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf L hLI i j t
  have hRa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((R i j).coeff t) :=
    fun i j t => isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf R hRI i j t
  intro i hi
  change PairVanishesOver (C := K) (p := p) (kBlock (Fq := Fq) K (B.rank i))
    (fun α ν => UrankTop (Fq := Fq) p B (L * Q) i
      (bmaxRank B (L * Q) (B.rank i)) α ν)
    (fun ν β => R (B.inputEquiv ⟨i, ν⟩) β)
  intro i0 j0 α β
  let A := L * Q
  let r := B.rank i
  let bf : ℕ → ℕ := fun r' => bmaxRank B A r'
  let v := i0 + j0
  let Afun : (r' : ℕ) → ℕ → ℕ → Fin (sepWidth B r') → K :=
    sepA (Fq := Fq) B K p f L Q α v
  let Cfun : (r' : ℕ) → ℕ → ℕ → Fin (sepWidth B r') → K :=
    sepC (Fq := Fq) B K R β v
  have hrmem : B.rank i ∈ sepRanks B := (mem_sepRanks_iff B (B.rank i)).mpr ⟨i, rfl⟩
  have hi0mem : i0 ∈ sepIdxSet v := by
    dsimp [sepIdxSet, v]
    exact Finset.mem_range.mpr (by omega)
  have hbf_eq : bf (B.rank i) = blockLeading B A i := by
    dsimp [bf, A]
    exact bmaxRank_eq_of_rank B (L * Q) i
  have hbf_le : ∀ r' ∈ sepRanks B, bf r' ≤ sepBmax B r' := by
    intro r' hr'
    obtain ⟨i', hi'⟩ := (mem_sepRanks_iff B r').mp hr'
    subst hi'
    dsimp [bf, sepBmax]
    rw [bmaxRank_eq_of_rank, blockOfRank_rank]
    exact blockLeading_le B A i'
  obtain ⟨N0h, hN0h⟩ := sepA_hint_integralAway (Fq := Fq) B K p f hf P Q hP hQ hPa hQa
    L R hL hR hLI hRI α β v
  have hHintBf : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway (Fq := Fq) π
        (∑ r' ∈ (sepRanks B).filter (fun r' => r' ∣ N), ∑ i' ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (bf r' + 1),
            (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r' N b)) ^ (p ^ i') *
              ∑ row : Fin (sepWidth B r'),
                Afun r' i' b row *
                  (Cfun r' i' b row) ^ (Fintype.card Fq ^ N * p ^ i')) := by
    refine ⟨N0h, fun N hN π hm hi' hd => ?_⟩
    have hBig := hN0h N hN π hm hi' hd
    have hEq : (∑ r' ∈ (sepRanks B).filter (fun r' => r' ∣ N), ∑ i' ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (bf r' + 1),
            (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r' N b)) ^ (p ^ i') *
              ∑ row : Fin (sepWidth B r'),
                Afun r' i' b row *
                  (Cfun r' i' b row) ^ (Fintype.card Fq ^ N * p ^ i'))
        = (∑ r' ∈ (sepRanks B).filter (fun r' => r' ∣ N), ∑ i' ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r' + 1),
            (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r' N b)) ^ (p ^ i') *
              ∑ row : Fin (sepWidth B r'),
                Afun r' i' b row *
                  (Cfun r' i' b row) ^ (Fintype.card Fq ^ N * p ^ i')) := by
      refine Finset.sum_congr rfl fun r' hr' => ?_
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have hr'R : r' ∈ sepRanks B := (Finset.mem_filter.mp hr').1
      have hsub : Finset.range (bf r' + 1) ⊆ Finset.range (sepBmax B r' + 1) :=
        Finset.range_subset_range.mpr (by have := hbf_le r' hr'R; omega)
      refine Finset.sum_subset hsub ?_
      intro b hb hbnot
      have hbgt : bf r' < b := by
        have h1 := Finset.mem_range.mp hb
        have h2 : ¬ b < bf r' + 1 := fun hlt => hbnot (Finset.mem_range.mpr hlt)
        omega
      have hz : ∀ row : Fin (sepWidth B r'),
          Afun r' i' b row = 0 := fun row =>
        sepA_eq_zero_of_bmaxRank_lt (Fq := Fq) B K p f L Q α v i' r' hr'R b hbgt row
      simp [hz]
    rw [hEq]
    exact hBig
  have ha_alg : ∀ r' ∈ sepRanks B, ∀ i' ∈ sepIdxSet v, ∀ b ≤ bf r',
      ∀ ν : Fin (sepWidth B r'), IsAlgebraic (RatFunc Fq) (Afun r' i' b ν) := by
    intro r' hr' i' hi' b hb ν
    exact sepA_isAlgebraic (Fq := Fq) B K p f L Q hLa hQa α v r' i' b ν
  have hc_alg : ∀ r' ∈ sepRanks B, ∀ i' ∈ sepIdxSet v, ∀ b ≤ bf r',
      ∀ ν : Fin (sepWidth B r'), IsAlgebraic (RatFunc Fq) (Cfun r' i' b ν) := by
    intro r' hr' i' hi' b hb ν
    exact sepC_isAlgebraic (Fq := Fq) B K R hRa β v r' i' b ν
  obtain ⟨m, E, a', c', hEfin, hEgal, hEconst, hIle, ha', hc'⟩ :=
    exists_galois_model_with_roots (Fq := Fq) (K := K) (p := p)
      (sepRanks B) (sepRanks_pos B) (sepWidth B) (sepIdxSet v) bf Afun Cfun ha_alg hc_alg
  have hsep := separation_tensors_over_kRankPow_of_integralAway (Fq := Fq) (K := K) (p := p)
    hCofinal hp (sepRanks B) (sepRanks_pos B) (sepWidth B) bf (sepIdxSet v)
    Afun Cfun ha_alg hc_alg hHintBf m E a' c' hEfin hEgal hEconst hIle ha' hc'
  have hsep_r := hsep (B.rank i) hrmem i0 hi0mem
  let U : Fin s → Fin (B.width i) → SkewSeries K p := fun α ν =>
    UrankTop (Fq := Fq) p B A i (bmaxRank B A (B.rank i)) α ν
  let aK : Fin (B.width i) → K := fun ν =>
    (iterateFrobeniusEquiv K p i0).symm ((U α ν).coeff i0)
  let bK : Fin (B.width i) → K := fun ν =>
    (R (B.inputEquiv ⟨i, ν⟩) β).coeff j0
  let aE : Fin (B.width i) → E := fun ν =>
    a' (B.rank i) i0 (bf (B.rank i)) (topRow B A i ν)
  let bE : Fin (B.width i) → E := fun ν =>
    c' (B.rank i) i0 (bf (B.rank i)) (topRow B A i ν)
  have hsepA_eq : ∀ ν : Fin (B.width i),
      Afun (B.rank i) i0 (bf (B.rank i)) (topRow B A i ν) = (U α ν).coeff i0 := by
    intro ν
    dsimp only [Afun, U, bf]
    rw [bmaxRank_eq_of_rank B A i]
    exact sepA_rowTop_eq_UrankTop_coeff (Fq := Fq) B p f i0 v hf hfpos L Q α i hi ν
      (by dsimp [v]; omega)
  have hsepC_eq : ∀ ν : Fin (B.width i),
      Cfun (B.rank i) i0 (bf (B.rank i)) (topRow B A i ν) =
        (R (B.inputEquiv ⟨i, ν⟩) β).coeff j0 := by
    intro ν
    dsimp only [Cfun, sepC]
    rw [outputColumn_topRow]
    have hv : v - i0 = j0 := by dsimp [v]; omega
    rw [hv]
  have hAroot_zero : ∀ row : Fin B.totalOutputs,
      (∀ ν : Fin (B.width i), row ≠ topRow B A i ν) →
      a' (B.rank i) i0 (bf (B.rank i)) row = 0 := by
    intro row hnot
    have hsep0 : Afun (B.rank i) i0 (bf (B.rank i)) row = 0 := by
      dsimp only [Afun, bf]
      rw [bmaxRank_eq_of_rank B A i]
      exact sepA_eq_zero_of_not_topRow (Fq := Fq) B K p f L Q α v i0 i row hnot
    have hroot := ha' (B.rank i) hrmem i0 hi0mem (bf (B.rank i)) (le_refl _) row
    rw [hsep0, zero_pow (pow_ne_zero _ hp_ne)] at hroot
    exact E.val.injective (by simpa using hroot)
  let fT : Fin B.totalOutputs → E ⊗[kRankPow (Fq := Fq) E p m (B.rank i)] E :=
    fun row => a' (B.rank i) i0 (bf (B.rank i)) row ⊗ₜ[kRankPow (Fq := Fq) E p m (B.rank i)]
      c' (B.rank i) i0 (bf (B.rank i)) row
  have htop_inj : ∀ ν1 ∈ (Finset.univ : Finset (Fin (B.width i))),
      ∀ ν2 ∈ (Finset.univ : Finset (Fin (B.width i))),
        topRow B A i ν1 = topRow B A i ν2 → ν1 = ν2 := by
    intro ν1 _ ν2 _ h
    have h' := congrArg B.outputEquiv.symm h
    rw [symm_topRow B A i ν1, symm_topRow B A i ν2] at h'
    cases h'
    rfl
  have hcollapse : (∑ row : Fin B.totalOutputs, fT row) =
      ∑ ν : Fin (B.width i), fT (topRow B A i ν) := by
    have hzero : ∀ row ∈ (Finset.univ : Finset (Fin B.totalOutputs)),
        row ∉ Finset.univ.image (fun ν : Fin (B.width i) => topRow B A i ν) → fT row = 0 := by
      intro row _ hrow
      have hnot : ∀ ν : Fin (B.width i), row ≠ topRow B A i ν := by
        intro ν h
        exact hrow (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, h.symm⟩)
      simp [fT, hAroot_zero row hnot]
    have h1 := Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (fun ν : Fin (B.width i) => topRow B A i ν))) hzero
    rw [← h1]
    exact Finset.sum_image htop_inj
  have ha_val : ∀ ν : Fin (B.width i),
      (E.val : E →ₐ[RatFunc Fq] K) (aE ν) = (aK ν) ^ (p ^ m) := by
    intro ν
    have hroot := ha' (B.rank i) hrmem i0 hi0mem (bf (B.rank i)) (le_refl _)
      (topRow B A i ν)
    have hroot' : (E.val : E →ₐ[RatFunc Fq] K) (aE ν) =
        ((U α ν).coeff i0) ^ (p ^ (m - i0)) := by
      dsimp only [aE]
      rw [hroot, hsepA_eq ν]
    rw [hroot']
    exact (iterateFrobeniusEquiv_symm_pow_eq' (K := K) (p := p) m i0
      (hIle (B.rank i) hrmem i0 hi0mem) ((U α ν).coeff i0)).symm
  have hb_val : ∀ ν : Fin (B.width i),
      (E.val : E →ₐ[RatFunc Fq] K) (bE ν) = (bK ν) ^ (p ^ m) := by
    intro ν
    have hroot := hc' (B.rank i) hrmem i0 hi0mem (bf (B.rank i)) (le_refl _)
      (topRow B A i ν)
    change (E.val : E →ₐ[RatFunc Fq] K)
        (c' (B.rank i) i0 (bf (B.rank i)) (topRow B A i ν)) =
      ((R (B.inputEquiv ⟨i, ν⟩) β).coeff j0) ^ (p ^ m)
    rw [hroot, hsepC_eq ν]
  have hmodel : (∑ ν : Fin (B.width i),
      aE ν ⊗ₜ[kRankPow (Fq := Fq) E p m (B.rank i)] bE ν :
        E ⊗[kRankPow (Fq := Fq) E p m (B.rank i)] E) = 0 := by
    have hc' : (∑ ν : Fin (B.width i),
        aE ν ⊗ₜ[kRankPow (Fq := Fq) E p m (B.rank i)] bE ν) =
        ∑ ν : Fin (B.width i), fT (topRow B A i ν) := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rfl
    rw [hc', ← hcollapse]
    exact hsep_r
  have hconstK := fixed_ncard_eq_qRank_of_isAlgClosed (Fq := Fq) (K := K) (p := p)
    hp (B.rank i) (B.rank_pos i)
  have hdesc := tensor_eq_zero_of_pow_rank (Fq := Fq) (K := K) (p := p) (E := E)
    (E.val : E →ₐ[RatFunc Fq] K) m (B.rank i) (B.rank_pos i) hconstK
    aK bK aE bE ha_val hb_val hmodel
  simpa [aK, bK, U, A] using hdesc

end CarlitzAxSchanuel
