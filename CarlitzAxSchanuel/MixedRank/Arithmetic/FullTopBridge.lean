module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullDivisibility
public import CarlitzAxSchanuel.MixedRank.Arithmetic.FullLocalCollision
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationAssembly
public import CarlitzAxSchanuel.MixedRank.Arithmetic.JetFrobenius
public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankFrobeniusParity

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Bridges between the jet-based and generic full-top collision developments

* `fullJetCoeff_top`: the top-`b` slice of `fullJetCoeff`;
* `sum_jet_eq_rankJetHf`: the top jet sum equals `rankJetHf` of the `θ`-basis
  expansion (via `JetFrobenius.lean`);
* `fullTopSet_eq_jetTopSet`: generic `fullTopSet` of `fullJetCoeff` equals `jetTopSet`;
* `integralAt_fullJetCoeff`;
* `perPrime_factor_dvd_evalConj_of_fullJets`: per-prime divisibility `g ∣ evalConj l G g` with
  no `hInactive`, from local-jet data.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section TopSlice

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]

/-- Only the top derivative order `b = bmax r` contributes to `fullJetCoeff` at
`ρ = p^m (bmax r + 1) - h`, `h < p^m`. -/
lemma fullJetCoeff_top (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i h : ℕ) (hh : h < p ^ m) :
    fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i (p ^ m * (bmax r + 1) - h) =
      (-1 : K) ^ (bmax r + 1) *
        ∑ ν : Fin (n r), J.jet (a r i (bmax r) ν) h * σ (c r i (bmax r) ν) := by
  have hsplit : p ^ m * (bmax r + 1) = p ^ m * bmax r + p ^ m := by ring
  unfold fullJetCoeff
  have hmem : bmax r ∈ Finset.range (bmax r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ b ∈ (Finset.range (bmax r + 1)).erase (bmax r),
      (if p ^ m * (bmax r + 1) - h ≤ p ^ m * (b + 1) then
        (-1 : K) ^ (b + 1) *
          ∑ ν : Fin (n r), J.jet (a r i b ν) (p ^ m * (b + 1) - (p ^ m * (bmax r + 1) - h)) *
            σ (c r i b ν)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ bmax r := (Finset.mem_erase.mp hb).1
    have hlt : b < bmax r :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hb).2)) hne
    have hnot : ¬ p ^ m * (bmax r + 1) - h ≤ p ^ m * (b + 1) := by
      have hle' : b + 1 ≤ bmax r := by omega
      have := Nat.mul_le_mul_left (p ^ m) hle'
      omega
    simp [hnot]
  rw [hrest, add_zero, if_pos (Nat.sub_le _ _)]
  have hsub : p ^ m * (bmax r + 1) - (p ^ m * (bmax r + 1) - h) = h := by omega
  rw [hsub]

/-- The top jet sum equals `rankJetHf` for the `θ`-basis expansion of the coefficients. -/
lemma sum_jet_eq_rankJetHf (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i h : ℕ) (hh : h < p ^ m) (hhB : h ≤ B)
    (ha : ∀ ν, a r i (bmax r) ν = ∑ ℓ ∈ Finset.range (p ^ m),
      γ r i (bmax r) ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ) :
    ∑ ν : Fin (n r), J.jet (a r i (bmax r) ν) h * σ (c r i (bmax r) ν) =
      rankJetHf (Fq := Fq) (K := K) p m r i (bmax r) γ c σ h := by
  classical
  unfold rankJetHf CarlitzAxSchanuel.Arithmetic.jetH
  have h1 : ∀ ν : Fin (n r), J.jet (a r i (bmax r) ν) h =
      ∑ ℓ ∈ Finset.range (p ^ m), (ℓ.choose h : K) *
        (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ - h) * γ r i (bmax r) ν ℓ ^ (p ^ m) := by
    intro ν
    rw [ha ν]
    exact jet_pow_expansion J p m (fun ℓ => γ r i (bmax r) ν ℓ) hh hhB
  simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

lemma pairTopRho_pos_iff (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i : ℕ) :
    0 < pairTopRho (Fq := Fq) B J p m bmax a c σ r i ↔
      fullJetActive (Fq := Fq) B J p m bmax a c σ r i := by
  classical
  constructor
  · intro hpos
    by_contra hnot
    have hempty : (Finset.Icc 1 (p ^ m * (bmax r + 1))).filter
        (fun ρ => fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun ρ hρ => ?_
      have := fullJetCoeff_eq_zero_of_not_active B J p m bmax a c σ hnot
        (ρ := ρ) (Finset.mem_Icc.mp hρ).1
      simp [this]
    have : pairTopRho (Fq := Fq) B J p m bmax a c σ r i = 0 := by
      simp [pairTopRho, hempty]
    omega
  · intro hact
    exact (pairTopRho_spec B J p m bmax a c σ hact).1

/-- The generic full-top set of `fullJetCoeff` is `jetTopSet`. -/
lemma fullTopSet_eq_jetTopSet (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) [Fact p.Prime] {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) :
    fullTopSet p m bmax R I (fullJetCoeff (Fq := Fq) B J p m bmax a c σ) =
      jetTopSet (Fq := Fq) B J p m bmax R I a c σ := by
  classical
  set Jc := fullJetCoeff (Fq := Fq) B J p m bmax a c σ with hJc
  have hord : ∀ r i, fullPairTopOrder p m bmax Jc r i =
      pairTopRho (Fq := Fq) B J p m bmax a c σ r i := by
    intro r i
    rfl
  have hsup : (fullOrderSet p m bmax R I Jc).sup (fun y : ℕ × ℕ × ℕ => p ^ y.2.1 * y.2.2) =
      fullTopWeight (Fq := Fq) B J p m bmax R I a c σ := by
    apply le_antisymm
    · refine Finset.sup_le fun y hy => ?_
      obtain ⟨hr, hi, hpos, hρ⟩ := (mem_fullOrderSet p m bmax R I Jc).mp hy
      rw [hord] at hpos hρ
      have hact := (pairTopRho_pos_iff B J p m bmax a c σ y.1 y.2.1).mp hpos
      have hmem : (y.1, y.2.1) ∈ activeFullPairSet (Fq := Fq) B J p m bmax R I a c σ := by
        simp [activeFullPairSet, hr, hi, hact]
      have := Finset.le_sup (f := fun ri : ℕ × ℕ =>
        p ^ ri.2 * pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2) hmem
      unfold fullTopWeight
      rw [hρ]
      exact this
    · refine Finset.sup_le fun ri hri => ?_
      simp only [activeFullPairSet, Finset.mem_filter, Finset.mem_product] at hri
      obtain ⟨⟨hr, hi⟩, hact⟩ := hri
      have hpos := (pairTopRho_pos_iff B J p m bmax a c σ ri.1 ri.2).mpr hact
      have hmem : (ri.1, ri.2, pairTopRho (Fq := Fq) B J p m bmax a c σ ri.1 ri.2) ∈
          fullOrderSet p m bmax R I Jc :=
        (mem_fullOrderSet p m bmax R I Jc).mpr ⟨hr, hi, by rw [hord]; exact hpos, by rw [hord]⟩
      exact Finset.le_sup (f := fun y : ℕ × ℕ × ℕ => p ^ y.2.1 * y.2.2) hmem
  ext x
  rw [mem_fullTopSet, mem_jetTopSet, mem_fullOrderSet, hsup]
  constructor
  · rintro ⟨⟨hr, hi, hpos, hρ⟩, hw⟩
    rw [hord] at hpos hρ
    exact ⟨hr, hi, (pairTopRho_pos_iff B J p m bmax a c σ _ _).mp hpos, hρ, hw⟩
  · rintro ⟨hr, hi, hact, hρ, hw⟩
    refine ⟨⟨hr, hi, ?_, ?_⟩, hw⟩
    · rw [hord]; exact (pairTopRho_pos_iff B J p m bmax a c σ _ _).mpr hact
    · rw [hord]; exact hρ

end TopSlice

section Integrality

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
  [IsScalarTower Fq[X] (RatFunc Fq) K]

lemma integralAt_fullJetCoeff (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (B : ℕ) (J : ThetaShiftJets (Fq := Fq) K B)
    (p m : ℕ) {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i ρ : ℕ)
    (hJetInt : ∀ b ≤ bmax r, ∀ j ≤ B, ∀ ν, IntegralAt P (J.jet (a r i b ν) j))
    (hSigInt : ∀ b ≤ bmax r, ∀ ν, IntegralAt P (σ (c r i b ν)))
    (hB : p ^ m * (bmax r + 1) ≤ B) :
    IntegralAt P (fullJetCoeff (Fq := Fq) B J p m bmax a c σ r i ρ) := by
  unfold fullJetCoeff
  refine integralAt_sum' _ _ fun b hb => ?_
  have hb' : b ≤ bmax r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  split_ifs with hρ
  · refine integralAt_mul (integralAt_pow integralAt_neg_one' _) ?_
    refine integralAt_sum' _ _ fun ν _ => ?_
    have hj : p ^ m * (b + 1) - ρ ≤ B := by
      have := Nat.mul_le_mul_left (p ^ m) (Nat.add_le_add_right hb' 1)
      omega
    exact integralAt_mul (hJetInt b hb' _ hj ν) (hSigInt b hb' ν)
  · exact integralAt_zero' (Fq := Fq) (K := K) (P := P)

end Integrality

end CarlitzAxSchanuel
