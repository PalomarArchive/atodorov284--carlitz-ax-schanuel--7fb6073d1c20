module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.RankGalois
public import CarlitzAxSchanuel.Arithmetic.SeparationLeaves

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 1000000

/-!
# Galois coordinate separation over `kRankPow`

If the coordinate sums `∑_ν c_ν σ (b_ν)` vanish for every rank-fixing automorphism `σ` of
`K/k`, then `∑_ν c_ν ⊗_{kRankPow} b_ν = 0`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Coordinate separation over `F = kRankPow K p m r`: if all rank-fixing
automorphisms `σ: K ≃ₐ[RatFunc Fq] K` make the coordinate sums `∑ c_ν σ(b_ν)` vanish, and
the `c_ν` lie in the Frobenius field range, then the tensor over `kRankPow` vanishes. -/
theorem tensor_eq_zero_of_rank_conjugate_sums [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r)
    {n : ℕ} (c b : Fin n → K)
    (hc : ∀ ν, c ν ∈ (iterateFrobenius K p m).fieldRange)
    (h : ∀ σ : K ≃ₐ[RatFunc Fq] K,
      (∀ z : K, z ^ (qRank (Fq := Fq) r) = z → σ z = z) →
      ∑ ν, c ν * σ (b ν) = 0) :
    ((∑ ν, c ν ⊗ₜ[kRankPow (Fq := Fq) K p m r] b ν :
        K ⊗[kRankPow (Fq := Fq) K p m r] K) = 0) := by
  classical
  let E : Subfield K := (iterateFrobenius K p m).fieldRange
  let F : Subfield K := kRankPow (Fq := Fq) K p m r
  have hFE : F ≤ E := kRankPow_le_fieldRange (Fq := Fq) (K := K) (p := p) m r hr hconst
  letI : Algebra F E := (Subfield.inclusion hFE).toAlgebra
  haveI : IsScalarTower F E K := ⟨fun x y z => by
    change ((Subfield.inclusion hFE x * y : E) : K) * z = (x : K) * ((y : K) * z)
    have hxy : ((Subfield.inclusion hFE x * y : E) : K) = (x : K) * (y : K) := rfl
    rw [hxy, mul_assoc]⟩
  haveI : FiniteDimensional F E :=
    finiteDimensional_fieldRange_over_kRankPow (Fq := Fq) (K := K) (p := p) m r hr hconst
  haveI : IsGalois F E :=
    fieldRange_isGalois_over_kRankPow (Fq := Fq) (K := K) (p := p) m r hr hconst
  have hinj : Function.Injective (iterateFrobenius K p m) :=
    (iterateFrobenius K p m).injective
  let φ : K ≃+* E := RingEquiv.ofBijective (iterateFrobenius K p m).rangeRestrict
    ⟨fun x y hxy => hinj (congrArg Subtype.val hxy),
      (iterateFrobenius K p m).rangeRestrict_surjective⟩
  have hφ : ∀ x, ((φ x : E) : K) = x ^ (p ^ m) := fun x => by
    change iterateFrobenius K p m x = _
    exact iterateFrobenius_def p m x
  let η : RatFunc Fq →+* F :=
    ((iterateFrobenius K p m).comp (algebraMap (RatFunc Fq) K)).codRestrict F
      (fun x => kPow_le_kRankPow (Fq := Fq) (K := K) (p := p) m r
        (show iterateFrobenius K p m (algebraMap (RatFunc Fq) K x) ∈
          CarlitzAxSchanuel.Arithmetic.kPow Fq K p m from
          RingHom.mem_fieldRange.mpr ⟨x, rfl⟩))
  have hη : ∀ x : RatFunc Fq, ((η x : F) : K) = iterateFrobenius K p m
      (algebraMap (RatFunc Fq) K x) := fun x => rfl
  -- Coordinate step from the generic Galois-splitting lemma.
  let xE : Fin n → E := fun ν => ⟨c ν, hc ν⟩
  have hcoord : ∀ σ' : E ≃ₐ[F] E,
      ∑ ν, algebraMap E K (σ' (xE ν)) * b ν = 0 := by
    intro σ'
    let τr : K ≃+* K := (φ.trans σ'.toRingEquiv).trans φ.symm
    have hτ : ∀ y, φ (τr y) = σ' (φ y) := fun y => by
      simp [τr]
    have hτ_alg : ∀ x : RatFunc Fq, τr (algebraMap (RatFunc Fq) K x) =
        algebraMap (RatFunc Fq) K x := by
      intro x
      apply φ.injective
      rw [hτ]
      have hx : φ (algebraMap (RatFunc Fq) K x) = algebraMap F E (η x) := by
        apply Subtype.ext
        show iterateFrobenius K p m (algebraMap (RatFunc Fq) K x) = (η x : K)
        exact (hη x).symm
      rw [hx, σ'.commutes]
    let τ : K ≃ₐ[RatFunc Fq] K := AlgEquiv.ofRingEquiv (f := τr) (fun x => hτ_alg x)
    have hτ_fix_kBlock : ∀ y ∈ kBlock (Fq := Fq) K r, τ y = y := by
      intro y hy
      have hyF : ((φ y : E) : K) ∈ F := by
        have hmap : ((φ y : E) : K) ∈
            (kBlock (Fq := Fq) K r).map (iterateFrobenius K p m) :=
          Subfield.mem_map.mpr ⟨y, hy, by rfl⟩
        rw [← kRankPow_eq_kBlock_map_frob_of_hconst (Fq := Fq) (K := K) (p := p) m r hr hconst]
          at hmap
        exact hmap
      have hσ'y : σ' (φ y) = φ y := by
        have hcomm := σ'.commutes (⟨((φ y : E) : K), hyF⟩ : F)
        have hxE : algebraMap F E (⟨((φ y : E) : K), hyF⟩ : F) = φ y := by
          apply Subtype.ext
          rfl
        rwa [hxE] at hcomm
      change τr y = y
      apply φ.injective
      rw [hτ]
      exact hσ'y
    have hτ_fix_rank : ∀ z : K, z ^ (qRank (Fq := Fq) r) = z → τ z = z :=
      (rankAut_fixes_qRank_iff_kBlock (Fq := Fq) (K := K) τ r).mpr hτ_fix_kBlock
    have hτsym_fix_rank : ∀ z : K, z ^ (qRank (Fq := Fq) r) = z → τ.symm z = z := by
      intro z hz
      have hz' : τ z = z := hτ_fix_rank z hz
      apply τ.injective
      rw [τ.apply_symm_apply]
      exact hz'.symm
    -- Relate `σ' (xE ν)` to `τ (c ν)`.
    have hrel : ∀ ν, algebraMap E K (σ' (xE ν)) = τ (c ν) := by
      intro ν
      obtain ⟨y, hy⟩ := (hc ν)
      have hyE : φ y = xE ν := by
        apply Subtype.ext
        show y ^ (p ^ m) = c ν
        rw [← iterateFrobenius_def]
        exact hy
      have hσy : σ' (xE ν) = φ (τr y) := by
        rw [← hyE, hτ]
      show ((σ' (xE ν) : E) : K) = τ (c ν)
      rw [hσy, hφ (τr y)]
      have hcval : c ν = y ^ (p ^ m) := by
        rw [← iterateFrobenius_def]
        exact hy.symm
      rw [hcval]
      change (τr y) ^ (p ^ m) = τr (y ^ (p ^ m))
      exact (map_pow τr y _).symm
    have h0 := h τ.symm hτsym_fix_rank
    have h1 := congrArg τ h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, hrel ν, AlgEquiv.apply_symm_apply]
  have hE12 := CarlitzAxSchanuel.Arithmetic.tensor_eq_zero_of_forall_galois
    (F := F) (E := E) (M := K) xE b hcoord
  let g : TensorProduct F E K →ₗ[F] TensorProduct F K K :=
    TensorProduct.map (IsScalarTower.toAlgHom F E K).toLinearMap LinearMap.id
  have hg := congrArg g hE12
  rw [map_zero, map_sum] at hg
  change (∑ ν, c ν ⊗ₜ[F] b ν : TensorProduct F K K) = 0
  rw [← hg]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change c ν ⊗ₜ[F] b ν =
    TensorProduct.map (IsScalarTower.toAlgHom F E K).toLinearMap LinearMap.id
      (xE ν ⊗ₜ[F] b ν)
  rw [TensorProduct.map_tmul]
  rfl

/-- Rank-specific Galois-splitting lemma: expanding the first factors in the
`K^e`-basis (`e = p^m`) and using only rank-fixing automorphisms gives vanishing of the
tensor over `kRankPow K p m r`. -/
theorem tensor_eq_zero_of_galois_rank [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r)
    {n : ℕ} (a b : Fin n → K) (c : Fin n → Fin (p ^ m) → K)
    (hc : ∀ ν ℓ, c ν ℓ ∈ (iterateFrobenius K p m).fieldRange)
    (ha : ∀ ν, a ν = ∑ ℓ : Fin (p ^ m), c ν ℓ *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))
    (hσ : ∀ (ℓ : Fin (p ^ m)) (σ : K ≃ₐ[RatFunc Fq] K),
      (∀ z : K, z ^ (qRank (Fq := Fq) r) = z → σ z = z) →
      ∑ ν, c ν ℓ * σ (b ν) = 0) :
    ((∑ ν, a ν ⊗ₜ[kRankPow (Fq := Fq) K p m r] b ν :
        K ⊗[kRankPow (Fq := Fq) K p m r] K) = 0) := by
  classical
  let F := kRankPow (Fq := Fq) K p m r
  let θ : K := algebraMap (RatFunc Fq) K RatFunc.X
  have hmap : ∀ ℓ : Fin (p ^ m),
      (∑ ν, (θ ^ (ℓ : ℕ) * c ν ℓ) ⊗ₜ[F] b ν : TensorProduct F K K) = 0 := by
    intro ℓ
    have hzero := tensor_eq_zero_of_rank_conjugate_sums (Fq := Fq) (K := K) (p := p)
      m r hr hconst (fun ν => c ν ℓ) b (fun ν => hc ν ℓ) (hσ ℓ)
    let g : TensorProduct F K K →ₗ[F] TensorProduct F K K :=
      TensorProduct.map (LinearMap.mulLeft F (θ ^ (ℓ : ℕ))) LinearMap.id
    have hg := congrArg g hzero
    rw [map_zero, map_sum] at hg
    refine (Finset.sum_congr rfl fun ν _ => ?_).symm.trans hg
    rfl
  have hsum : (∑ ν, a ν ⊗ₜ[F] b ν : TensorProduct F K K) =
      ∑ ℓ : Fin (p ^ m), ∑ ν, (θ ^ (ℓ : ℕ) * c ν ℓ) ⊗ₜ[F] b ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [ha ν, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [mul_comm]
  rw [hsum]
  exact Finset.sum_eq_zero fun ℓ _ => hmap ℓ

/-- A nonzero normalized tensor over `kRankPow` has a nonzero coordinate under some
rank-fixing Galois conjugate. -/
theorem exists_galois_witness_of_tensor_ne_zero_rank [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r)
    {n : ℕ} (a b : Fin n → K) (c : Fin n → Fin (p ^ m) → K)
    (hc : ∀ ν ℓ, c ν ℓ ∈ (iterateFrobenius K p m).fieldRange)
    (ha : ∀ ν, a ν = ∑ ℓ : Fin (p ^ m), c ν ℓ *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))
    (hneq : ((∑ ν, a ν ⊗ₜ[kRankPow (Fq := Fq) K p m r] b ν :
      K ⊗[kRankPow (Fq := Fq) K p m r] K) ≠ 0)) :
    ∃ (ℓ : Fin (p ^ m)) (σ : K ≃ₐ[RatFunc Fq] K),
      (∀ z : K, z ^ (qRank (Fq := Fq) r) = z → σ z = z) ∧
      ∑ ν, c ν ℓ * σ (b ν) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  exact hneq (tensor_eq_zero_of_galois_rank (Fq := Fq) (K := K) (p := p)
    m r hr hconst a b c hc ha h)

/-- Nonzero tensor gives a rank-fixing conjugate with a nonzero binomial jet. -/
theorem exists_nonzero_H_of_tensor_ne_zero_rank [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] (m r : ℕ) (hr : 0 < r)
    (hconst : ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard =
      qRank (Fq := Fq) r)
    {n : ℕ} (a b : Fin n → K) (c : Fin n → Fin (p ^ m) → K)
    (hc : ∀ ν ℓ, c ν ℓ ∈ (iterateFrobenius K p m).fieldRange)
    (ha : ∀ ν, a ν = ∑ ℓ : Fin (p ^ m), c ν ℓ *
      (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ : ℕ))
    (hneq : ((∑ ν, a ν ⊗ₜ[kRankPow (Fq := Fq) K p m r] b ν :
      K ⊗[kRankPow (Fq := Fq) K p m r] K) ≠ 0)) :
    ∃ (σ : K ≃ₐ[RatFunc Fq] K) (h : Fin (p ^ m)),
      (∀ z : K, z ^ (qRank (Fq := Fq) r) = z → σ z = z) ∧
      (∑ ℓ : Fin (p ^ m),
        if h ≤ ℓ then
          (Nat.choose ℓ.val h.val : K) *
            (algebraMap (RatFunc Fq) K RatFunc.X) ^ (ℓ.val - h.val) *
            (∑ ν, c ν ℓ * σ (b ν))
        else 0) ≠ 0 := by
  classical
  obtain ⟨ℓ, σ, hfix, hℓ⟩ :=
    exists_galois_witness_of_tensor_ne_zero_rank (Fq := Fq) (K := K) (p := p)
      m r hr hconst a b c hc ha hneq
  let S : Fin (p ^ m) → K := fun j => ∑ ν, c ν j * σ (b ν)
  obtain ⟨h, hh⟩ := exists_nonzero_binomial_jet
    (algebraMap (RatFunc Fq) K RatFunc.X) S ⟨ℓ, hℓ⟩
  exact ⟨σ, h, hfix, by simpa [S] using hh⟩

end CarlitzAxSchanuel
