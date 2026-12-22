module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.ModelSetup
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ModelTransfer
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationWrapper
public import Mathlib.Algebra.CharP.IntermediateField

@[expose] public section

set_option warningAsError false

/-!
# Verification of the separation integrality hypothesis in a Galois model

We verify the normalized integrality hypothesis of
`separation_multi_normalized_of_cofinalCount` in a finite Galois model `E ⊆ K` from an
`IntegralAway` hypothesis in `K`, and deduce the tensor relations over `kRankPow E`.
-/

namespace CarlitzAxSchanuel

open Polynomial
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {p : ℕ} [Fact p.Prime]

/-- In an algebraically closed field `K` of characteristic `p` (with `p = ringChar Fq`), the
set of `q^r`-fixed elements has cardinality `q^r`. -/
lemma fixed_ncard_eq_qRank_of_isAlgClosed {K : Type*} [Field K] [CharP K p] [IsAlgClosed K]
    (hp : p = ringChar Fq) (r : ℕ) (hr : 0 < r) :
    ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K).ncard = qRank (Fq := Fq) r := by
  classical
  haveI : CharP Fq p := hp ▸ ringChar.charP Fq
  have hqbase : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hn1 : 1 < qRank (Fq := Fq) r := by
    dsimp [qRank]
    exact Nat.one_lt_pow (by omega) hqbase
  let f : K[X] := X ^ qRank (Fq := Fq) r - X
  have hf0 : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hn1
  have hnK : (qRank (Fq := Fq) r : K) = 0 := by
    obtain ⟨d, _hp', hcard⟩ := FiniteField.card Fq p
    have hdpos : 0 < (d : ℕ) := d.pos
    have hq : qRank (Fq := Fq) r = p ^ ((d : ℕ) * r) := by
      change (Fintype.card Fq) ^ r = p ^ ((d : ℕ) * r)
      rw [hcard, pow_mul]
    rw [hq, Nat.cast_pow, CharP.cast_eq_zero K p,
      zero_pow (Nat.mul_pos hdpos hr).ne']
  have hderiv : Polynomial.derivative f = -1 := by
    dsimp [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    rw [hnK]
    simp
  have hsep : f.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨0, -1, ?_⟩
    rw [zero_mul, zero_add, hderiv]
    ring
  have hrootSet : f.rootSet K = ({y : K | y ^ (qRank (Fq := Fq) r) = y} : Set K) := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hf0]
    simp [f, sub_eq_zero]
  rw [← hrootSet, Polynomial.rootSet_def, Polynomial.aroots_def]
  have hmap : f.map (algebraMap K K) = f := by simp
  rw [hmap, Set.ncard_coe_finset]
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree]
  exact Polynomial.natDegree_X_pow_sub_X hn1

/-- In a finite Galois model `E ⊆ K` with root data `a', c'` for algebraic
coefficients `a, c`, the normalized integrality hypothesis of
`separation_multi_normalized` holds in `E` whenever the corresponding `IntegralAway` assertion
holds in `K`; applying the separation theorem yields the tensors over `kRankPow E`. -/
theorem separation_tensors_over_kRankPow_of_integralAway
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [IsAlgClosed K] [CharP K p]
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
    (hp : p = ringChar Fq)
    (R : Finset ℕ) (hRpos : ∀ r ∈ R, 0 < r)
    (n : ℕ → ℕ) (bmax : ℕ → ℕ) (I : Finset ℕ)
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IsAlgebraic (RatFunc Fq) (a r i b ν))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      IsAlgebraic (RatFunc Fq) (c r i b ν))
    (hint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      CarlitzAxSchanuel.IntegralAway (Fq := Fq) π
        (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I, ∑ b ∈ Finset.range (bmax r + 1),
          (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ i) *
            ∑ ν : Fin (n r),
              a r i b ν * (c r i b ν) ^ (Fintype.card Fq ^ N * p ^ i)))
    (m : ℕ) (E : IntermediateField (RatFunc Fq) K)
    (a' c' : (r : ℕ) → ℕ → ℕ → Fin (n r) → E)
    (hEfin : FiniteDimensional (RatFunc Fq) E) (hEgal : IsGalois (RatFunc Fq) E)
    (hEconst : ∀ r ∈ R, ∀ x : K, x ^ qRank (Fq := Fq) r = x → x ∈ E)
    (hIle : ∀ r ∈ R, ∀ i ∈ I, i ≤ m)
    (ha' : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      (E.val : E →ₐ[RatFunc Fq] K) (a' r i b ν) = (a r i b ν) ^ (p ^ (m - i)))
    (hc' : ∀ r ∈ R, ∀ i ∈ I, ∀ b ≤ bmax r, ∀ ν,
      (E.val : E →ₐ[RatFunc Fq] K) (c' r i b ν) = (c r i b ν) ^ (p ^ m)) :
    ∀ r ∈ R, ∀ i ∈ I,
      ((∑ ν : Fin (n r), a' r i (bmax r) ν ⊗ₜ[kRankPow (Fq := Fq) E p m r]
          c' r i (bmax r) ν) : E ⊗[kRankPow (Fq := Fq) E p m r] E) = 0 := by
  classical
  have hconstE : ∀ r ∈ R, ({y : E | y ^ (qRank (Fq := Fq) r) = y} : Set E).ncard =
      qRank (Fq := Fq) r := by
    intro r hr
    have hK := fixed_ncard_eq_qRank_of_isAlgClosed (Fq := Fq) (K := K) (p := p)
      hp r (hRpos r hr)
    let ι : E →+* K := (E.val : E →ₐ[RatFunc Fq] K).toRingHom
    have hinj : Function.Injective ι := (E.val : E →ₐ[RatFunc Fq] K).injective
    let S_E : Set E := {y | y ^ (qRank (Fq := Fq) r) = y}
    let S_K : Set K := {y | y ^ (qRank (Fq := Fq) r) = y}
    have himg : ι '' S_E = S_K := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change (ι y) ^ (qRank (Fq := Fq) r) = ι y
        rw [← map_pow ι, hy]
      · intro hx
        have hxE : x ∈ E := hEconst r hr x hx
        refine ⟨⟨x, hxE⟩, ?_, rfl⟩
        apply Subtype.ext
        change x ^ (qRank (Fq := Fq) r) = x
        exact hx
    have h1 : (ι '' S_E).ncard = S_E.ncard := Set.ncard_image_of_injective S_E hinj
    rw [himg] at h1
    exact h1.symm.trans hK
  obtain ⟨N₀, hN₀⟩ := hint
  have hintE : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] E), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] E)) = Ideal.span {π} →
        CarlitzAxSchanuel.Arithmetic.IntegralAt P
          (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
            (∑ b ∈ Finset.range (bmax r + 1),
              (algebraMap (RatFunc Fq) E (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
              ∑ ν : Fin (n r), a' r i b ν * (c' r i b ν) ^ (Fintype.card Fq ^ N)) ^
              (p ^ i)) := by
    refine ⟨N₀, fun N hN π hm hi hd P hP hPπ => ?_⟩
    let qN : ℕ := Fintype.card Fq ^ N
    let SE : E := ∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) E (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a' r i b ν * (c' r i b ν) ^ qN) ^ (p ^ i)
    let TK : K := ∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      ∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ i) *
          ∑ ν : Fin (n r), a r i b ν * (c r i b ν) ^ (qN * p ^ i)
    have hterm : ∀ (r i : ℕ) (hr : r ∈ R) (hi : i ∈ I) (b : ℕ),
        b ∈ Finset.range (bmax r + 1) →
        ((E.val : E →ₐ[RatFunc Fq] K)
            ((algebraMap (RatFunc Fq) E (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
              ∑ ν : Fin (n r), a' r i b ν * (c' r i b ν) ^ qN)) ^ (p ^ i) =
          ((algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ i) *
              ∑ ν : Fin (n r), a r i b ν * (c r i b ν) ^ (qN * p ^ i)) ^ (p ^ m) := by
      intro r i hr hi b hb
      have hb_le : b ≤ bmax r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hi_le : i ≤ m := hIle r hr i hi
      set dE : E := algebraMap (RatFunc Fq) E (dRankHasse (Fq := Fq) r N b)
      set dK : K := algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)
      have hdm : (E.val : E →ₐ[RatFunc Fq] K) dE = dK :=
        (E.val : E →ₐ[RatFunc Fq] K).commutes _
      have hinner :
          (E.val : E →ₐ[RatFunc Fq] K)
            (dE ^ (p ^ m) * ∑ ν : Fin (n r), a' r i b ν * (c' r i b ν) ^ qN) =
          dK ^ (p ^ m) * ∑ ν : Fin (n r),
            (a r i b ν) ^ (p ^ (m - i)) * ((c r i b ν) ^ (p ^ m)) ^ qN := by
        rw [map_mul, map_pow, hdm, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [map_mul, map_pow, ha' r hr i hi b hb_le ν, hc' r hr i hi b hb_le ν]
      have hL : ((E.val : E →ₐ[RatFunc Fq] K)
            (dE ^ (p ^ m) * ∑ ν : Fin (n r), a' r i b ν * (c' r i b ν) ^ qN)) ^ (p ^ i) =
          dK ^ (p ^ m * p ^ i) *
            ∑ ν : Fin (n r), (a r i b ν) ^ (p ^ m) *
              (c r i b ν) ^ (p ^ m * qN * p ^ i) := by
        rw [hinner, mul_pow, sum_pow_char_pow p i]
        congr 1
        · rw [← pow_mul]
        · refine Finset.sum_congr rfl fun ν _ => ?_
          rw [mul_pow]
          congr 1
          · rw [← pow_mul]
            have hexp : p ^ (m - i) * p ^ i = p ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hi_le]
            rw [hexp]
          · rw [← pow_mul, ← pow_mul, mul_assoc]
      have hR : ((dK ^ (p ^ i) *
            ∑ ν : Fin (n r), a r i b ν * (c r i b ν) ^ (qN * p ^ i)) ^ (p ^ m)) =
          dK ^ (p ^ m * p ^ i) *
            ∑ ν : Fin (n r), (a r i b ν) ^ (p ^ m) *
              (c r i b ν) ^ (p ^ m * qN * p ^ i) := by
        rw [mul_pow, sum_pow_char_pow p m]
        congr 1
        · rw [← pow_mul]
          congr 1
          ring
        · refine Finset.sum_congr rfl fun ν _ => ?_
          rw [mul_pow, ← pow_mul]
          congr 2
          ring
      rw [hL, hR]
    have hEq : (E.val : E →ₐ[RatFunc Fq] K) SE = TK ^ (p ^ m) := by
      dsimp only [SE, TK]
      rw [map_sum, sum_pow_char_pow p m]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [map_sum, sum_pow_char_pow p m]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_pow, map_sum, sum_pow_char_pow p i, sum_pow_char_pow p m]
      refine Finset.sum_congr rfl fun b hb => ?_
      exact hterm r i (Finset.mem_filter.mp hr).1 hi b hb
    have hIA : CarlitzAxSchanuel.IntegralAway (Fq := Fq) π TK := by
      simpa only [TK, qN] using hN₀ N hN π hm hi hd
    have hIApow : CarlitzAxSchanuel.IntegralAway (Fq := Fq) π (TK ^ (p ^ m)) := by
      obtain ⟨Iring, hI⟩ := CarlitzAxSchanuel.exists_integralAwaySubring
        (Fq := Fq) (K := K) π hi
      exact (hI _).mp (Iring.pow_mem ((hI _).mpr hIA) _)
    have hIAE : CarlitzAxSchanuel.IntegralAway (Fq := Fq) π
        ((E.val : E →ₐ[RatFunc Fq] K) SE) := by
      rw [hEq]
      exact hIApow
    exact integralAt_of_integralAway_model (Fq := Fq) (K := K) E
      (E.val : E →ₐ[RatFunc Fq] K) hi SE hIAE P hPπ
  haveI : FiniteDimensional (RatFunc Fq) E := hEfin
  haveI : IsGalois (RatFunc Fq) E := hEgal
  exact separation_multi_normalized (Fq := Fq) (K := E) hCofinal p m hp R hRpos hconstE
    n bmax I a' c' hintE

end CarlitzAxSchanuel
