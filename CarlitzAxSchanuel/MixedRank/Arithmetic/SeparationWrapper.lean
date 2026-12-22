module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationDefs
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationFullProof
public import CarlitzAxSchanuel.MixedRank.Arithmetic.ActiveTailIntegrality
public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairSumIntegrality
public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairVanishes
public import CarlitzAxSchanuel.MixedRank.Arithmetic.SeparationData
public import CarlitzAxSchanuel.MixedRank.Arithmetic.BlockRetention
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TopOperator

@[expose] public section

set_option warningAsError false

/-!
# Multi-rank separation wrapper taking the cofinal Chebotarev count
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic
open scoped TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `separation_multi_normalized_of_cofinalCount` with the cofinal Chebotarev count
supplied in `∀ K` form (`FrobeniusCountCofinalAll Fq`), using
`FrobeniusCountCofinalAll.univ` to handle arbitrary universes without Tau Ceti. -/
theorem separation_multi_normalized
    {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (hCofinal : CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll Fq)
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
  exact separation_multi_normalized_of_cofinalCount_full (Fq := Fq) (K := K)
    (fun σ => CarlitzAxSchanuel.Arithmetic.FrobeniusCountCofinalAll.univ
      (Fq := Fq) hCofinal K σ)
    p m hp R hRpos hconst n bmax I a c hint

/-! ### guard-free active tail via inactive-row integrality -/

/-- Coefficient formula for twisted convolution, written over `range (n+1)`. -/
lemma coeff_mul_range_sum_aux {C : Type*} [CommRing C] {p : ℕ}
    (a b : SkewSeries C p) (n : ℕ) :
    (a * b).coeff n = ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) ^ (p ^ i) := by
  rw [SkewSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a.coeff i * b.coeff j ^ (p ^ i)) n

/-- Tail coefficients vanish below the truncation threshold `f * N`. -/
private lemma expRankOp_tail_coeff_zero_of_lt
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p f N r d t : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) (ht : t < f * N) :
    ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t) = 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, ← pow_mul]
  have hpowlt : p ^ t < Fintype.card Fq ^ N := by
    rw [hqN]
    exact Nat.pow_lt_pow_right hp1 ht
  simp [expRankOpTrunc, hpowlt, SkewSeries.coeff_sub, expRankOp_coeff]

/-- A tail coefficient at a degree-index in `[f*N, f*N+v]` of an inactive rank
(`r ∤ N`, `v < N`) is integral away from every degree-`N` prime. -/
private lemma expRankOp_tail_coeff_integralAway_of_not_dvd
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p f N v r d t : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f) (hr : 0 < r) (hnot : ¬ r ∣ N) (hNv : v < N)
    (htge : f * N ≤ t) (htle : t ≤ f * N + v)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    IntegralAway (Fq := Fq) π
      ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, ← pow_mul]
  have hnlt : ¬ p ^ t < Fintype.card Fq ^ N := by
    rw [hqN]
    exact not_lt.mpr (Nat.pow_le_pow_right (by omega) htge)
  have hsub : ((expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d).coeff t)
      = algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r d (p ^ t)) := by
    simp [expRankOpTrunc, hnlt, SkewSeries.coeff_sub, expRankOp_coeff]
  rw [hsub]
  by_cases hpow : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a
  · obtain ⟨a, ha⟩ := hpow
    have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
      dsimp [qRank]
      rw [hf, ← pow_mul]
    have hpt : p ^ t = p ^ (f * r * a) := by
      calc p ^ t = qRank (Fq := Fq) r ^ a := ha
        _ = (p ^ (f * r)) ^ a := by rw [hqr]
        _ = p ^ (f * r * a) := (pow_mul p (f * r) a).symm
    have ht_eq : t = f * r * a := Nat.pow_right_injective hp1 hpt
    have hra_ge : N ≤ r * a := by
      have h1 : f * N ≤ f * (r * a) := by
        have : f * r * a = f * (r * a) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h1 hfpos
    have hra_lt : r * a < 2 * N := by
      have h1 : f * (r * a) ≤ f * N + v := by
        have : f * r * a = f * (r * a) := by ring
        omega
      have hNpos : 0 < N := by omega
      have h4 : N ≤ f * N := by
        calc N = 1 * N := (one_mul N).symm
          _ ≤ f * N := Nat.mul_le_mul_right N hfpos
      have h5 : f * (r * a) < f * (2 * N) := by
        have h3 : f * N + v < f * N + N := Nat.add_lt_add_left hNv (f * N)
        have h6 : f * (2 * N) = 2 * (f * N) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h5
    have hEq : expRankCoeff (Fq := Fq) r d (p ^ t) =
        hasseDerivRat (Fq := Fq) d (DrankRat (Fq := Fq) r a)⁻¹ := by
      rw [ha]
      exact expRankCoeff_eq_of_pow r hr d a
    rw [hEq]
    exact integralAway_hasseDerivRat_DrankRat_inv_of_not_dvd (Fq := Fq) (K := C)
      r a N d hr hra_lt hnot hm hi hd
  · have hzero : expRankCoeff (Fq := Fq) r d (p ^ t) = 0 :=
      expRankCoeff_eq_zero_of_not_pow r d (p ^ t) hpow
    rw [hzero, map_zero]
    exact integralAway_zero (Fq := Fq) (K := C) (π := π) hi

/-- Tail coefficient of an inactive block row (rank not dividing `N`) is integral away. -/
private lemma inactive_tail_row_integralAway
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f N v : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f)
    (y z : SkewSeries C p) (row : Fin B.totalOutputs)
    (hnot : ¬ B.rank ((B.outputEquiv).symm row).1 ∣ N)
    (hNv : v < N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hy : ∀ t ≤ v, IntegralAway (Fq := Fq) π (y.coeff t))
    (hz : ∀ t ≤ v, IntegralAway (Fq := Fq) π (z.coeff t)) :
    IntegralAway (Fq := Fq) π
      ((y * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
        row (outputColumn B row) * z).coeff (f * N + v)) := by
  classical
  let o := (B.outputEquiv).symm row
  let r := B.rank o.1
  let d := o.2.1
  let T : SkewSeries C p :=
    expRankOp (Fq := Fq) C p r d - expRankOpTrunc (Fq := Fq) C p N r d
  have hEntry : (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N)
      row (outputColumn B row) = T := by
    simp [T, r, d, o, blockOp, blockOpTrunc, outputColumn, Matrix.sub_apply]
  rw [hEntry]
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  let m := f * N + v
  rw [coeff_mul_range_sum_aux (y * T) z m]
  refine (hI _).mp (Subring.sum_mem I fun a ha => ?_)
  have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  by_cases hlow : a < f * N
  · have hyT0 : (y * T).coeff a = 0 := by
      rw [coeff_mul_range_sum_aux y T a]
      refine Finset.sum_eq_zero fun i himem => ?_
      have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp himem)
      have hlt : a - i < f * N := by omega
      have hT0 : T.coeff (a - i) = 0 :=
        expRankOp_tail_coeff_zero_of_lt (Fq := Fq) (C := C) p f N r d (a - i) hf hlt
      rw [hT0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
    rw [hyT0, zero_mul]
    exact I.zero_mem
  · have ha_ge : f * N ≤ a := by omega
    have hz_int : IntegralAway (Fq := Fq) π (z.coeff (m - a)) := hz (m - a) (by
      dsimp [m]; omega)
    have hyT_int : IntegralAway (Fq := Fq) π ((y * T).coeff a) := by
      rw [coeff_mul_range_sum_aux y T a]
      apply (hI _).mp
      refine Subring.sum_mem I fun i himem => ?_
      have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp himem)
      by_cases hlow' : a - i < f * N
      · have hT0 : T.coeff (a - i) = 0 :=
          expRankOp_tail_coeff_zero_of_lt (Fq := Fq) (C := C) p f N r d (a - i) hf hlow'
        rw [hT0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
        exact I.zero_mem
      · have hge' : f * N ≤ a - i := by omega
        have hle_t : a - i ≤ f * N + v := by
          have : a - i ≤ a := Nat.sub_le a i
          have : a ≤ m := ha_le
          dsimp [m] at this ⊢
          omega
        have hT_int : IntegralAway (Fq := Fq) π (T.coeff (a - i)) := by
          dsimp [T]
          exact expRankOp_tail_coeff_integralAway_of_not_dvd (Fq := Fq) (C := C)
            p f N v r d (a - i) hf (by have := B.rank_pos o.1; simpa [r] using this)
            hnot hNv hge' hle_t hm hi hd
        have hi_le_v : i ≤ v := by
          have : a - i ≥ f * N := hge'
          have : a ≤ f * N + v := by
            have := ha_le
            dsimp [m] at this
            omega
          omega
        have hy_int : IntegralAway (Fq := Fq) π (y.coeff i) := hy i hi_le_v
        have hprod : IntegralAway (Fq := Fq) π
            (y.coeff i * (T.coeff (a - i)) ^ (p ^ i)) :=
          (hI _).mp (I.mul_mem ((hI _).mpr hy_int)
            (I.pow_mem ((hI _).mpr hT_int) (p ^ i)))
        exact (hI _).mpr hprod
    have hpowz : (z.coeff (m - a)) ^ (p ^ a) ∈ I :=
      I.pow_mem ((hI _).mpr hz_int) (p ^ a)
    have hprodI : (y * T).coeff a * (z.coeff (m - a)) ^ (p ^ a) ∈ I :=
      I.mul_mem ((hI _).mpr hyT_int) hpowz
    exact hprodI

/-- Full-row tail coefficient integrality, without any rank guard. -/
private lemma fullTail_integralAway_of_truncIntegral
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * R = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f R)
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway (Fq := Fq) π
        ((∑ row : Fin B.totalOutputs,
            (L * Q) α row * (blockOp (Fq := Fq) B C p -
              blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
                R (outputColumn B row) β).coeff (f * N + v)) := by
  classical
  obtain ⟨Ng0, hNg0⟩ := integralAway_pairTruncation_block (Fq := Fq) B C p f hf
    P Q hP hQ hPa hQa L R hL hR hLI hRI α β v
  refine ⟨Ng0, fun N hN π hm hi hd => ?_⟩
  have hNgv := hNg0 N hN π hm hi hd
  let D := blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N
  have hDcol : ∀ row col, col ≠ outputColumn B row → D row col = 0 := by
    intro row col hcol
    have hcol' : col ≠ B.inputEquiv
        (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ :
          Blocks.InputIdx B) := by
      simpa [outputColumn] using hcol
    simp only [D, Matrix.sub_apply, blockOp, blockOpTrunc, outputColumn, Matrix.of_apply]
    simp [hcol']
  have hdiff : (P + Q * blockOp (Fq := Fq) B C p) -
      (P + Q * blockOpTrunc (Fq := Fq) B C p N) = Q * D := by
    dsimp only [D]
    rw [Matrix.mul_sub]
    abel
  have hS1 : (∑ i : Fin s, ∑ j : Fin B.totalInputs,
        (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
          (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β)) =
      ((L * Q) * D * R) α β := by
    have hstep : (∑ i : Fin s, ∑ j : Fin B.totalInputs,
          (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
            (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β)) =
        (L * ((P + Q * blockOp (Fq := Fq) B C p) -
          (P + Q * blockOpTrunc (Fq := Fq) B C p N)) * R) α β := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc]
    rw [hstep, hdiff]
    simp only [Matrix.mul_assoc]
  have hTailSparse : (∑ row : Fin B.totalOutputs,
        (L * Q) α row * D row (outputColumn B row) * R (outputColumn B row) β) =
      ((L * Q) * D * R) α β := by
    have hRHS : ((L * Q) * D * R) α β =
        ∑ col : Fin B.totalInputs, ∑ row : Fin B.totalOutputs,
          (L * Q) α row * D row col * R col β := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [hRHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun row _ => ?_
    have hsingle : (∑ col : Fin B.totalInputs,
        (L * Q) α row * D row col * R col β) =
        (L * Q) α row * D row (outputColumn B row) * R (outputColumn B row) β := by
      refine Finset.sum_eq_single (outputColumn B row) ?_ ?_
      · intro col _ hcol
        rw [hDcol row col hcol]
        simp
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    exact hsingle.symm
  have hTailEq : (∑ row : Fin B.totalOutputs,
        (L * Q) α row * D row (outputColumn B row) * R (outputColumn B row) β) =
      ∑ i : Fin s, ∑ j : Fin B.totalInputs,
        (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
          (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β) := by
    rw [hTailSparse, hS1]
  have hcoeff : ((∑ row : Fin B.totalOutputs,
        (L * Q) α row * D row (outputColumn B row) * R (outputColumn B row) β).coeff (f * N + v))
      = ((∑ i : Fin s, ∑ j : Fin B.totalInputs,
        (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
          (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β)).coeff (f * N + v)) := by
    rw [hTailEq]
  rw [hcoeff]
  exact hNgv

/-- Guard-free active-tail integrality: from polynomial algebraic `P, Q`,
kernel matrices `L, R` with `TruncIntegral`, and the kernel equations, the active-row tail
coefficient at `τ^(f*N + v)` is integral away from every degree-`N` prime for all large `N`.
This supplies the explicit `hActiveTail` hypothesis of
`exists_activeSeparationData_of_truncIntegral`. -/
theorem activeTail_integralAway_of_truncIntegral
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * R = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f R)
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway (Fq := Fq) π
        ((∑ row ∈ activeRows B N,
            (L * Q) α row * (blockOp (Fq := Fq) B C p -
              blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
                R (outputColumn B row) β).coeff (f * N + v)) := by
  classical
  obtain ⟨Nf0, hNf0⟩ := fullTail_integralAway_of_truncIntegral (Fq := Fq) B C p f hf
    P Q hP hQ hPa hQa L R hL hR hLI hRI α β v
  obtain ⟨cL, N0L, hLtr⟩ := hLI
  obtain ⟨cR, N0R, hRtr⟩ := hRI
  let T : Finset C :=
    (Finset.univ : Finset (Fin s × Fin B.totalOutputs × Fin (v + 1))).image
      fun ijk => (Q ijk.1 ijk.2.1).coeff ijk.2.2
  have hTalg : ∀ x ∈ T, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    obtain ⟨ijk, _, rfl⟩ := Finset.mem_image.mp hx
    exact hQa ijk.1 ijk.2.1 ijk.2.2
  obtain ⟨NQ, hNQ⟩ := exists_N₀_finset (Fq := Fq) (K := C) T hTalg
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  let N0 := max (max Nf0 (max N0L N0R))
    (max (max (v + max cL cR + 1) NQ) (v + 1))
  refine ⟨N0, fun N hN π hm hi hd => ?_⟩
  have hBase : max Nf0 (max N0L N0R) ≤ N0 := by
    simp only [N0]
    exact le_max_left _ _
  have hNf : Nf0 ≤ N := by
    exact le_trans (le_trans (le_max_left _ _) hBase) hN
  have hNL : N0L ≤ N := by
    have h2 : N0L ≤ max N0L N0R := le_max_left _ _
    have h3 : max N0L N0R ≤ max Nf0 (max N0L N0R) := le_max_right _ _
    exact le_trans (le_trans (le_trans h2 h3) hBase) hN
  have hNR : N0R ≤ N := by
    have h2 : N0R ≤ max N0L N0R := le_max_right _ _
    have h3 : max N0L N0R ≤ max Nf0 (max N0L N0R) := le_max_right _ _
    exact le_trans (le_trans (le_trans h2 h3) hBase) hN
  have hNbig : v + max cL cR + 1 ≤ N := by
    have h1 : max (v + max cL cR + 1) NQ ≤
        max (max (v + max cL cR + 1) NQ) (v + 1) := le_max_left _ _
    have h2 : max (max (v + max cL cR + 1) NQ) (v + 1) ≤ N0 := le_max_right _ _
    exact le_trans (le_max_left _ _) (le_trans (le_trans h1 h2) hN)
  have hNQle : NQ ≤ N := by
    have h1 : max (v + max cL cR + 1) NQ ≤
        max (max (v + max cL cR + 1) NQ) (v + 1) := le_max_left _ _
    have h2 : max (max (v + max cL cR + 1) NQ) (v + 1) ≤ N0 := le_max_right _ _
    exact le_trans (le_max_right _ _) (le_trans (le_trans h1 h2) hN)
  have hNv : v < N := by
    have h1 : v + 1 ≤ max (max (v + max cL cR + 1) NQ) (v + 1) := le_max_right _ _
    have h2 : max (max (v + max cL cR + 1) NQ) (v + 1) ≤ N0 := le_max_right _ _
    omega
  have hNpos : 0 < N := by omega
  have hfN : v + max cL cR < f * N := by
    have hle : N ≤ f * N := by
      calc N = 1 * N := (one_mul N).symm
        _ ≤ f * N := Nat.mul_le_mul_right N hfpos
    omega
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  have hQcoeff : ∀ i row u, u ≤ v → IntegralAway (Fq := Fq) π ((Q i row).coeff u) := by
    intro i row u hu
    have hmemT : (Q i row).coeff u ∈ T := by
      refine Finset.mem_image.mpr ?_
      exact ⟨(i, row, (⟨u, Nat.lt_succ_of_le hu⟩ : Fin (v + 1))),
        Finset.mem_univ _, rfl⟩
    exact hNQ π hi (by rw [hd]; exact hNQle) _ hmemT
  have hLcoeff : ∀ i u, u ≤ v → IntegralAway (Fq := Fq) π ((L α i).coeff u) := by
    intro i u hu
    apply hLtr N hNL π hm hi hd α i u
    have hc_le : cL ≤ max cL cR := le_max_left _ _
    omega
  have hRcoeff : ∀ j u, u ≤ v → IntegralAway (Fq := Fq) π ((R j β).coeff u) := by
    intro j u hu
    apply hRtr N hNR π hm hi hd j β u
    have hc_le : cR ≤ max cL cR := le_max_right _ _
    omega
  have hy : ∀ row t, t ≤ v → IntegralAway (Fq := Fq) π (((L * Q) α row).coeff t) := by
    intro row t ht
    have hcoeff : ((L * Q) α row).coeff t =
        ∑ i : Fin s, (L α i * Q i row).coeff t := by
      have h := congrArg (fun a : SkewSeries C p => a.coeff t)
        (show ((L * Q) α row) = ∑ i : Fin s, L α i * Q i row from by
          rw [Matrix.mul_apply])
      let cH : SkewSeries C p →+ C :=
        ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
      exact h.trans (map_sum cH _ Finset.univ)
    rw [hcoeff]
    refine (hI _).mp (Subring.sum_mem I fun i _ => ?_)
    rw [coeff_mul_range_sum_aux (L α i) (Q i row) t]
    refine Subring.sum_mem I fun x hx => ?_
    have hx_le : x ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact I.mul_mem ((hI _).mpr (hLcoeff i x (by omega)))
      (I.pow_mem ((hI _).mpr (hQcoeff i row (t - x) (by omega))) _)
  have hz : ∀ col t, t ≤ v → IntegralAway (Fq := Fq) π ((R col β).coeff t) := by
    intro col t ht
    exact hRcoeff col t ht
  -- split full tail into active + inactive
  let term : Fin B.totalOutputs → SkewSeries C p := fun row =>
    (L * Q) α row * (blockOp (Fq := Fq) B C p -
      blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
        R (outputColumn B row) β
  let inactive : Finset (Fin B.totalOutputs) :=
    Finset.univ.filter (fun row => ¬ B.rank ((B.outputEquiv).symm row).1 ∣ N)
  have hFull : IntegralAway (Fq := Fq) π ((∑ row : Fin B.totalOutputs, term row).coeff (f * N + v)) :=
    hNf0 N hNf π hm hi hd
  have hInactiveSum : IntegralAway (Fq := Fq) π
      (∑ row ∈ inactive, (term row).coeff (f * N + v)) := by
    apply (hI _).mp
    refine Subring.sum_mem I fun row hrow => ?_
    have hrow' := Finset.mem_filter.mp hrow
    have hnot : ¬ B.rank ((B.outputEquiv).symm row).1 ∣ N := hrow'.2
    exact (hI _).mpr (inactive_tail_row_integralAway (Fq := Fq) B C p f N v hf
      ((L * Q) α row) (R (outputColumn B row) β) row hnot hNv hm hi hd
      (fun t ht => hy row t ht) (fun t ht => hz (outputColumn B row) t ht))
  let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff (f * N + v), rfl⟩, fun _ _ => rfl⟩
  have hFullCoeff : (∑ row : Fin B.totalOutputs, term row).coeff (f * N + v) =
      ∑ row : Fin B.totalOutputs, (term row).coeff (f * N + v) :=
    map_sum cH _ _
  have hActCoeff : (∑ row ∈ activeRows B N, term row).coeff (f * N + v) =
      ∑ row ∈ activeRows B N, (term row).coeff (f * N + v) :=
    map_sum cH _ _
  have hInactCoeff : (∑ row ∈ inactive, term row).coeff (f * N + v) =
      ∑ row ∈ inactive, (term row).coeff (f * N + v) :=
    map_sum cH _ _
  have hUnivSplit : ∑ row : Fin B.totalOutputs, (term row).coeff (f * N + v) =
      (∑ row ∈ activeRows B N, (term row).coeff (f * N + v)) +
        ∑ row ∈ inactive, (term row).coeff (f * N + v) := by
    simp only [activeRows, inactive]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun row => B.rank ((B.outputEquiv).symm row).1 ∣ N)
      (fun row => (term row).coeff (f * N + v))).symm
  have hFullI : (∑ row : Fin B.totalOutputs, term row).coeff (f * N + v) ∈ I :=
    (hI _).mpr hFull
  have hInactI : (∑ row ∈ inactive, (term row).coeff (f * N + v)) ∈ I :=
    (hI _).mpr hInactiveSum
  have hActiveI : (∑ row ∈ activeRows B N, (term row).coeff (f * N + v)) ∈ I := by
    have h := hFullI
    rw [hFullCoeff, hUnivSplit] at h
    have hsub := I.sub_mem h hInactI
    simpa using hsub
  rw [hActCoeff]
  exact (hI _).mp hActiveI



/-- Coefficients of `VrankOp` are algebraic over `k = F_q(θ)`. -/
lemma isAlgebraic_coeff_VrankOp {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p r j b t : ℕ) :
    IsAlgebraic (RatFunc Fq) ((VrankOp (Fq := Fq) C p r j b).coeff t) := by
  classical
  by_cases h : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a ∧
      qRank (Fq := Fq) r ^ a * b ≤ j
  · simp [VrankOp, h, isAlgebraic_algebraMap]
  · have hz : (VrankOp (Fq := Fq) C p r j b).coeff t = 0 := by
      simp [VrankOp, h]
    rw [hz]
    exact isAlgebraic_zero

/-- Coefficients of `UrankTop` are algebraic when those of `A` are. -/
lemma isAlgebraic_coeff_UrankTop {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p : ℕ) [Fact p.Prime] [CharP C p] (B : Blocks) {s : ℕ}
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hA : ∀ i j t, IsAlgebraic (RatFunc Fq) ((A i j).coeff t))
    (i : Fin B.num) (b : ℕ) (α : Fin s) (ν : Fin (B.width i)) (t : ℕ) :
    IsAlgebraic (RatFunc Fq)
      ((UrankTop (Fq := Fq) p B A i b α ν).coeff t) := by
  classical
  let cH : SkewSeries C p →+ C :=
    ⟨⟨fun a => a.coeff t, rfl⟩, fun _ _ => rfl⟩
  have hsum : (UrankTop (Fq := Fq) p B A i b α ν).coeff t =
      ∑ j : Fin (B.order i + 1),
        (if b ≤ (j : ℕ) then
          blockSlice B A i j α ν * VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) b
        else 0).coeff t := by
    dsimp [UrankTop]
    exact map_sum cH (fun j : Fin (B.order i + 1) =>
      if b ≤ (j : ℕ) then
        blockSlice B A i j α ν * VrankOp (Fq := Fq) C p (B.rank i) (j : ℕ) b
      else 0) Finset.univ
  rw [hsum, ← mem_algebraicClosure_iff]
  refine sum_mem fun j _ => ?_
  by_cases h : b ≤ (j : ℕ)
  · rw [if_pos h]
    refine (mem_algebraicClosure_iff).mpr ?_
    apply isAlgebraic_coeff_mul
    · intro u
      dsimp [blockSlice]
      exact hA _ _ _
    · intro u
      exact isAlgebraic_coeff_VrankOp (Fq := Fq) p (B.rank i) (j : ℕ) b u
  · rw [if_neg h]
    simp

/-- The top output row of block `i` at its leading derivative order. -/
noncomputable def topRow {C : Type*} [Field C] {p : ℕ} {s : ℕ} (B : Blocks)
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (ν : Fin (B.width i)) : Fin B.totalOutputs :=
  B.outputEquiv
    ⟨i, ⟨blockLeading B A i, Nat.lt_succ_of_le (blockLeading_le B A i)⟩, ν⟩

lemma symm_topRow {C : Type*} [Field C] {p : ℕ} {s : ℕ} (B : Blocks)
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (ν : Fin (B.width i)) :
    B.outputEquiv.symm (topRow B A i ν) =
      ⟨i, ⟨⟨blockLeading B A i, Nat.lt_succ_of_le (blockLeading_le B A i)⟩, ν⟩⟩ := by
  unfold topRow
  exact Equiv.symm_apply_apply B.outputEquiv _

lemma outputColumn_topRow {C : Type*} [Field C] {p : ℕ} {s : ℕ} (B : Blocks)
    (A : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p)) (i : Fin B.num)
    (ν : Fin (B.width i)) :
    outputColumn B (topRow B A i ν) = B.inputEquiv ⟨i, ν⟩ := by
  dsimp only [outputColumn]
  rw [symm_topRow]


lemma qRank_pos (r : ℕ) : 0 < qRank (Fq := Fq) r := by
  dsimp [qRank]
  exact pow_pos Fintype.card_pos r

lemma qRank_ge_one (r : ℕ) : 1 ≤ qRank (Fq := Fq) r :=
  Nat.succ_le_of_lt (qRank_pos r)

lemma qRank_gt_one {r : ℕ} (hr : 0 < r) : 1 < qRank (Fq := Fq) r := by
  dsimp [qRank]
  have hq2 : 1 < Fintype.card Fq := Fintype.one_lt_card
  calc 1 < Fintype.card Fq := hq2
    _ = Fintype.card Fq ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
    _ = qRank (Fq := Fq) r := rfl

lemma qRank_pow_ge_one (r a : ℕ) : 1 ≤ qRank (Fq := Fq) r ^ a := by
  have h : 0 < qRank (Fq := Fq) r ^ a := pow_pos (qRank_pos r) a
  omega

lemma qRank_pow_ge_two {r a : ℕ} (hr : 0 < r) (ha : 0 < a) :
    2 ≤ qRank (Fq := Fq) r ^ a := by
  have h2 : 2 ≤ qRank (Fq := Fq) r := Nat.succ_le_of_lt (qRank_gt_one (Fq := Fq) hr)
  have hle : qRank (Fq := Fq) r ^ 1 ≤ qRank (Fq := Fq) r ^ a :=
    Nat.pow_le_pow_right (by exact qRank_pos (Fq := Fq) r) (by omega : 1 ≤ a)
  have hle' : qRank (Fq := Fq) r ≤ qRank (Fq := Fq) r ^ a := by simpa using hle
  exact le_trans h2 hle' 

lemma qRank_pow_mul_le_self_iff {r a b : ℕ} (hr : 0 < r) (hb : 0 < b) :
    qRank (Fq := Fq) r ^ a * b ≤ b ↔ a = 0 := by
  constructor
  · intro hle
    by_contra ha
    have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have h2 := qRank_pow_ge_two (Fq := Fq) hr hapos
    have hmul : 2 * b ≤ qRank (Fq := Fq) r ^ a * b := Nat.mul_le_mul_right b h2
    omega
  · intro h
    subst h
    simp

/-- `sepA` at the leading order of block `i` vanishes off the top-row family. -/
lemma sepA_eq_zero_of_not_topRow
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (α : Fin s) (v ℓ : ℕ) (i : Fin B.num) (row : Fin B.totalOutputs)
    (hnot : ∀ ν : Fin (B.width i), row ≠ topRow B (L * Q) i ν) :
    sepA (Fq := Fq) B C p f L Q α v (B.rank i) ℓ (blockLeading B (L * Q) i) row = 0 := by
  classical
  generalize h_o : B.outputEquiv.symm row = o
  obtain ⟨oi, jf, νf⟩ := o
  have hrow : row = B.outputEquiv ⟨oi, jf, νf⟩ := by
    have h := congrArg B.outputEquiv h_o
    simpa using h
  simp only [sepA]
  rw [h_o]
  by_cases hrk : B.rank oi = B.rank i
  · rw [if_pos hrk]
    have hi : oi = i := B.rank_injective hrk
    subst hi
    by_cases hle : (jf : ℕ) ≤ blockLeading B (L * Q) oi
    · by_cases heq : (jf : ℕ) = blockLeading B (L * Q) oi
      · exfalso
        have hjf : jf =
            (⟨blockLeading B (L * Q) oi, Nat.lt_succ_of_le (blockLeading_le B (L * Q) oi)⟩ :
              Fin (B.order oi + 1)) := Fin.ext heq
        have hrowTop : row = topRow B (L * Q) oi νf := by
          rw [hrow, hjf]
          rfl
        exact hnot νf hrowTop
      · have hlt : (jf : ℕ) < blockLeading B (L * Q) oi := by omega
        refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun a _ => ?_
        by_cases hcond : i' + f * B.rank oi * a = ℓ
        · rw [if_pos hcond]
          have hinner : ¬ qRank (Fq := Fq) (B.rank oi) ^ a *
              blockLeading B (L * Q) oi ≤ (jf : ℕ) := by
            intro hq
            have hq1 : 1 ≤ qRank (Fq := Fq) (B.rank oi) ^ a :=
              qRank_pow_ge_one (Fq := Fq) (B.rank oi) a
            have hmul : 1 * blockLeading B (L * Q) oi ≤
                qRank (Fq := Fq) (B.rank oi) ^ a * blockLeading B (L * Q) oi :=
              Nat.mul_le_mul_right _ hq1
            omega
          rw [if_neg hinner]
          simp
        · rw [if_neg hcond]
    · have hlt : blockLeading B (L * Q) oi < (jf : ℕ) := by omega
      have hdle : (jf : ℕ) ≤ B.order oi := Nat.lt_succ_iff.mp jf.isLt
      have hnotslice : ¬ BlockSlice B (L * Q) oi (jf : ℕ) :=
        blockLeading_max B (L * Q) oi hlt hdle
      have hzero : (L * Q) α (B.outputEquiv ⟨oi, jf, νf⟩) = 0 := by
        have h := blockSlice_eq_zero_of_not_BlockSlice B (L * Q) oi hdle hnotslice α νf
        simpa [blockSlice] using h
      have hzero' : (L * Q) α row = 0 := by
        rw [hrow]
        exact hzero
      simp [hzero']
  · rw [if_neg hrk]



lemma p_pow_f_mul_eq_qRank {p f r a : ℕ} (hf : Fintype.card Fq = p ^ f) :
    p ^ (f * r * a) = qRank (Fq := Fq) r ^ a := by
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    dsimp [qRank]
    rw [hf, ← pow_mul]
  rw [hqr]
  exact pow_mul p (f * r) a

lemma eq_mul_of_pow_eq_qRank_pow {p f r a t : ℕ} [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) (h : p ^ t = qRank (Fq := Fq) r ^ a) :
    t = f * r * a := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hqr : qRank (Fq := Fq) r = p ^ (f * r) := by
    dsimp [qRank]
    rw [hf, ← pow_mul]
  apply Nat.pow_right_injective hp1
  calc p ^ t = qRank (Fq := Fq) r ^ a := h
    _ = (p ^ (f * r)) ^ a := by rw [hqr]
    _ = p ^ (f * r * a) := (pow_mul p (f * r) a).symm

lemma vrankOp_coeff_of_witness {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p r j b t a : ℕ) (hr : 0 < r)
    (hpow : p ^ t = qRank (Fq := Fq) r ^ a)
    (hle : qRank (Fq := Fq) r ^ a * b ≤ j) :
    (VrankOp (Fq := Fq) C p r j b).coeff t =
      algebraMap (RatFunc Fq) C
        (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a * b)
          (DrankRat (Fq := Fq) r a)⁻¹) := by
  classical
  have hw : ∃ a' : ℕ, p ^ t = qRank (Fq := Fq) r ^ a' ∧
      qRank (Fq := Fq) r ^ a' * b ≤ j := ⟨a, hpow, hle⟩
  have hq2 : 2 ≤ qRank (Fq := Fq) r := Nat.succ_le_of_lt (qRank_gt_one (Fq := Fq) hr)
  have huniq : ∀ a', p ^ t = qRank (Fq := Fq) r ^ a' → a' = a := by
    intro a' ha'
    apply Nat.pow_right_injective hq2
    exact ha'.symm.trans hpow
  have hfind : Nat.find hw = a := huniq (Nat.find hw) (Nat.find_spec hw).1
  have hV : (VrankOp (Fq := Fq) C p r j b).coeff t =
      algebraMap (RatFunc Fq) C
        (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ (Nat.find hw) * b)
          (DrankRat (Fq := Fq) r (Nat.find hw))⁻¹) := by
    dsimp [VrankOp]
    rw [dif_pos hw]
  rw [hV, hfind]

lemma vrankOp_coeff_eq_zero_of_no_witness {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p r j b t : ℕ)
    (hw : ¬ ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a ∧ qRank (Fq := Fq) r ^ a * b ≤ j) :
    (VrankOp (Fq := Fq) C p r j b).coeff t = 0 := by
  dsimp [VrankOp]
  rw [dif_neg hw]

/-- Inner `a`-sum in `sepA` at a top row equals the corresponding `VrankOp` coefficient. -/
lemma sepA_inner_eq_vrankOp {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (p f ℓ i' v r j b : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) (hfp : 0 < f) (hr : 0 < r)
    (hiℓ : i' ≤ ℓ) (hℓv : ℓ ≤ v) (x : C) :
    (∑ a ∈ Finset.range (v + 1),
      if i' + f * r * a = ℓ then
        x * (if qRank (Fq := Fq) r ^ a * b ≤ j then
          (algebraMap (RatFunc Fq) C
            (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a * b)
              (DrankRat (Fq := Fq) r a)⁻¹)) ^ (p ^ i')
        else 0)
      else 0)
    = x * (VrankOp (Fq := Fq) C p r j b).coeff (ℓ - i') ^ (p ^ i') := by
  classical
  let t := ℓ - i'
  have hit : i' + t = ℓ := by omega
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases hw : ∃ a : ℕ, p ^ t = qRank (Fq := Fq) r ^ a ∧
      qRank (Fq := Fq) r ^ a * b ≤ j
  · let a0 := Nat.find hw
    have hspec := Nat.find_spec hw
    have hV : (VrankOp (Fq := Fq) C p r j b).coeff t =
        algebraMap (RatFunc Fq) C
          (hasseDerivRat (Fq := Fq) (j - qRank (Fq := Fq) r ^ a0 * b)
            (DrankRat (Fq := Fq) r a0)⁻¹) :=
      vrankOp_coeff_of_witness (Fq := Fq) p r j b t a0 hr hspec.1 hspec.2
    have ha0_le_mlt : f * r * a0 = t := (eq_mul_of_pow_eq_qRank_pow (Fq := Fq) hf hspec.1).symm
    have hfrpos : 0 < f * r := Nat.mul_pos hfp hr
    have ha0_mem : a0 ∈ Finset.range (v + 1) := by
      refine Finset.mem_range.mpr ?_
      have h1 : a0 ≤ f * r * a0 := by
        calc a0 = 1 * a0 := (one_mul a0).symm
          _ ≤ f * r * a0 := Nat.mul_le_mul_right a0 (Nat.succ_le_of_lt hfrpos)
      omega
    have hcond0 : i' + f * r * a0 = ℓ := by omega
    rw [Finset.sum_eq_single a0]
    · rw [if_pos hcond0, if_pos hspec.2, hV]
    · intro a ha hne
      by_cases hcond : i' + f * r * a = ℓ
      · rw [if_pos hcond]
        have ht_eq : t = f * r * a := by omega
        have hpowa : p ^ t = qRank (Fq := Fq) r ^ a := by
          rw [ht_eq]
          exact p_pow_f_mul_eq_qRank (Fq := Fq) (p := p) (f := f) (r := r) (a := a) hf
        have hinner : ¬ qRank (Fq := Fq) r ^ a * b ≤ j := by
          intro hlea
          have haeq : a = a0 := by
            have hq2 : 2 ≤ qRank (Fq := Fq) r :=
              Nat.succ_le_of_lt (qRank_gt_one (Fq := Fq) hr)
            apply Nat.pow_right_injective hq2
            exact hpowa.symm.trans hspec.1
          exact hne haeq
        rw [if_neg hinner]
        simp
      · rw [if_neg hcond]
    · intro hnot
      exact absurd ha0_mem hnot
  · have hV : (VrankOp (Fq := Fq) C p r j b).coeff t = 0 :=
      vrankOp_coeff_eq_zero_of_no_witness (Fq := Fq) p r j b t hw
    rw [hV]
    simp only [zero_pow (pow_ne_zero i' hp_ne), mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hcond : i' + f * r * a = ℓ
    · rw [if_pos hcond]
      have ht_eq : t = f * r * a := by omega
      have hpowa : p ^ t = qRank (Fq := Fq) r ^ a := by
        rw [ht_eq]
        exact p_pow_f_mul_eq_qRank (Fq := Fq) (p := p) (f := f) (r := r) (a := a) hf
      have hinner : ¬ qRank (Fq := Fq) r ^ a * b ≤ j := by
        intro hlea
        exact hw ⟨a, hpowa, hlea⟩
      rw [if_neg hinner]
      simp
    · rw [if_neg hcond]


/-- `sepA` at the top row is the coefficient of `blockSlice * VrankOp` at the leading order. -/
lemma sepA_rowTop_eq_leadingSlice_mul_VrankOp
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (B : Blocks) (p f ℓ v : ℕ) [Fact p.Prime]
    (hf : Fintype.card Fq = p ^ f) (hfp : 0 < f)
    {s : ℕ} (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (α : Fin s) (i : Fin B.num) (ν : Fin (B.width i)) (hℓv : ℓ ≤ v) :
    sepA (Fq := Fq) B C p f L Q α v (B.rank i) ℓ (blockLeading B (L * Q) i)
      (topRow B (L * Q) i ν)
    = (blockSlice B (L * Q) i
        ⟨blockLeading B (L * Q) i, Nat.lt_succ_of_le (blockLeading_le B (L * Q) i)⟩
        α ν * VrankOp (Fq := Fq) C p (B.rank i) (blockLeading B (L * Q) i)
          (blockLeading B (L * Q) i)).coeff ℓ := by
  classical
  let A := L * Q
  let b0 := blockLeading B A i
  let jtop : Fin (B.order i + 1) :=
    ⟨b0, Nat.lt_succ_of_le (blockLeading_le B A i)⟩
  let row := topRow B A i ν
  have hrow_slice : A α row = blockSlice B A i jtop α ν := rfl
  change sepA (Fq := Fq) B C p f L Q α v (B.rank i) ℓ b0 row =
    (blockSlice B A i jtop α ν *
      VrankOp (Fq := Fq) C p (B.rank i) b0 b0).coeff ℓ
  dsimp only [sepA]
  rw [show B.outputEquiv.symm row =
      ⟨i, ⟨⟨b0, Nat.lt_succ_of_le (blockLeading_le B A i)⟩, ν⟩⟩ from
    symm_topRow B A i ν]
  rw [if_pos rfl]
  -- rewrite RHS coefficient
  rw [coeff_mul_range_sum_aux]
  -- LHS: sum over i' of inner sum
  have hL : (∑ i' ∈ Finset.range (v + 1),
      ∑ a ∈ Finset.range (v + 1),
        if i' + f * B.rank i * a = ℓ then
          (A α row).coeff i' *
            (if qRank (Fq := Fq) (B.rank i) ^ a * b0 ≤ b0 then
              (algebraMap (RatFunc Fq) C
                (hasseDerivRat (Fq := Fq) (b0 - qRank (Fq := Fq) (B.rank i) ^ a * b0)
                  (DrankRat (Fq := Fq) (B.rank i) a)⁻¹)) ^ (p ^ i')
            else 0)
        else 0)
      = ∑ i' ∈ Finset.range (v + 1),
        if i' ≤ ℓ then
          (A α row).coeff i' *
            (VrankOp (Fq := Fq) C p (B.rank i) b0 b0).coeff (ℓ - i') ^ (p ^ i')
        else 0 := by
    refine Finset.sum_congr rfl fun i' hi' => ?_
    have hi'le_v : i' ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    by_cases hi'ℓ : i' ≤ ℓ
    · rw [if_pos hi'ℓ]
      exact sepA_inner_eq_vrankOp (Fq := Fq) (C := C) p f ℓ i' v (B.rank i) b0 b0
        hf hfp (B.rank_pos i) hi'ℓ hℓv ((A α row).coeff i')
    · rw [if_neg hi'ℓ]
      refine Finset.sum_eq_zero fun a ha => ?_
      by_cases hcond : i' + f * B.rank i * a = ℓ
      · exfalso; omega
      · rw [if_neg hcond]
  rw [hL]
  -- restrict range(v+1) to range(ℓ+1)
  let g : ℕ → C := fun i' => (A α row).coeff i' *
    (VrankOp (Fq := Fq) C p (B.rank i) b0 b0).coeff (ℓ - i') ^ (p ^ i')
  have hsub : Finset.range (ℓ + 1) ⊆ Finset.range (v + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hzero : ∀ i' ∈ Finset.range (v + 1), i' ∉ Finset.range (ℓ + 1) →
      (if i' ≤ ℓ then g i' else 0) = 0 := by
    intro i' hi' hnot
    have hilt : ℓ + 1 ≤ i' := by
      by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
    have : ¬ i' ≤ ℓ := by omega
    rw [if_neg this]
  have hsum1 : (∑ i' ∈ Finset.range (v + 1), (if i' ≤ ℓ then g i' else 0))
      = ∑ i' ∈ Finset.range (ℓ + 1), g i' := by
    calc
      (∑ i' ∈ Finset.range (v + 1), (if i' ≤ ℓ then g i' else 0))
          = ∑ i' ∈ Finset.range (ℓ + 1), (if i' ≤ ℓ then g i' else 0) :=
            (Finset.sum_subset hsub hzero).symm
      _ = ∑ i' ∈ Finset.range (ℓ + 1), g i' := by
            refine Finset.sum_congr rfl fun i' hi' => ?_
            have : i' ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
            rw [if_pos this]
  rw [show (∑ i' ∈ Finset.range (v + 1), if i' ≤ ℓ then g i' else 0)
      = ∑ i' ∈ Finset.range (ℓ + 1), g i' from hsum1]
  refine Finset.sum_congr rfl fun i' hi' => ?_
  have hslice : (blockSlice B A i jtop α ν).coeff i' = (A α row).coeff i' :=
    congrArg (fun x : SkewSeries C p => x.coeff i') hrow_slice.symm
  rw [hslice]

/-- `sepA` vanishes above the leading derivative order of block `i`. -/
lemma sepA_eq_zero_of_blockLeading_lt
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (p f : ℕ) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (α : Fin s) (v ℓ : ℕ) (i : Fin B.num) (b : ℕ)
    (hb : blockLeading B (L * Q) i < b) (row : Fin B.totalOutputs) :
    sepA (Fq := Fq) B C p f L Q α v (B.rank i) ℓ b row = 0 := by
  classical
  generalize h_o : B.outputEquiv.symm row = o
  obtain ⟨oi, jf, νf⟩ := o
  have hrow : row = B.outputEquiv ⟨oi, jf, νf⟩ := by
    have h := congrArg B.outputEquiv h_o
    simpa using h
  simp only [sepA]
  rw [h_o]
  by_cases hrk : B.rank oi = B.rank i
  · rw [if_pos hrk]
    have hi : oi = i := B.rank_injective hrk
    subst hi
    by_cases hle : (jf : ℕ) ≤ blockLeading B (L * Q) oi
    · refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hcond : i' + f * B.rank oi * a = ℓ
      · rw [if_pos hcond]
        have hinner : ¬ qRank (Fq := Fq) (B.rank oi) ^ a * b ≤ (jf : ℕ) := by
          intro hq
          have hq1 : 1 ≤ qRank (Fq := Fq) (B.rank oi) ^ a :=
            qRank_pow_ge_one (Fq := Fq) (B.rank oi) a
          have hmul : 1 * b ≤ qRank (Fq := Fq) (B.rank oi) ^ a * b :=
            Nat.mul_le_mul_right b hq1
          omega
        rw [if_neg hinner]
        simp
      · rw [if_neg hcond]
    · have hlt : blockLeading B (L * Q) oi < (jf : ℕ) := by omega
      have hdle : (jf : ℕ) ≤ B.order oi := Nat.lt_succ_iff.mp jf.isLt
      have hnotslice : ¬ BlockSlice B (L * Q) oi (jf : ℕ) :=
        blockLeading_max B (L * Q) oi hlt hdle
      have hzero : (L * Q) α (B.outputEquiv ⟨oi, jf, νf⟩) = 0 := by
        have h := blockSlice_eq_zero_of_not_BlockSlice B (L * Q) oi hdle hnotslice α νf
        simpa [blockSlice] using h
      have hzero' : (L * Q) α row = 0 := by
        rw [hrow]
        exact hzero
      simp [hzero']
  · rw [if_neg hrk]

lemma sepA_rowTop_eq_UrankTop_coeff
    {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (B : Blocks) (p f ℓ v : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f) (hfp : 0 < f)
    {s : ℕ} (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (α : Fin s) (i : Fin B.num) (hret : i ∈ retainedBlocks B (L * Q))
    (ν : Fin (B.width i)) (hℓv : ℓ ≤ v) :
    sepA (Fq := Fq) B C p f L Q α v (B.rank i) ℓ (blockLeading B (L * Q) i)
      (topRow B (L * Q) i ν)
    = (UrankTop (Fq := Fq) p B (L * Q) i (blockLeading B (L * Q) i) α ν).coeff ℓ := by
  classical
  let A := L * Q
  let b0 := blockLeading B A i
  rw [sepA_rowTop_eq_leadingSlice_mul_VrankOp (Fq := Fq) (C := C) B p f ℓ v hf hfp L Q α i ν hℓv]
  -- use UrankTop_blockLeading_eq
  have hU := UrankTop_blockLeading_eq (Fq := Fq) (C := C) p B A i hret α ν
  rw [hU]
  dsimp only [leadingSlice, A, b0] at *
  by_cases hb0 : blockLeading B (L * Q) i = 0
  · rw [if_pos hb0]
    have hV0 : VrankOp (Fq := Fq) C p (B.rank i)
        (blockLeading B (L * Q) i) (blockLeading B (L * Q) i) =
        expRankOp (Fq := Fq) C p (B.rank i) 0 := by
      rw [hb0]
      exact VrankOp_zero_eq_expRankOp (Fq := Fq) (C := C) p (B.rank i) (0 : ℕ) (B.rank_pos i)
    rw [hV0]
  · rw [if_neg hb0]
    have hbpos : 0 < blockLeading B (L * Q) i := Nat.pos_of_ne_zero hb0
    have hV := VrankOp_self_eq_one (Fq := Fq) (C := C) p (B.rank i)
      (blockLeading B (L * Q) i) (B.rank_pos i) hbpos
    rw [hV, mul_one]

/-- Explicit normalized-hint integrality for the canonical separation families `sepA`, `sepC`
(the `hint` component of `exists_activeSeparationData_of_truncIntegral`, exposed with the
concrete definitions so it can feed with a per-rank cutoff). -/
lemma sepA_hint_integralAway
    (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    [Algebra Fq[X] C] [IsScalarTower Fq[X] (RatFunc Fq) C]
    (p f : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (Rmat : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * Rmat = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f Rmat)
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway (Fq := Fq) π
        (∑ r ∈ (sepRanks B).filter (fun r => r ∣ N), ∑ i ∈ sepIdxSet v,
          ∑ b ∈ Finset.range (sepBmax B r + 1),
            (algebraMap (RatFunc Fq) C (dRankHasse (Fq := Fq) r N b)) ^ (p ^ i) *
              ∑ row : Fin (sepWidth B r),
                sepA (Fq := Fq) B C p f L Q α v r i b row *
                  (sepC (Fq := Fq) B C Rmat β v r i b row) ^
                    (Fintype.card Fq ^ N * p ^ i)) := by
  classical
  obtain ⟨Nt0, hNt0⟩ := activeTail_integralAway_of_truncIntegral (Fq := Fq)
    B C p f hf P Q hP hQ hPa hQa L Rmat hL hR hLI hRI α β v
  let yv : Fin B.totalOutputs → SkewSeries C p := fun row => (L * Q) α row
  let zv : Fin B.totalInputs → SkewSeries C p := fun col => Rmat col β
  obtain ⟨Nf0, hNf0⟩ := integralAway_tail_expansion_block_activeRows (Fq := Fq)
    B C p f hf yv zv v
  obtain ⟨cL, N0L, hLtr⟩ := hLI
  obtain ⟨cR, N0R, hRtr⟩ := hRI
  let T : Finset C :=
    (Finset.univ : Finset (Fin s × Fin B.totalOutputs × Fin (v + 1))).image
      fun ijk => (Q ijk.1 ijk.2.1).coeff ijk.2.2
  have hTalg : ∀ x ∈ T, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    obtain ⟨ijk, _, rfl⟩ := Finset.mem_image.mp hx
    exact hQa ijk.1 ijk.2.1 ijk.2.2
  obtain ⟨NQ, hNQ⟩ := exists_N₀_finset (Fq := Fq) (K := C) T hTalg
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  let N0 := max (max Nf0 Nt0) (max (max N0L N0R) (max (v + max cL cR + 1) NQ))
  refine ⟨N0, fun N hN π hm hi hd => ?_⟩
  have hNf : Nf0 ≤ N := by
    have h1 : max Nf0 Nt0 ≤ N0 := by simp only [N0]; exact le_max_left _ _
    exact le_trans (le_trans (le_max_left _ _) h1) hN
  have hNt : Nt0 ≤ N := by
    have h1 : max Nf0 Nt0 ≤ N0 := by simp only [N0]; exact le_max_left _ _
    exact le_trans (le_trans (le_max_right _ _) h1) hN
  have hNL : N0L ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max N0L N0R ≤ max (max N0L N0R) (max (v + max cL cR + 1) NQ) :=
      le_max_left _ _
    exact le_trans (le_max_left _ _) (le_trans (le_trans h2 h1) hN)
  have hNR : N0R ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max N0L N0R ≤ max (max N0L N0R) (max (v + max cL cR + 1) NQ) :=
      le_max_left _ _
    exact le_trans (le_max_right _ _) (le_trans (le_trans h2 h1) hN)
  have hNbig : v + max cL cR + 1 ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max (v + max cL cR + 1) NQ ≤
        max (max N0L N0R) (max (v + max cL cR + 1) NQ) := le_max_right _ _
    exact le_trans (le_max_left _ _) (le_trans (le_trans h2 h1) hN)
  have hNQle : NQ ≤ N := by
    have h1 : max (max N0L N0R) (max (v + max cL cR + 1) NQ) ≤ N0 := by
      simp only [N0]; exact le_max_right _ _
    have h2 : max (v + max cL cR + 1) NQ ≤
        max (max N0L N0R) (max (v + max cL cR + 1) NQ) := le_max_right _ _
    exact le_trans (le_max_right _ _) (le_trans (le_trans h2 h1) hN)
  have hNpos : 0 < N := by omega
  have hfN : v + max cL cR < f * N := by
    have hle : N ≤ f * N := by
      calc N = 1 * N := (one_mul N).symm
        _ ≤ f * N := Nat.mul_le_mul_right N hfpos
    omega
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  have hQcoeff : ∀ i row u, u ≤ v → IntegralAway (Fq := Fq) π ((Q i row).coeff u) := by
    intro i row u hu
    have hmemT : (Q i row).coeff u ∈ T := by
      refine Finset.mem_image.mpr ?_
      exact ⟨(i, row, (⟨u, Nat.lt_succ_of_le hu⟩ : Fin (v + 1))),
        Finset.mem_univ _, rfl⟩
    exact hNQ π hi (by rw [hd]; exact hNQle) _ hmemT
  have hLcoeff : ∀ i u, u ≤ v → IntegralAway (Fq := Fq) π ((L α i).coeff u) := by
    intro i u hu
    apply hLtr N hNL π hm hi hd α i u
    have hc_le : cL ≤ max cL cR := le_max_left _ _
    omega
  have hy : ∀ row t, t ≤ v → IntegralAway (Fq := Fq) π ((yv row).coeff t) := by
    intro row t ht
    have hcoeff : (yv row).coeff t =
        ∑ i : Fin s, (L α i * Q i row).coeff t := by
      have h := congrArg (fun a : SkewSeries C p => a.coeff t)
        (show yv row = (L * Q) α row from rfl)
      have hmul : ((L * Q) α row) = ∑ i : Fin s, L α i * Q i row := by
        rw [Matrix.mul_apply]
      rw [hmul] at h
      let cH : SkewSeries C p →+ C :=
        ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
      exact h.trans (map_sum cH _ Finset.univ)
    rw [hcoeff]
    refine (hI _).mp (Subring.sum_mem I fun i _ => ?_)
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem I fun x hx => ?_
    have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact I.mul_mem ((hI _).mpr (hLcoeff i x.1 (by omega)))
      (I.pow_mem ((hI _).mpr (hQcoeff i row x.2 (by omega))) _)
  have hz : ∀ col t, t ≤ v → IntegralAway (Fq := Fq) π ((zv col).coeff t) := by
    intro col t ht
    apply hRtr N hNR π hm hi hd col β t
    have hc_le : cR ≤ max cL cR := le_max_right _ _
    omega
  have hdiff := hNf0 N hNf π hm hi hd hy hz
  have htail := hNt0 N hNt π hm hi hd
  have hpole : IntegralAway (Fq := Fq) π
      (∑ row ∈ activeRows B N,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (Rmat (outputColumn B row) β)) := by
    have hmem : (∑ row ∈ activeRows B N,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (Rmat (outputColumn B row) β)) ∈ I := by
      have h1 : ((∑ row ∈ activeRows B N,
          yv row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              zv (outputColumn B row)).coeff (f * N + v)) ∈ I := (hI _).mpr htail
      have h2 : ((∑ row ∈ activeRows B N,
          yv row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              zv (outputColumn B row)).coeff (f * N + v) -
          ∑ row ∈ activeRows B N,
            poleSumRow (Fq := Fq) B C p f N row v (yv row)
              (zv (outputColumn B row))) ∈ I := (hI _).mpr hdiff
      have h3 := I.sub_mem h1 h2
      convert h3 using 1
      abel
    exact (hI _).mp hmem
  rw [← poleSum_eq_sepSum_active (Fq := Fq) B C p f N hf L Q Rmat α β v]
  exact hpole

end CarlitzAxSchanuel
