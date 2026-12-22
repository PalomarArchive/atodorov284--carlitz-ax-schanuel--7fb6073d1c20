module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Truncation
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TruncationIntegrality
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

/-!
# Matrix truncation identity for `blockOp`
-/

namespace CarlitzAxSchanuel

open Polynomial
open CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- For `M = P + Q · blockOp` and `M' = P + Q · blockOpTrunc`, the entries of
`M - M'` have no coefficients below `τ`-degree `f*N`. -/
theorem blockOp_add_mul_sub_trunc_coeff_zero (B : Blocks) (C : Type*)
    [Field C] [Algebra (RatFunc Fq) C]
    (p f N : ℕ) [Fact p.Prime] [CharP C p] (hf : Fintype.card Fq = p ^ f)
    {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (i : Fin s) (j : Fin B.totalInputs) (t : ℕ) (ht : t < f * N) :
    (((P + Q * blockOp (Fq := Fq) B C p) -
        (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j).coeff t = 0 := by
  classical
  have htor : ∀ u : ℕ, p ^ u < Fintype.card Fq ^ N ↔ u < f * N := by
    intro u
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
      rw [hf, ← pow_mul]
    rw [hqN, Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt]
  have hdiff : (P + Q * blockOp (Fq := Fq) B C p) -
      (P + Q * blockOpTrunc (Fq := Fq) B C p N) =
      Q * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
    have hL : P i j + (∑ ν : Fin B.totalOutputs, Q i ν * blockOp (Fq := Fq) B C p ν j) -
        (P i j + (∑ ν : Fin B.totalOutputs,
          Q i ν * blockOpTrunc (Fq := Fq) B C p N ν j)) =
        (∑ ν : Fin B.totalOutputs, Q i ν * blockOp (Fq := Fq) B C p ν j) -
          (∑ ν : Fin B.totalOutputs,
            Q i ν * blockOpTrunc (Fq := Fq) B C p N ν j) := by abel
    rw [hL, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact (mul_sub (Q i ν) (blockOp (Fq := Fq) B C p ν j)
      (blockOpTrunc (Fq := Fq) B C p N ν j)).symm
  rw [hdiff, Matrix.mul_apply]
  have hsum : ((∑ ν : Fin B.totalOutputs,
        Q i ν * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N) ν j)).coeff t =
      ∑ ν : Fin B.totalOutputs,
        (Q i ν * (blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N) ν j).coeff t := by
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH _ Finset.univ
  rw [hsum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [SkewSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hzero : ((blockOp (Fq := Fq) B C p - blockOpTrunc (Fq := Fq) B C p N) ν j).coeff x.2 = 0 := by
    apply blockOp_sub_blockOpTrunc_coeff_zero (Fq := Fq) B C p N ν j x.2
    exact (htor x.2).mpr (by omega)
  rw [hzero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

/-- Matrix truncation identity for `blockOp`: if `x M = 0` and `M z = 0` for
`M = P + Q · blockOp`, and `x', z'` agree with `x, z` below `τ`-degree `A`, then the mixed
truncation sum vanishes below `min (A + f*N) (2*A)`. -/
theorem trunc_identity_blockOp (B : Blocks) (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C] (p f N A : ℕ) [Fact p.Prime] [CharP C p]
    (hf : Fintype.card Fq = p ^ f) {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (x x' : Fin s → SkewSeries C p)
    (z z' : Fin B.totalInputs → SkewSeries C p)
    (hx : ∀ j, ∑ i, x i * (P + Q * blockOp (Fq := Fq) B C p) i j = 0)
    (hz : ∀ i, ∑ j, (P + Q * blockOp (Fq := Fq) B C p) i j * z j = 0)
    (hxx : ∀ i, ∀ t < A, (x i - x' i).coeff t = 0)
    (hzz : ∀ j, ∀ t < A, (z j - z' j).coeff t = 0) :
    ∀ t < min (A + f * N) (2 * A),
      (∑ i : Fin s, ∑ j : Fin B.totalInputs,
        (x i * ((P + Q * blockOp (Fq := Fq) B C p) i j -
            (P + Q * blockOpTrunc (Fq := Fq) B C p N) i j) * z j +
          x' i * (P + Q * blockOpTrunc (Fq := Fq) B C p N) i j * z' j)).coeff t = 0 := by
  classical
  let M : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p) :=
    P + Q * blockOp (Fq := Fq) B C p
  let M' : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p) :=
    P + Q * blockOpTrunc (Fq := Fq) B C p N
  have hMM : ∀ i j, ∀ t < f * N, (M i j - M' i j).coeff t = 0 := by
    intro i j t ht
    exact blockOp_add_mul_sub_trunc_coeff_zero (Fq := Fq) B C p f N hf P Q i j t ht
  have htr := trunc_identity (K := C) (p := p) M M' x x' z z'
    (by simpa [M] using hx) (by simpa [M] using hz) A (f * N) hxx hzz hMM
  simpa [M, M'] using htr

/-- The truncated block operator has no coefficients at `τ`-degree `f*N` or above. -/
lemma blockOpTrunc_coeff_eq_zero_of_ge (B : Blocks) (C : Type*)
    [Field C] [Algebra (RatFunc Fq) C]
    (p f N : ℕ) [Fact p.Prime] (hf : Fintype.card Fq = p ^ f)
    (row : Fin B.totalOutputs) (col : Fin B.totalInputs) (t : ℕ)
    (ht : f * N ≤ t) :
    ((blockOpTrunc (Fq := Fq) B C p N) row col).coeff t = 0 := by
  classical
  have htor : ∀ u : ℕ, p ^ u < Fintype.card Fq ^ N ↔ u < f * N := by
    intro u
    have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by
      rw [hf, ← pow_mul]
    rw [hqN, Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt]
  unfold blockOpTrunc
  simp only [Matrix.of_apply]
  split_ifs with hcol
  · change (if p ^ t < Fintype.card Fq ^ N then
        (expRankOp (Fq := Fq) C p (B.rank ((B.outputEquiv).symm row).1)
          ((B.outputEquiv).symm row).2.1).coeff t else 0) = 0
    rw [if_neg (fun h => (not_lt_of_ge ht) ((htor t).mp h))]
  · rfl

/-- Coefficient of the mixed truncation sum `x (M − M') z` at `τ`-degree
`f*N + v` is integral away from every degree-`N` prime `π`, for `N` large. Here
`M = P + Q·blockOp`, `M' = P + Q·blockOpTrunc`, `x` is row `α` of `L` and `z` is column `β`
of `R`; the truncation identity relates the mixed sum to `x' M' z'`, whose coefficients
are integral away by and the algebraic-coefficient integrality of `P`, `Q`. -/
theorem integralAway_pairTruncation_block (B : Blocks) (C : Type*)
    [Field C] [Algebra (RatFunc Fq) C]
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
        ((∑ i : Fin s, ∑ j : Fin B.totalInputs,
          (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
            (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β)).coeff (f * N + v)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · exfalso
      rw [h0, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact hpos
  obtain ⟨cL, N0L, hLtr⟩ := hLI
  obtain ⟨cR, N0R, hRtr⟩ := hRI
  choose dP hdP using fun ij : Fin s × Fin B.totalInputs => hP ij.1 ij.2
  choose dQ hdQ using fun ij : Fin s × Fin B.totalOutputs => hQ ij.1 ij.2
  let DP := (Finset.univ : Finset (Fin s × Fin B.totalInputs)).sup dP
  let DQ := (Finset.univ : Finset (Fin s × Fin B.totalOutputs)).sup dQ
  have hP_ev : ∀ idx : (Fin s × Fin B.totalInputs) × Fin DP,
      ∃ N : ℕ, ∀ π : Fq[X], Irreducible π → N ≤ π.natDegree →
        IntegralAway π ((P idx.1.1 idx.1.2).coeff (idx.2 : ℕ)) :=
    fun idx => eventually_integralAway (Fq := Fq) _
      (hPa idx.1.1 idx.1.2 (idx.2 : ℕ))
  choose NP hNP using hP_ev
  have hQ_ev : ∀ idx : (Fin s × Fin B.totalOutputs) × Fin DQ,
      ∃ N : ℕ, ∀ π : Fq[X], Irreducible π → N ≤ π.natDegree →
        IntegralAway π ((Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ)) :=
    fun idx => eventually_integralAway (Fq := Fq) _
      (hQa idx.1.1 idx.1.2 (idx.2 : ℕ))
  choose NQ hNQ using hQ_ev
  let NPmax := (Finset.univ : Finset ((Fin s × Fin B.totalInputs) × Fin DP)).sup NP
  let NQmax := (Finset.univ : Finset ((Fin s × Fin B.totalOutputs) × Fin DQ)).sup NQ
  let cbig := max cL cR
  let N0 := max (max N0L N0R) (max (max NPmax NQmax) (v + 2 * cbig + 3))
  refine ⟨N0, fun N hN π hm hi hd => ?_⟩
  have hNL : N0L ≤ N := by
    have h1 : N0L ≤ max N0L N0R := le_max_left _ _
    have h2 : max N0L N0R ≤ N0 := le_max_left _ _
    exact le_trans (le_trans h1 h2) hN
  have hNR : N0R ≤ N := by
    have h1 : N0R ≤ max N0L N0R := le_max_right _ _
    have h2 : max N0L N0R ≤ N0 := le_max_left _ _
    exact le_trans (le_trans h1 h2) hN
  have hNPmax : NPmax ≤ N := by
    have h1 : NPmax ≤ max NPmax NQmax := le_max_left _ _
    have h2 : max NPmax NQmax ≤ max (max NPmax NQmax) (v + 2 * cbig + 3) :=
      le_max_left _ _
    have h3 : max (max NPmax NQmax) (v + 2 * cbig + 3) ≤ N0 := le_max_right _ _
    exact le_trans (le_trans h1 (le_trans h2 h3)) hN
  have hNQmax : NQmax ≤ N := by
    have h1 : NQmax ≤ max NPmax NQmax := le_max_right _ _
    have h2 : max NPmax NQmax ≤ max (max NPmax NQmax) (v + 2 * cbig + 3) :=
      le_max_left _ _
    have h3 : max (max NPmax NQmax) (v + 2 * cbig + 3) ≤ N0 := le_max_right _ _
    exact le_trans (le_trans h1 (le_trans h2 h3)) hN
  have hNbig : v + 2 * cbig + 3 ≤ N := by
    have h1 : v + 2 * cbig + 3 ≤ max (max NPmax NQmax) (v + 2 * cbig + 3) :=
      le_max_right _ _
    have h2 : max (max NPmax NQmax) (v + 2 * cbig + 3) ≤ N0 := le_max_right _ _
    exact le_trans (le_trans h1 h2) hN
  have hfN_le : N ≤ f * N := by
    have h1 : 1 ≤ f := hfpos
    simpa using Nat.mul_le_mul_right N h1
  have hfNbig : v + 2 * cbig + 2 < f * N := by omega
  have hcL_le : cL ≤ cbig := le_max_left _ _
  have hcR_le : cR ≤ cbig := le_max_right _ _
  let A := f * N - cbig - 1
  have hA_def : A = f * N - cbig - 1 := rfl
  have hvA : v < A := by
    have : cbig < f * N := by omega
    omega
  have ht0lt : f * N + v < min (A + f * N) (2 * A) := by
    have hA_pos : cbig + 1 < f * N := by omega
    omega
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
  have hPint_all : ∀ i j t, IntegralAway π ((P i j).coeff t) := by
    intro i j t
    by_cases ht : t < DP
    · have hle : NP ((i, j), (⟨t, ht⟩ : Fin DP)) ≤ π.natDegree := by
        rw [hd]
        exact le_trans (Finset.le_sup (f := NP)
          (Finset.mem_univ ((i, j), (⟨t, ht⟩ : Fin DP)))) hNPmax
      exact hNP ((i, j), (⟨t, ht⟩ : Fin DP)) π hi hle
    · have hz : (P i j).coeff t = 0 :=
        hdP (i, j) t (le_trans (Finset.le_sup (f := dP) (Finset.mem_univ (i, j)))
          (le_of_not_gt ht))
      rw [hz]
      exact integralAway_zero hi
  have hQint_all : ∀ i j t, IntegralAway π ((Q i j).coeff t) := by
    intro i j t
    by_cases ht : t < DQ
    · have hle : NQ ((i, j), (⟨t, ht⟩ : Fin DQ)) ≤ π.natDegree := by
        rw [hd]
        exact le_trans (Finset.le_sup (f := NQ)
          (Finset.mem_univ ((i, j), (⟨t, ht⟩ : Fin DQ)))) hNQmax
      exact hNQ ((i, j), (⟨t, ht⟩ : Fin DQ)) π hi hle
    · have hz : (Q i j).coeff t = 0 :=
        hdQ (i, j) t (le_trans (Finset.le_sup (f := dQ) (Finset.mem_univ (i, j)))
          (le_of_not_gt ht))
      rw [hz]
      exact integralAway_zero hi
  have hP_I : ∀ i j t, (P i j).coeff t ∈ I := fun i j t => (hI _).mpr (hPint_all i j t)
  have hQ_I : ∀ i j t, (Q i j).coeff t ∈ I := fun i j t => (hI _).mpr (hQint_all i j t)
  have coeff_mul_I : ∀ (a b : SkewSeries C p) (t : ℕ),
      (∀ u ≤ t, a.coeff u ∈ I) → (∀ u ≤ t, b.coeff u ∈ I) →
      (a * b).coeff t ∈ I := by
    intro a b t ha hb
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem I fun x hx => ?_
    have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact I.mul_mem (ha x.1 (by omega)) (I.pow_mem (hb x.2 (by omega)) _)
  have coeff_sum_fin : ∀ {ι : Type} (G : Finset ι) (g : ι → SkewSeries C p) (t : ℕ),
      (∑ a ∈ G, g a).coeff t = ∑ a ∈ G, (g a).coeff t := by
    intro ι G g t
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH g G
  have htorN : ∀ t : ℕ, p ^ t < Fintype.card Fq ^ N ↔ t < f * N := by
    intro t
    have hq : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, pow_mul]
    rw [hq, Nat.pow_lt_pow_iff_right (by omega : 1 < p)]
  let M : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p) :=
    P + Q * blockOp (Fq := Fq) B C p
  let M' : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries C p) :=
    P + Q * blockOpTrunc (Fq := Fq) B C p N
  let x : Fin s → SkewSeries C p := fun i => L α i
  let z : Fin B.totalInputs → SkewSeries C p := fun j => R j β
  let tr : SkewSeries C p → SkewSeries C p := fun a =>
    ⟨fun t => if t < A then a.coeff t else 0⟩
  let x' : Fin s → SkewSeries C p := fun i => tr (x i)
  let z' : Fin B.totalInputs → SkewSeries C p := fun j => tr (z j)
  have hx0 : ∀ j : Fin B.totalInputs, ∑ i : Fin s, x i * M i j = 0 := by
    intro j
    have h := congrFun (congrFun hL α) j
    simpa [x, M, Matrix.mul_apply] using h
  have hz0 : ∀ i : Fin s, ∑ j : Fin B.totalInputs, M i j * z j = 0 := by
    intro i
    have h := congrFun (congrFun hR i) β
    simpa [z, M, Matrix.mul_apply] using h
  have hxx : ∀ i : Fin s, ∀ t < A, (x i - x' i).coeff t = 0 := by
    intro i t ht
    simp [x', tr, ht]
  have hzz : ∀ j : Fin B.totalInputs, ∀ t < A, (z j - z' j).coeff t = 0 := by
    intro j t ht
    simp [z', tr, ht]
  have htrunc := trunc_identity_blockOp (Fq := Fq) B C p f N A hf P Q x x' z z'
    (by simpa [M] using hx0) (by simpa [M] using hz0) hxx hzz
  have hx'_I : ∀ i : Fin s, ∀ t ≤ f * N + v, (x' i).coeff t ∈ I := by
    intro i t ht
    simp only [x', tr]
    by_cases htA : t < A
    · simp only [if_pos htA]
      apply (hI _).mpr
      exact hLtr N hNL π hm hi hd α i t (by omega)
    · simp only [if_neg htA]
      exact I.zero_mem
  have hz'_I : ∀ j : Fin B.totalInputs, ∀ t ≤ f * N + v, (z' j).coeff t ∈ I := by
    intro j t ht
    simp only [z', tr]
    by_cases htA : t < A
    · simp only [if_pos htA]
      apply (hI _).mpr
      exact hRtr N hNR π hm hi hd j β t (by omega)
    · simp only [if_neg htA]
      exact I.zero_mem
  have hEN_I : ∀ row col t, ((blockOpTrunc (Fq := Fq) B C p N) row col).coeff t ∈ I := by
    intro row col t
    by_cases ht : t < f * N
    · apply (hI _).mpr
      exact integralAway_coeff_blockOpTrunc (Fq := Fq) B C p f N hf hm hi hd row col t ht
    · rw [blockOpTrunc_coeff_eq_zero_of_ge (Fq := Fq) B C p f N hf row col t
        (le_of_not_gt ht)]
      exact I.zero_mem
  have hQEN_I : ∀ i j t, ((Q * blockOpTrunc (Fq := Fq) B C p N) i j).coeff t ∈ I := by
    intro i j t
    have hsum : ((Q * blockOpTrunc (Fq := Fq) B C p N) i j).coeff t =
        ∑ ν : Fin B.totalOutputs, (Q i ν * (blockOpTrunc (Fq := Fq) B C p N) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (blockOpTrunc (Fq := Fq) B C p N) ν j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem I fun ν _ => ?_
    exact coeff_mul_I (Q i ν) ((blockOpTrunc (Fq := Fq) B C p N) ν j) t
      (fun u _ => hQ_I i ν u) (fun u _ => hEN_I ν j u)
  have hM'_I : ∀ i j t, (M' i j).coeff t ∈ I := by
    intro i j t
    have h : (M' i j).coeff t =
        (P i j).coeff t + ((Q * blockOpTrunc (Fq := Fq) B C p N) i j).coeff t := rfl
    rw [h]
    exact I.add_mem (hP_I i j t) (hQEN_I i j t)
  have htriple_I : ∀ {a b c : SkewSeries C p} {t : ℕ},
      (∀ u ≤ t, a.coeff u ∈ I) → (∀ u ≤ t, b.coeff u ∈ I) →
      (∀ u ≤ t, c.coeff u ∈ I) → (a * b * c).coeff t ∈ I := by
    intro a b c t ha hb hc
    have hab : ∀ u ≤ t, (a * b).coeff u ∈ I := fun u hu =>
      coeff_mul_I a b u (fun v hv => ha v (by omega)) (fun v hv => hb v (by omega))
    exact coeff_mul_I (a * b) c t hab hc
  let S1 := ∑ i : Fin s, ∑ j : Fin B.totalInputs, x i * (M i j - M' i j) * z j
  let S2 := ∑ i : Fin s, ∑ j : Fin B.totalInputs, x' i * M' i j * z' j
  have hS2I : (S2).coeff (f * N + v) ∈ I := by
    simp only [S2]
    rw [coeff_sum_fin Finset.univ _ (f * N + v)]
    refine Subring.sum_mem I fun i _ => ?_
    rw [coeff_sum_fin Finset.univ _ (f * N + v)]
    refine Subring.sum_mem I fun j _ => ?_
    exact htriple_I (fun u hu => hx'_I i u hu) (fun u _ => hM'_I i j u)
      (fun u hu => hz'_I j u hu)
  have hsplit : (∑ i : Fin s, ∑ j : Fin B.totalInputs,
      (x i * (M i j - M' i j) * z j + x' i * M' i j * z' j)) = S1 + S2 := by
    simp only [S1, S2, Finset.sum_add_distrib]
  have h0 := htrunc (f * N + v) ht0lt
  rw [hsplit, SkewSeries.coeff_add] at h0
  have hS1I : (S1).coeff (f * N + v) ∈ I := by
    have hneg : - (S2).coeff (f * N + v) ∈ I := I.neg_mem hS2I
    have hEq : (S1).coeff (f * N + v) = - (S2).coeff (f * N + v) := by
      have h := congrArg (fun t : C => t - (S2).coeff (f * N + v)) h0
      simpa using h
    rwa [hEq]
  exact (hI _).mp (by
    simpa [S1, x, z, M, M', Matrix.sub_apply] using hS1I)

end CarlitzAxSchanuel
