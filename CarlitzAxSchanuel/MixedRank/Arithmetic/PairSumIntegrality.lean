module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.TailIntegralityBlock
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TruncationIdentity

@[expose] public section

set_option warningAsError false

/-!
# Pair-sum integrality for `blockOp`

Assembles (integrality of the mixed truncation sum) and (tail expansion
integrality) to show that the pole-expanded sum for the Schur coefficient of
`L Q (blockOp − blockOpTrunc) R` is integral away from degree-`N` primes.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Pair-sum integrality. For `M = P + Q·blockOp` with `Q` polynomial algebraic,
kernel matrices `L, R` with truncated integrality, and all block ranks dividing `N`, the
coefficient at `τ^(f*N + v)` of the pole-expanded sum for `L Q (blockOp − blockOpTrunc) R`
is integral away from every degree-`N` prime `π` for all sufficiently large `N`. -/
theorem integralAway_poleSum_of_truncIntegral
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
    (R : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B C p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B C p) * R = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f R)
    (α : Fin s) (β : Fin B.totalInputs) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      (∀ i : Fin B.num, B.rank i ∣ N) →
      IntegralAway (Fq := Fq) π
        (∑ row : Fin B.totalOutputs,
          poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
            (R (outputColumn B row) β)) := by
  classical
  let yv : Fin B.totalOutputs → SkewSeries C p := fun row => (L * Q) α row
  let zv : Fin B.totalInputs → SkewSeries C p := fun col => R col β
  obtain ⟨Nf0, hNf0⟩ := integralAway_tail_expansion_block (Fq := Fq) B C p f hf yv zv v
  obtain ⟨Ng0, hNg0⟩ := integralAway_pairTruncation_block (Fq := Fq) B C p f hf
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
  let N0 := max (max Nf0 Ng0) (max (max N0L N0R) (max (v + max cL cR + 1) NQ))
  refine ⟨N0, fun N hN π hm hi hd hdvd => ?_⟩
  have hNf : Nf0 ≤ N := by
    have h1 : max Nf0 Ng0 ≤ N0 := by simp only [N0]; exact le_max_left _ _
    have h2 : Nf0 ≤ max Nf0 Ng0 := le_max_left _ _
    exact le_trans h2 (le_trans h1 hN)
  have hNg : Ng0 ≤ N := by
    have h1 : max Nf0 Ng0 ≤ N0 := by simp only [N0]; exact le_max_left _ _
    have h2 : Ng0 ≤ max Nf0 Ng0 := le_max_right _ _
    exact le_trans h2 (le_trans h1 hN)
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
  have hTail : IntegralAway (Fq := Fq) π
      (((∑ row : Fin B.totalOutputs,
          yv row * (blockOp (Fq := Fq) B C p -
            blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
              zv (outputColumn B row)).coeff (f * N + v))) := by
    obtain ⟨I1, hI1⟩ := exists_integralAwaySubring (Fq := Fq) (K := C) π hi
    -- Extract the tail integrality from the mixed sum via the series identity below.
    have hNgv := hNg0 N hNg π hm hi hd
    have hTailEq : (∑ row : Fin B.totalOutputs,
        yv row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            zv (outputColumn B row)) =
        ∑ i : Fin s, ∑ j : Fin B.totalInputs,
          (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
            (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β) := by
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
        congr 1
        simp only [Matrix.mul_assoc]
      have hTailSparse : (∑ row : Fin B.totalOutputs,
            yv row * D row (outputColumn B row) * zv (outputColumn B row)) =
          ((L * Q) * D * R) α β := by
        have hRHS : ((L * Q) * D * R) α β =
            ∑ col : Fin B.totalInputs, ∑ row : Fin B.totalOutputs,
              (L * Q) α row * D row col * R col β := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
        simp only [yv, zv]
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
      calc (∑ row : Fin B.totalOutputs,
            yv row * D row (outputColumn B row) * zv (outputColumn B row))
          = ((L * Q) * D * R) α β := hTailSparse
        _ = (∑ i : Fin s, ∑ j : Fin B.totalInputs,
              (L α i) * ((P + Q * blockOp (Fq := Fq) B C p) -
                (P + Q * blockOpTrunc (Fq := Fq) B C p N)) i j * (R j β)) :=
              hS1.symm
    rw [hTailEq]
    exact hNgv
  have hDiff := hNf0 N hNf π hm hi hd hdvd hy hz
  have hTailEqCoeff : (∑ row : Fin B.totalOutputs,
        yv row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            zv (outputColumn B row)).coeff (f * N + v) =
      (∑ row : Fin B.totalOutputs,
        (L * Q) α row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            R (outputColumn B row) β).coeff (f * N + v) := by
    rfl
  have hTailI : (∑ row : Fin B.totalOutputs,
      (L * Q) α row * (blockOp (Fq := Fq) B C p -
        blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
          R (outputColumn B row) β).coeff (f * N + v) ∈ I := by
    rw [← hTailEqCoeff]
    exact (hI _).mpr hTail
  have hDiffI : ((∑ row : Fin B.totalOutputs,
        (L * Q) α row * (blockOp (Fq := Fq) B C p -
          blockOpTrunc (Fq := Fq) B C p N) row (outputColumn B row) *
            R (outputColumn B row) β).coeff (f * N + v) -
      ∑ row : Fin B.totalOutputs,
        poleSumRow (Fq := Fq) B C p f N row v ((L * Q) α row)
          (R (outputColumn B row) β)) ∈ I := by
    apply (hI _).mpr
    have h := hDiff
    rwa [← hTailEqCoeff] at h
  have hfinal := I.sub_mem hTailI hDiffI
  exact (hI _).mp (by
    convert hfinal using 1
    abel)

end CarlitzAxSchanuel
