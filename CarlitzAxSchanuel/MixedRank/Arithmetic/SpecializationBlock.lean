module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Specialization
public import CarlitzAxSchanuel.MixedRank.Arithmetic.TruncationIntegrality
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Generic specialization for kernel matrices

This file audits the ingredients and isolates the generic statement of
`mapped_kernel_truncIntegral` for an arbitrary operator matrix `F`.  The hypotheses are
explicit coefficient-map conditions; for `F = blockOp` they are supplied by (`mapCoeff_blockOp`) and (`integralAway_coeff_blockOpTrunc`).
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Apply a total function `φ` to every coefficient of a skew-series matrix. -/
noncomputable def mapSeriesMatrix {K : Type*} [CommRing K] {p : ℕ} (φ : K → K) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) :
    Matrix (Fin a) (Fin b) (SkewSeries K p) :=
  Matrix.of fun i j => (⟨fun t => φ ((X i j).coeff t)⟩ : SkewSeries K p)

/-- For an arbitrary operator matrix `F: m × n` in place of
`carlitzMatrix`, a specialization `ψ: R →+* K` fixing the coefficients of `F` and `k` maps
kernel matrices of `P + Q F` to kernel matrices of `ψ(P) + ψ(Q) F` and preserves truncated
integrality. -/
theorem mapped_kernel_truncIntegral_general {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq)
    (f : ℕ) (hf : Fintype.card Fq = p ^ f) {s m n : ℕ}
    (F : Matrix (Fin m) (Fin n) (SkewSeries K p))
    (P : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (Q : Matrix (Fin s) (Fin m) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R' : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (hL : L * (P + Q * F) = 0) (hR : (P + Q * F) * R' = 0)
    (hLc : CoeffControlled (Fq := Fq) (P + Q * F) L)
    (hRc : CoeffControlled (Fq := Fq) (P + Q * F) R')
    (R : Subring K) (hRroot : ∀ x : K, x ^ p ∈ R → x ∈ R) (ψ : R →+* K)
    (hk : ∀ c : RatFunc Fq, ∃ h : algebraMap (RatFunc Fq) K c ∈ R, ψ ⟨_, h⟩ = algebraMap (RatFunc Fq) K c)
    (halg : ∀ x : R, IsAlgebraic (RatFunc Fq) (ψ x))
    (hFcoef : ∀ i j t, (F i j).coeff t ∈ R)
    (hFfix : ∀ i j t (h : (F i j).coeff t ∈ R), ψ ⟨_, h⟩ = (F i j).coeff t)
    (hPcoef : ∀ i j t, (P i j).coeff t ∈ R) (hQcoef : ∀ i j t, (Q i j).coeff t ∈ R)
    (hcoefL : ∀ i j t, (L i j).coeff t ∈ R) (hcoefR : ∀ i j t, (R' i j).coeff t ∈ R)
    (hS : ∀ x : K, (∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = ((P + Q * F) i j).coeff t}) → x ∈ R)
    (hFint : ∃ c N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t, t + c < f * N → IntegralAway π ((F i j).coeff t))
    (φ : K → K) (hφ : ∀ x : R, φ x = ψ x) :
    mapSeriesMatrix φ L * (mapSeriesMatrix φ P + mapSeriesMatrix φ Q * F) = 0 ∧
      (mapSeriesMatrix φ P + mapSeriesMatrix φ Q * F) * mapSeriesMatrix φ R' = 0 ∧
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix φ L) ∧
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix φ R') := by
  classical
  let mp := fun {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) =>
    mapSeriesMatrix (p := p) φ X
  have hφ_zero : φ 0 = 0 := by
    have h : φ ((0 : R) : K) = ψ (0 : R) := hφ 0
    rw [map_zero] at h
    simpa using h
  have hφ_add : ∀ {x y : K}, x ∈ R → y ∈ R → φ (x + y) = φ x + φ y := by
    intro x y hx hy
    have e : (⟨x + y, R.add_mem hx hy⟩ : R) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
    rw [hφ ⟨x + y, R.add_mem hx hy⟩, e, map_add, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
  have hφ_mul : ∀ {x y : K}, x ∈ R → y ∈ R → φ (x * y) = φ x * φ y := by
    intro x y hx hy
    have e : (⟨x * y, R.mul_mem hx hy⟩ : R) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
    rw [hφ ⟨x * y, R.mul_mem hx hy⟩, e, map_mul, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
  have hφ_pow : ∀ {x : K} (hx : x ∈ R) (n : ℕ), φ (x ^ n) = φ x ^ n := by
    intro x hx n
    have e : (⟨x ^ n, R.pow_mem hx n⟩ : R) = ⟨x, hx⟩ ^ n := Subtype.ext rfl
    rw [hφ ⟨x ^ n, R.pow_mem hx n⟩, e, map_pow, ← hφ ⟨x, hx⟩]
  have hφ_sum : ∀ {α : Type} (G : Finset α) (g : α → K), (∀ a ∈ G, g a ∈ R) →
      φ (∑ a ∈ G, g a) = ∑ a ∈ G, φ (g a) := by
    intro α G g hg
    induction G using Finset.induction_on with
    | empty => simp [hφ_zero]
    | insert a s ha ih =>
      have hsum : (∑ b ∈ s, g b) ∈ R :=
        Subring.sum_mem R fun b hb => hg b (Finset.mem_insert_of_mem hb)
      rw [Finset.sum_insert ha, hφ_add (hg a (Finset.mem_insert_self a s)) hsum,
        Finset.sum_insert ha, ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
  have hmpF : mp F = F := by
    apply Matrix.ext
    intro i j
    apply SkewSeries.coeff_injective
    funext t
    change φ ((F i j).coeff t) = (F i j).coeff t
    rw [hφ ⟨_, hFcoef i j t⟩]
    exact hFfix i j t (hFcoef i j t)
  have hQFcoef : ∀ i j t, ((Q * F) i j).coeff t ∈ R := by
    intro i j t
    have hsum : ((Q * F) i j).coeff t =
        ∑ ν : Fin m, (Q i ν * F ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * F ν j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem R fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem R fun x _ => ?_
    exact R.mul_mem (hQcoef i ν x.1) (R.pow_mem (hFcoef ν j x.2) _)
  have hMcoef : ∀ i j t, ((P + Q * F) i j).coeff t ∈ R := by
    intro i j t
    have h : ((P + Q * F) i j).coeff t =
        (P i j).coeff t + ((Q * F) i j).coeff t := rfl
    rw [h]
    exact R.add_mem (hPcoef i j t) (hQFcoef i j t)
  have hmp_add : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) (SkewSeries K p)),
      (∀ i j t, (X i j).coeff t ∈ R) → (∀ i j t, (Y i j).coeff t ∈ R) →
      mp (X + Y) = mp X + mp Y := by
    intro a b X Y hX hY
    apply Matrix.ext
    intro i j
    apply SkewSeries.coeff_injective
    funext t
    change φ (((X + Y) i j).coeff t) = φ ((X i j).coeff t) + φ ((Y i j).coeff t)
    have h : ((X + Y) i j).coeff t = (X i j).coeff t + (Y i j).coeff t := rfl
    rw [h]
    exact hφ_add (hX i j t) (hY i j t)
  have hmp_mul : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
      (Y : Matrix (Fin b) (Fin c) (SkewSeries K p)),
      (∀ i j t, (X i j).coeff t ∈ R) → (∀ i j t, (Y i j).coeff t ∈ R) →
      mp (X * Y) = mp X * mp Y := by
    intro a b c X Y hX hY
    exact map_mul_of_subring R ψ φ hφ X Y hX hY
  have hmp0 : ∀ {a b : ℕ},
      mp (0 : Matrix (Fin a) (Fin b) (SkewSeries K p)) = 0 := by
    intro a b
    apply Matrix.ext
    intro i j
    apply SkewSeries.coeff_injective
    funext t
    change φ (((0 : Matrix (Fin a) (Fin b) (SkewSeries K p)) i j).coeff t) = 0
    simp only [Matrix.zero_apply, SkewSeries.coeff_zero]
    exact hφ_zero
  have hmpM : mp (P + Q * F) = mp P + mp Q * F := by
    rw [hmp_add P (Q * F) hPcoef hQFcoef]
    rw [hmp_mul Q F hQcoef hFcoef]
    rw [hmpF]
  have hkerL : mp L * (mp P + mp Q * F) = 0 := by
    rw [← hmpM, ← hmp_mul L (P + Q * F) hcoefL hMcoef]
    rw [hL]
    exact hmp0
  have hkerR : (mp P + mp Q * F) * mp R' = 0 := by
    rw [← hmpM, ← hmp_mul (P + Q * F) R' hMcoef hcoefR]
    rw [hR]
    exact hmp0
  have hMformula : ∀ i j t,
      ((P + Q * F) i j).coeff t =
        (P i j).coeff t + ∑ ν : Fin m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * (F ν j).coeff x.2 ^ (p ^ x.1) := by
    intro i j t
    have h1 : ((P + Q * F) i j).coeff t =
        (P i j).coeff t + ((Q * F) i j).coeff t := rfl
    rw [h1]
    congr 1
    have hsum : ((Q * F) i j).coeff t =
        ∑ ν : Fin m, (Q i ν * F ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * F ν j) Finset.univ
    rw [hsum]
    refine Finset.sum_congr rfl fun ν _ => SkewSeries.coeff_mul _ _ _
  have hMint : ∃ c N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t (h : ((P + Q * F) i j).coeff t ∈ R),
        t + c < f * N → IntegralAway π (ψ ⟨_, h⟩) := by
    classical
    choose dP hdP using fun ij : Fin s × Fin n => hP ij.1 ij.2
    choose dQ hdQ using fun ij : Fin s × Fin m => hQ ij.1 ij.2
    let DP := (Finset.univ : Finset (Fin s × Fin n)).sup dP
    let DQ := (Finset.univ : Finset (Fin s × Fin m)).sup dQ
    have hPzero : ∀ i j t, DP ≤ t → (P i j).coeff t = 0 := by
      intro i j t ht
      exact hdP (i, j) t (le_trans (Finset.le_sup (f := dP) (Finset.mem_univ (i, j))) ht)
    have hQzero : ∀ i j t, DQ ≤ t → (Q i j).coeff t = 0 := by
      intro i j t ht
      exact hdQ (i, j) t (le_trans (Finset.le_sup (f := dQ) (Finset.mem_univ (i, j))) ht)
    have halg_phi : ∀ {x : K}, x ∈ R → IsAlgebraic (RatFunc Fq) (φ x) := by
      intro x hx
      rw [hφ ⟨x, hx⟩]
      exact halg ⟨x, hx⟩
    have hP_ev : ∀ idx : (Fin s × Fin n) × Fin DP, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((P idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_phi (hPcoef idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NP hNP using hP_ev
    have hQ_ev : ∀ idx : (Fin s × Fin m) × Fin DQ, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_phi (hQcoef idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NQ hNQ using hQ_ev
    let NPmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DP)).sup NP
    let NQmax := (Finset.univ : Finset ((Fin s × Fin m) × Fin DQ)).sup NQ
    obtain ⟨cF, N0F, hFint'⟩ := hFint
    refine ⟨max 1 cF, max (max NPmax NQmax) N0F, ?_⟩
    intro N hN π hm hi hdeg i j t h ht
    have hN_P : NPmax ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
    have hN_Q : NQmax ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
    have hPint : IntegralAway π (φ ((P i j).coeff t)) := by
      by_cases htP : t < DP
      · have hle : NP ((i, j), (⟨t, htP⟩ : Fin DP)) ≤ π.natDegree := by
          rw [hdeg]
          exact le_trans (Finset.le_sup (f := NP)
            (Finset.mem_univ ((i, j), (⟨t, htP⟩ : Fin DP)))) hN_P
        exact hNP ((i, j), (⟨t, htP⟩ : Fin DP)) π hi hle
      · have hz : (P i j).coeff t = 0 := hPzero i j t (le_of_not_gt htP)
        rw [hz, hφ_zero]
        exact integralAway_zero hi
    have hQint : ∀ (i : Fin s) (ν : Fin m) (a : ℕ), a ≤ t →
        IntegralAway π (φ ((Q i ν).coeff a)) := by
      intro i ν a ha
      by_cases haQ : a < DQ
      · have hle : NQ ((i, ν), (⟨a, haQ⟩ : Fin DQ)) ≤ π.natDegree := by
          rw [hdeg]
          exact le_trans (Finset.le_sup (f := NQ)
            (Finset.mem_univ ((i, ν), (⟨a, haQ⟩ : Fin DQ)))) hN_Q
        exact hNQ ((i, ν), (⟨a, haQ⟩ : Fin DQ)) π hi hle
      · have hz : (Q i ν).coeff a = 0 := hQzero i ν a (le_of_not_gt haQ)
        rw [hz, hφ_zero]
        exact integralAway_zero hi
    have hFint_term : ∀ (ν : Fin m) (j : Fin n) (a : ℕ), a ≤ t →
        IntegralAway π (φ ((F ν j).coeff a)) := by
      intro ν j a ha
      rw [hφ ⟨_, hFcoef ν j a⟩, hFfix ν j a (hFcoef ν j a)]
      have hN0 : N0F ≤ N := le_trans (le_max_right _ _) hN
      have hcF : cF ≤ max 1 cF := le_max_right _ _
      have h1 : a + cF ≤ t + max 1 cF := Nat.add_le_add ha hcF
      have ht' : a + cF < f * N := by omega
      exact hFint' N hN0 π hm hi hdeg ν j a ht'
    rw [show ψ ⟨((P + Q * F) i j).coeff t, h⟩ =
        φ (((P + Q * F) i j).coeff t) from
      (hφ ⟨((P + Q * F) i j).coeff t, h⟩).symm]
    rw [hMformula i j t]
    have htermR : ∀ (ν : Fin m) (x : ℕ × ℕ),
        (Q i ν).coeff x.1 * (F ν j).coeff x.2 ^ (p ^ x.1) ∈ R :=
      fun ν x => R.mul_mem (hQcoef i ν x.1) (R.pow_mem (hFcoef ν j x.2) _)
    have hinnerR : ∀ ν : Fin m,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * (F ν j).coeff x.2 ^ (p ^ x.1)) ∈ R :=
      fun ν => Subring.sum_mem R fun x _ => htermR ν x
    have hsumR : (∑ ν : Fin m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * (F ν j).coeff x.2 ^ (p ^ x.1)) ∈ R :=
      Subring.sum_mem R fun ν _ => hinnerR ν
    rw [hφ_add (hPcoef i j t) hsumR]
    rw [hφ_sum (α := Fin m) Finset.univ
      (fun ν : Fin m => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * (F ν j).coeff x.2 ^ (p ^ x.1))
      (fun ν _ => hinnerR ν)]
    refine (hI _).mp (I.add_mem ((hI _).mpr hPint) ?_)
    refine Subring.sum_mem I fun ν _ => ?_
    rw [hφ_sum (α := ℕ × ℕ) (Finset.HasAntidiagonal.antidiagonal t)
      (fun x => (Q i ν).coeff x.1 * (F ν j).coeff x.2 ^ (p ^ x.1))
      (fun x _ => htermR ν x)]
    refine Subring.sum_mem I fun x hx => ?_
    have hxy : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hφ_mul (hQcoef i ν x.1) (R.pow_mem (hFcoef ν j x.2) _),
      hφ_pow (hFcoef ν j x.2) _]
    refine I.mul_mem ((hI _).mpr (hQint i ν x.1 (by omega))) ?_
    exact I.pow_mem ((hI _).mpr (hFint_term ν j x.2 (by omega))) _
  refine ⟨hkerL, hkerR, ?_, ?_⟩
  · exact truncIntegral_map_of_controlled (Fq := Fq) f
      (P + Q * F) L hLc R hRroot ψ halg hS hMcoef hcoefL hMint φ hφ
  · exact truncIntegral_map_of_controlled (Fq := Fq) f
      (P + Q * F) R' hRc R hRroot ψ halg hS hMcoef hcoefR hMint φ hφ

/-- **BlockOp specialization.** The generic specialization theorem applied to
`F = blockOp B K p`: its coefficients are fixed by every specialization fixing `k`, and gives the required truncated integrality. -/
theorem mapped_kernel_truncIntegral_block {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq)
    (B : Blocks) (f : ℕ) (hf : Fintype.card Fq = p ^ f) {s : ℕ}
    (P : Matrix (Fin s) (Fin B.totalInputs) (SkewSeries K p))
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p))
    (R' : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries K p))
    (hL : L * (P + Q * blockOp (Fq := Fq) B K p) = 0)
    (hR : (P + Q * blockOp (Fq := Fq) B K p) * R' = 0)
    (hLc : CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B K p) L)
    (hRc : CoeffControlled (Fq := Fq) (P + Q * blockOp (Fq := Fq) B K p) R')
    (R : Subring K) (hRroot : ∀ x : K, x ^ p ∈ R → x ∈ R) (ψ : R →+* K)
    (hk : ∀ c : RatFunc Fq, ∃ h : algebraMap (RatFunc Fq) K c ∈ R, ψ ⟨_, h⟩ = algebraMap (RatFunc Fq) K c)
    (halg : ∀ x : R, IsAlgebraic (RatFunc Fq) (ψ x))
    (hPcoef : ∀ i j t, (P i j).coeff t ∈ R) (hQcoef : ∀ i j t, (Q i j).coeff t ∈ R)
    (hcoefL : ∀ i j t, (L i j).coeff t ∈ R) (hcoefR : ∀ i j t, (R' i j).coeff t ∈ R)
    (hS : ∀ x : K, (∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t,
          y = ((P + Q * blockOp (Fq := Fq) B K p) i j).coeff t}) → x ∈ R)
    (φ : K → K) (hφ : ∀ x : R, φ x = ψ x) :
    mapSeriesMatrix φ L *
        (mapSeriesMatrix φ P + mapSeriesMatrix φ Q * blockOp (Fq := Fq) B K p) = 0 ∧
      (mapSeriesMatrix φ P + mapSeriesMatrix φ Q * blockOp (Fq := Fq) B K p) *
          mapSeriesMatrix φ R' = 0 ∧
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix φ L) ∧
      TruncIntegral (Fq := Fq) f (mapSeriesMatrix φ R') := by
  classical
  have hFdata : ∀ (row : Fin B.totalOutputs) (col : Fin B.totalInputs) (t : ℕ),
      ∃ h : (blockOp (Fq := Fq) B K p row col).coeff t ∈ R,
        ψ ⟨_, h⟩ = (blockOp (Fq := Fq) B K p row col).coeff t := by
    intro row col t
    by_cases hcol : col = B.inputEquiv
        (⟨((B.outputEquiv).symm row).1, ((B.outputEquiv).symm row).2.2⟩ : Blocks.InputIdx B)
    · have hcoeff : (blockOp (Fq := Fq) B K p row col).coeff t =
          algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)) := by
        rw [blockOp_apply]
        simp only [hcol, if_true, expRankOp_coeff]
      obtain ⟨hR, hψ⟩ := hk (expRankCoeff (Fq := Fq)
        (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t))
      let h : (blockOp (Fq := Fq) B K p row col).coeff t ∈ R := hcoeff ▸ hR
      refine ⟨h, ?_⟩
      have e : (⟨(blockOp (Fq := Fq) B K p row col).coeff t, h⟩ : R) =
          ⟨algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq)
            (B.rank ((B.outputEquiv).symm row).1) ((B.outputEquiv).symm row).2.1 (p ^ t)), hR⟩ :=
        Subtype.ext hcoeff
      rw [e, hψ, hcoeff]
    · have hzero : blockOp (Fq := Fq) B K p row col = 0 := by
        rw [blockOp_apply]
        simp [hcol]
      have hcoeff0 : (blockOp (Fq := Fq) B K p row col).coeff t = 0 := by
        rw [hzero]; rfl
      let h : (blockOp (Fq := Fq) B K p row col).coeff t ∈ R := hcoeff0 ▸ R.zero_mem
      refine ⟨h, ?_⟩
      have e : (⟨(blockOp (Fq := Fq) B K p row col).coeff t, h⟩ : R) = 0 := Subtype.ext hcoeff0
      rw [e, map_zero, hcoeff0]
  have hFcoef : ∀ row col t, (blockOp (Fq := Fq) B K p row col).coeff t ∈ R :=
    fun row col t => (hFdata row col t).1
  have hFfix : ∀ row col t (h : (blockOp (Fq := Fq) B K p row col).coeff t ∈ R),
      ψ ⟨_, h⟩ = (blockOp (Fq := Fq) B K p row col).coeff t := by
    intro row col t h
    simpa using (hFdata row col t).2
  have hFint : ∃ c N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ row col t, t + c < f * N →
        IntegralAway π ((blockOp (Fq := Fq) B K p row col).coeff t) := by
    refine ⟨0, 0, ?_⟩
    intro N _ π hm hi hdeg row col t ht
    have hlt : t < f * N := by omega
    have htrunc := integralAway_coeff_blockOpTrunc (Fq := Fq) B K p f N hf hm hi hdeg
      row col t hlt
    have hpowlt : p ^ t < Fintype.card Fq ^ N := by
      have hqN : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, ← pow_mul]
      rw [hqN]
      exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt
    have hcoeff : (blockOp (Fq := Fq) B K p row col).coeff t =
        ((blockOpTrunc (Fq := Fq) B K p N) row col).coeff t :=
      (blockOpTrunc_coeff_of_lt (Fq := Fq) B K p N row col t hpowlt).symm
    rwa [hcoeff]
  exact mapped_kernel_truncIntegral_general (Fq := Fq) (K := K) hp f hf
    (blockOp (Fq := Fq) B K p) P Q hP hQ L R' hL hR hLc hRc R hRroot ψ hk halg
    hFcoef hFfix hPcoef hQcoef hcoefL hcoefR hS hFint φ hφ

end CarlitzAxSchanuel
