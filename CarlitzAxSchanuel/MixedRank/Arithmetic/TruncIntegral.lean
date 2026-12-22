module

public import CarlitzAxSchanuel.MixedRank.Operator
public import CarlitzAxSchanuel.Arithmetic.RankCondition

@[expose] public section

set_option warningAsError false

/-!
# Generic controlled truncation integrality

Generalization of `truncIntegral_of_controlled` from the Carlitz operator matrix
`carlitzMatrix` to an arbitrary operator matrix `F` whose coefficients are algebraic and are
integral away from all degree-`N` primes below index `f * N`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Generic version of `truncIntegral_of_controlled`: if the coefficients of
an arbitrary operator matrix `F` are algebraic and are integral away from all degree-`N` primes
below `f * N` for large `N`, then any `X` coefficient-controlled by `F` is `TruncIntegral f`. -/
theorem truncIntegral_of_controlled_matrix
    (_hp : p = ringChar Fq) (f : ℕ) (_hf : Fintype.card Fq = p ^ f)
    {s n a b : ℕ} (F : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hFa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((F i j).coeff t))
    (hFint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t, t < f * N → IntegralAway (Fq := Fq) π ((F i j).coeff t))
    (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (hX : CoeffControlled (Fq := Fq) F X) :
    TruncIntegral (Fq := Fq) f X := by
  classical
  obtain ⟨c, S, hS, hctrl⟩ := hX
  -- the pivot data are algebraic
  have hSalg : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    obtain ⟨k, hk⟩ := hS x hx
    have hle : IntermediateField.adjoin (RatFunc Fq)
        {y : K | ∃ i j t, y = (F i j).coeff t} ≤
        algebraicClosure (RatFunc Fq) K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, j, t, rfl⟩
      exact (mem_algebraicClosure_iff).mpr (hFa i j t)
    have h1 : IsAlgebraic (RatFunc Fq) (x ^ (p ^ k)) := (mem_algebraicClosure_iff).mp (hle hk)
    exact h1.of_pow (pow_pos (Fact.out : p.Prime).pos k)
  obtain ⟨N₁, hN₁⟩ := exists_N₀_finset (Fq := Fq) S hSalg
  obtain ⟨NF, hNF⟩ := hFint
  refine ⟨c + 1, max N₁ NF, ?_⟩
  intro N hN π hm hi hdeg α β t ht
  subst hdeg
  have hN1 : N₁ ≤ π.natDegree := le_trans (le_max_left _ _) hN
  have hNF' : NF ≤ π.natDegree := le_trans (le_max_right _ _) hN
  obtain ⟨R, hR⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
  -- every coefficient of `F` below `f * deg π` is integral away
  have hM : ∀ i j t', t' < f * π.natDegree →
      IntegralAway (Fq := Fq) π ((F i j).coeff t') :=
    fun i j t' ht' => hNF π.natDegree hNF' π hm hi rfl i j t' ht'
  have hroot : ∀ x : K, x ^ p ∈ R → x ∈ R := by
    intro x hx
    rw [hR] at hx ⊢
    have := IntegralAway.of_pow (Fq := Fq) (π := π) (x := x) (by simpa using hx)
    exact this
  have hSR : ∀ x ∈ S, x ∈ R := fun x hx => (hR x).mpr (hN₁ π hi hN1 x hx)
  have hcoeff := hctrl R hroot hSR (t + 1)
    (fun i j t' ht' => (hR _).mpr (hM i j t' (by omega))) α β t (Nat.lt_succ_self t)
  exact (hR _).mp hcoeff

end CarlitzAxSchanuel
