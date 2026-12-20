module

public import CarlitzAxSchanuel.Interfaces
public import CarlitzAxSchanuel.Arithmetic.Rank
public import CarlitzAxSchanuel.Arithmetic.SeparationProof
public import CarlitzAxSchanuel.Arithmetic.Count
public import CarlitzAxSchanuel.Specialization.Leaves

@[expose] public section

set_option warningAsError false

/-!
# The rank condition for the Carlitz operator

Assembly of the arithmetic rank condition from the separation lemma, the rank steps, the
prime count, and specialization.
-/

namespace CarlitzAxSchanuel

open SkewSeries TensorProduct
open scoped Polynomial

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### E17: rank decomposition and annihilators. `M = P + Q 𝓔`, `D = C((τ))`. -/


/-! ### Helpers for rank decomposition and clearing denominators -/

/-- **E17a-h1. Rank decomposition over a division ring.** Every matrix `M = X A` with
`A = Y M` and `A` having a right inverse `B` (`A B = 1`). Then `L = 1 - X Y`, `R = 1 - B A`
satisfy `L M = 0 = M R` and every annihilator factors through them. -/
theorem exists_rank_decomposition {D : Type*} [DivisionRing D] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) D) :
    ∃ (l : ℕ) (X : Matrix (Fin s) (Fin l) D) (A : Matrix (Fin l) (Fin n) D)
      (Y : Matrix (Fin l) (Fin s) D) (B : Matrix (Fin n) (Fin l) D),
      M = X * A ∧ A = Y * M ∧ A * B = 1 := by
  classical
  let W : Submodule D (Fin n → D) := Submodule.span D (Set.range M)
  let b := Module.finBasis D W
  let l := Module.finrank D W
  have hM : ∀ i, M i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hY : ∀ a : Fin l, ∃ c : Fin s → D, ∑ i, c i • M i = (b a : Fin n → D) := fun a =>
    (Submodule.mem_span_range_iff_exists_fun D).mp (b a).2
  choose Y hY using hY
  have hB : ∀ a : Fin l, ∃ g : (Fin n → D) →ₗ[D] D, g.comp W.subtype = b.coord a :=
    fun a => LinearMap.exists_extend (b.coord a)
  choose g hg using hB
  refine ⟨l, fun i a => b.repr ⟨M i, hM i⟩ a, fun a => (b a : Fin n → D), Y,
    fun j a => g a (Pi.single j 1), ?_, ?_, ?_⟩
  · ext i j
    have := congrArg (fun w : W => (w : Fin n → D) j) (b.sum_repr ⟨M i, hM i⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  · ext a j
    have := congrFun (hY a) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  · ext a a'
    have h1 : g a' ((b a : W) : Fin n → D) = if a = a' then 1 else 0 := by
      have := congrArg (fun f => f (b a)) (hg a')
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply] at this
      rw [this]
    have h2 : (b a : Fin n → D) = ∑ j, (b a : Fin n → D) j • (Pi.single j 1 : Fin n → D) := by
      ext k; simp [Pi.single_apply]
    calc (∑ j, (b a : Fin n → D) j * g a' (Pi.single j 1))
        = g a' (∑ j, (b a : Fin n → D) j • (Pi.single j 1 : Fin n → D)) := by
          simp [map_sum]
      _ = g a' (b a : Fin n → D) := by rw [← h2]
      _ = (1 : Matrix (Fin l) (Fin l) D) a a' := by rw [h1]; simp [Matrix.one_apply]


/-- `ι` is injective. -/
theorem iota_injective' : Function.Injective (ι : SkewSeries K p → SkewLaurent K p) :=
  OreLocalization.numeratorHom_inj fun x hx =>
    (mem_nonZeroDivisorsLeft_iff _).mpr fun y hy =>
      (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hx)

/-- `ι τ ≠ 0`. -/
theorem iota_tau_ne_zero' : ι (tau (C := K) (p := p)) ≠ 0 := by
  intro h
  have h0 : (tau (C := K) (p := p)) = 0 := iota_injective' (by simpa using h)
  have hc := congrArg (fun z : SkewSeries K p => z.coeff 1) h0
  simp [SkewSeries.tau] at hc

/-- Every Ore fraction `r /ₒ s` is `(ι s)⁻¹ * ι r`. -/
theorem oreDiv_eq_inv_mul' (r : SkewSeries K p) (s : nonZeroDivisors (SkewSeries K p)) :
    (r /ₒ s : SkewLaurent K p) = (ι (s : SkewSeries K p))⁻¹ * ι r := by
  have hsne : (s : SkewSeries K p) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hsneD : ι (s : SkewSeries K p) ≠ 0 := by
    intro h
    apply hsne
    apply iota_injective'
    simpa using h
  have hmul : ι (s : SkewSeries K p) * (r /ₒ s : SkewLaurent K p) = ι r := by
    simpa [ι, SkewSeries.toLaurent] using
      (OreLocalization.mul_cancel (r := r) (s := s)
        (t := (1 : nonZeroDivisors (SkewSeries K p))))
  calc (r /ₒ s : SkewLaurent K p)
      = (ι (s : SkewSeries K p))⁻¹ * (ι (s : SkewSeries K p) * (r /ₒ s : SkewLaurent K p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsneD, one_mul]
    _ = (ι (s : SkewSeries K p))⁻¹ * ι r := by rw [hmul]

/-- Every element of `K((τ))` is `(ι τ)^(-k)` times an image of a series. -/
theorem exists_tau_inv_mul_iota' (x : SkewLaurent K p) :
    ∃ (k : ℕ) (a : SkewSeries K p), x = (ι (tau (C := K) (p := p)) ^ k)⁻¹ * ι a := by
  classical
  by_cases hx : x = 0
  · refine ⟨0, 0, ?_⟩
    simp [hx]
  · revert hx
    induction x using OreLocalization.ind with
    | _ r s =>
      intro hx
      have hsne : (s : SkewSeries K p) ≠ 0 := nonZeroDivisors.coe_ne_zero s
      obtain ⟨u, k, hu, horder, hsu⟩ :=
        SkewSeries.exists_isUnit_mul_tau_pow (s : SkewSeries K p) hsne
      let uinv : SkewSeries K p := ((hu.unit)⁻¹ : (SkewSeries K p)ˣ)
      have hu_mul_inv : u * uinv = 1 := by
        have h := hu.unit.mul_inv
        simp [uinv, IsUnit.unit_spec hu]
      have huinv_eq : (ι u)⁻¹ = ι uinv := by
        apply inv_eq_of_mul_eq_one_right
        rw [← map_mul, hu_mul_inv, map_one]
      refine ⟨k, uinv * r, ?_⟩
      calc (r /ₒ s : SkewLaurent K p)
          = (ι (s : SkewSeries K p))⁻¹ * ι r := oreDiv_eq_inv_mul' r s
        _ = ((ι u * (ι (tau (C := K) (p := p))) ^ k))⁻¹ * ι r := by
              rw [hsu, map_mul, map_pow]
        _ = ((ι (tau (C := K) (p := p))) ^ k)⁻¹ * (ι u)⁻¹ * ι r := by rw [mul_inv_rev]
        _ = ((ι (tau (C := K) (p := p))) ^ k)⁻¹ * ι uinv * ι r := by rw [huinv_eq]
        _ = ((ι (tau (C := K) (p := p))) ^ k)⁻¹ * ι (uinv * r) := by
              rw [mul_assoc, ← map_mul]

/-- Clearing denominators on the left: a matrix over `K((τ))` becomes a matrix over `K⟦τ⟧`
after multiplying by a power of `τ` on the left. -/
theorem exists_clear_left {m n : ℕ} (N : Matrix (Fin m) (Fin n) (SkewLaurent K p)) :
    ∃ (a : ℕ) (N' : Matrix (Fin m) (Fin n) (SkewSeries K p)),
      ∀ i j, ι (N' i j) = (ι (tau (C := K) (p := p))) ^ a * N i j := by
  classical
  have h := fun i j => exists_tau_inv_mul_iota' (N i j)
  choose k c hkc using h
  refine ⟨Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2),
    fun i j => tau ^ (Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2) - k i j) * c i j,
    fun i j => ?_⟩
  have hle : k i j ≤ Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2) :=
    Finset.le_sup (f := fun ij : Fin m × Fin n => k ij.1 ij.2) (Finset.mem_univ (i, j))
  have hτ : (ι (tau (C := K) (p := p))) ^ (k i j) ≠ 0 := pow_ne_zero _ iota_tau_ne_zero'
  rw [map_mul, map_pow, hkc i j]
  set T := Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2)
  rw [show T = (T - k i j) + k i j by omega, pow_add, mul_assoc, ← mul_assoc ((ι tau) ^ (k i j)),
    mul_inv_cancel₀ hτ, one_mul]
  congr 2
  omega

/-- Clearing denominators on the right (uses perfectness of `K`): a matrix over `K((τ))` becomes
a matrix over `K⟦τ⟧` after multiplying by a power of `τ` on the right. -/
theorem exists_clear_right [PerfectRing K p] {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) (SkewLaurent K p)) :
    ∃ (a : ℕ) (N' : Matrix (Fin m) (Fin n) (SkewSeries K p)),
      ∀ i j, ι (N' i j) = N i j * (ι (tau (C := K) (p := p))) ^ a := by
  classical
  have h := fun i j => exists_tau_inv_mul_iota' (N i j)
  choose k c hkc using h
  have hcomm : ∀ (k : ℕ) (a : SkewSeries K p), ∃ a' : SkewSeries K p, tau ^ k * a' = a * tau ^ k := by
    intro k a
    refine ⟨⟨fun n => (iterateFrobeniusEquiv K p k).symm (a.coeff n)⟩, ?_⟩
    rw [tau_pow_mul]
    congr 1
    ext n
    show ((iterateFrobeniusEquiv K p k).symm (a.coeff n)) ^ (p ^ k) = a.coeff n
    exact (iterateFrobeniusEquiv K p k).apply_symm_apply (a.coeff n)
  choose c' hc' using fun i j => hcomm (k i j) (c i j)
  refine ⟨Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2),
    fun i j => c' i j * tau ^ (Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2) - k i j),
    fun i j => ?_⟩
  have hle : k i j ≤ Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2) :=
    Finset.le_sup (f := fun ij : Fin m × Fin n => k ij.1 ij.2) (Finset.mem_univ (i, j))
  have hτ : (ι (tau (C := K) (p := p))) ^ (k i j) ≠ 0 := pow_ne_zero _ iota_tau_ne_zero'
  have hcc : ι (c i j) * (ι (tau (C := K) (p := p))) ^ (k i j) =
      (ι (tau (C := K) (p := p))) ^ (k i j) * ι (c' i j) := by
    rw [← map_pow, ← map_mul, ← map_mul, hc' i j]
  rw [map_mul, map_pow, hkc i j]
  set T := Finset.univ.sup (fun ij : Fin m × Fin n => k ij.1 ij.2)
  have hT : (ι (tau (C := K) (p := p))) ^ T =
      (ι (tau (C := K) (p := p))) ^ (k i j) * (ι (tau (C := K) (p := p))) ^ (T - k i j) := by
    rw [← pow_add]; congr 1; omega
  rw [hT]
  have e1 : ((ι (tau (C := K) (p := p))) ^ (k i j))⁻¹ * ι (c i j) *
      ((ι (tau (C := K) (p := p))) ^ (k i j) * (ι (tau (C := K) (p := p))) ^ (T - k i j)) =
      ((ι (tau (C := K) (p := p))) ^ (k i j))⁻¹ *
        (ι (c i j) * (ι (tau (C := K) (p := p))) ^ (k i j)) *
        (ι (tau (C := K) (p := p))) ^ (T - k i j) := by simp only [mul_assoc]
  rw [e1, hcc, ← mul_assoc, inv_mul_cancel₀ hτ, one_mul]

/-- **E17a. Annihilators.** If the rows of `M` are `D`-dependent, there are `L ≠ 0` and `R` over
`C⟦τ⟧` with `L M = 0`, `M R = 0`, and such that a constant row killed by `R` lies in the row span
of `M`. Route: generalized inverse `G` from a maximal invertible block (L0.5
`exists_generalized_inverse`), `L = τ^a (I − M G)`, `R = (I − G M) τ^a` with `a` clearing
denominators (`exists_isUnit_mul_tau_pow`); `c R = 0 ⇒ c = c G M`. General `M`. -/
theorem exists_LR [PerfectRing K p] {s n : ℕ} (M : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hdep : ¬ LinearIndependent (SkewLaurent K p) (fun i : Fin s => fun j => ι (M i j))) :
    ∃ (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R : Matrix (Fin n) (Fin n) (SkewSeries K p)),
      L ≠ 0 ∧ L * M = 0 ∧ M * R = 0 ∧
      ∀ c : Fin n → K, (∀ j, ∑ i, const (c i) * R i j = 0) →
        (fun j => ι (const (p := p) (c j))) ∈
          Submodule.span (SkewLaurent K p) (Set.range fun i : Fin s => fun j => ι (M i j)) := by
  classical
  let ιm : Matrix (Fin s) (Fin n) (SkewSeries K p) → Matrix (Fin s) (Fin n) (SkewLaurent K p) :=
    fun N => N.map ι
  let Md : Matrix (Fin s) (Fin n) (SkewLaurent K p) := M.map ι
  obtain ⟨l, X, A, Y, B, hMXA, hAYM, hAB⟩ := exists_rank_decomposition Md
  let LD : Matrix (Fin s) (Fin s) (SkewLaurent K p) := 1 - X * Y
  let RD : Matrix (Fin n) (Fin n) (SkewLaurent K p) := 1 - B * A
  have hLM : LD * Md = 0 := by
    show (1 - X * Y) * Md = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← hAYM, ← hMXA, sub_self]
  have hMR : Md * RD = 0 := by
    show Md * (1 - B * A) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMXA, Matrix.mul_assoc X A B, hAB,
      Matrix.mul_one, ← hMXA, sub_self]
  obtain ⟨a, L, hL⟩ := exists_clear_left LD
  obtain ⟨b, R, hR⟩ := exists_clear_right RD
  have hmapL : L.map ι = Matrix.diagonal (fun _ => (ι (tau (C := K) (p := p))) ^ a) * LD := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.diagonal_mul]
    exact hL i j
  have hmapR : R.map ι = RD * Matrix.diagonal (fun _ => (ι (tau (C := K) (p := p))) ^ b) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal]
    exact hR i j
  have hmapmul : ∀ {m k r : ℕ} (U : Matrix (Fin m) (Fin k) (SkewSeries K p))
      (V : Matrix (Fin k) (Fin r) (SkewSeries K p)), (U * V).map ι = U.map ι * V.map ι := by
    intro m k r U V
    exact Matrix.map_mul (f := ι)
  have hinj : ∀ {m k : ℕ} (U : Matrix (Fin m) (Fin k) (SkewSeries K p)),
      U.map ι = 0 → U = 0 := by
    intro m k U hU
    refine Matrix.ext fun i j => ?_
    have h1 : ι (U i j) = 0 := congrFun (congrFun hU i) j
    exact iota_injective' (h1.trans (map_zero ι).symm)
  have hτa : (ι (tau (C := K) (p := p))) ^ a ≠ 0 := pow_ne_zero _ iota_tau_ne_zero'
  have hτb : (ι (tau (C := K) (p := p))) ^ b ≠ 0 := pow_ne_zero _ iota_tau_ne_zero'
  refine ⟨L, R, ?_, ?_, ?_, ?_⟩
  · -- L ≠ 0
    intro hL0
    have h1 : LD = 0 := by
      have h2 : Matrix.diagonal (fun _ : Fin s => (ι (tau (C := K) (p := p))) ^ a) * LD = 0 := by
        rw [← hmapL, hL0]; ext i j; simp
      ext i j
      have := congrFun (congrFun h2 i) j
      simp only [Matrix.diagonal_mul, Matrix.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hτa
    have hXY : X * Y = 1 := by
      have : (1 : Matrix (Fin s) (Fin s) (SkewLaurent K p)) - X * Y = 0 := h1
      exact (sub_eq_zero.mp this).symm
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgM : Matrix.vecMul g Md = 0 := by
      ext j
      have := congrFun hg j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Md] using this
    have hgX : Matrix.vecMul g X = 0 := by
      calc Matrix.vecMul g X = Matrix.vecMul (Matrix.vecMul g X) (A * B) := by
            rw [hAB, Matrix.vecMul_one]
        _ = Matrix.vecMul (Matrix.vecMul g Md) B := by
            rw [hMXA, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = 0 := by rw [hgM, Matrix.zero_vecMul]
    intro i
    have : g = 0 := by
      calc g = Matrix.vecMul g (X * Y) := by rw [hXY, Matrix.vecMul_one]
        _ = 0 := by rw [← Matrix.vecMul_vecMul, hgX, Matrix.zero_vecMul]
    simp [this]
  · -- L * M = 0
    apply hinj
    rw [hmapmul, hmapL, Matrix.mul_assoc]
    have : LD * M.map ι = 0 := hLM
    rw [this, Matrix.mul_zero]
  · -- M * R = 0
    apply hinj
    rw [hmapmul, hmapR, ← Matrix.mul_assoc]
    have : M.map ι * RD = 0 := hMR
    rw [this, Matrix.zero_mul]
  · intro c hc
    let ĉ : Fin n → SkewLaurent K p := fun j => ι (const (p := p) (c j))
    have hĉR : Matrix.vecMul ĉ (R.map ι) = 0 := by
      ext j
      have h0 := congrArg (fun x : SkewSeries K p => ι x) (hc j)
      simpa [Matrix.vecMul, dotProduct, ĉ, map_sum, map_mul] using h0
    rw [hmapR, ← Matrix.vecMul_vecMul] at hĉR
    have hĉRD : Matrix.vecMul ĉ RD = 0 := by
      ext j
      have := congrFun hĉR j
      simp only [Matrix.vecMul_diagonal, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_right hτb
    have hĉ : ĉ = Matrix.vecMul (Matrix.vecMul (Matrix.vecMul ĉ B) Y) Md := by
      have h3 : Matrix.vecMul ĉ RD = ĉ - Matrix.vecMul (Matrix.vecMul ĉ B) A := by
        show Matrix.vecMul ĉ (1 - B * A) = _
        rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMul]
      rw [hĉRD] at h3
      have h4 : ĉ = Matrix.vecMul (Matrix.vecMul ĉ B) A := (sub_eq_zero.mp h3.symm)
      rw [Matrix.vecMul_vecMul, ← hAYM]
      exact h4
    have hspan : ∀ g : Fin s → SkewLaurent K p, Matrix.vecMul g Md ∈
        Submodule.span (SkewLaurent K p) (Set.range fun i : Fin s => fun j => ι (M i j)) := by
      intro g
      have : Matrix.vecMul g Md = ∑ i, g i • (fun j => ι (M i j)) := by
        ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Md]
      rw [this]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [show (fun j => ι (const (p := p) (c j))) = ĉ from rfl, hĉ]
    exact hspan _


/-- **E17a-2.** If the rows of `[P Q]` are `D`-independent, `L ≠ 0` and `L (P + Q F) = 0`, then
`L Q ≠ 0` (otherwise `L P = 0` too, a dependence among the rows of `[P Q]`). General `F`. -/
theorem mul_Q_ne_zero {s n m : ℕ} (P : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (Q : Matrix (Fin s) (Fin m) (SkewSeries K p)) (F : Matrix (Fin m) (Fin n) (SkewSeries K p))
    (hind : LinearIndependent (SkewLaurent K p)
      (fun i : Fin s => Sum.elim (fun j => ι (P i j)) (fun j => ι (Q i j))))
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (hL0 : L ≠ 0) (hL : L * (P + Q * F) = 0) :
    L * Q ≠ 0 := by
  by_contra hLQ'
  have hP : L * P = 0 := by
    have h2 : L * (P + Q * F) = L * P + L * Q * F := by
      rw [Matrix.mul_add, Matrix.mul_assoc]
    rw [hL, hLQ', Matrix.zero_mul, add_zero] at h2
    exact h2.symm
  obtain ⟨a, b, hab⟩ : ∃ a b, L a b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hL0 (Matrix.ext fun a b => h a b)
  have hι : Function.Injective (ι : SkewSeries K p → SkewLaurent K p) :=
    OreLocalization.numeratorHom_inj fun x hx =>
      (mem_nonZeroDivisorsLeft_iff _).mpr fun y hy =>
        (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hx)
  rw [Fintype.linearIndependent_iff] at hind
  have hsum : ∑ i, ι (L a i) • (Sum.elim (fun j => ι (P i j)) (fun j => ι (Q i j)) :
      Fin n ⊕ Fin m → SkewLaurent K p) = 0 := by
    funext x
    rcases x with j | j
    · have h1 : ∑ i, L a i * P i j = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hP a) j
      have h2 : ι (∑ i, L a i * P i j) = 0 := by rw [h1, map_zero]
      simpa [Finset.sum_apply, map_sum, map_mul] using h2
    · have h1 : ∑ i, L a i * Q i j = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hLQ' a) j
      have h2 : ι (∑ i, L a i * Q i j) = 0 := by rw [h1, map_zero]
      simpa [Finset.sum_apply, map_sum, map_mul] using h2
  have hz := hind (fun i => ι (L a i)) hsum b
  exact hab (hι (by rw [hz, map_zero]))

/-- **E17d. Row extraction** (row extraction). If the pair tensors
`Σ_ν U_{iαν} ⊗ R_{jνβ}` all vanish in `K ⊗_k K` and some `U_{iαν} ≠ 0`, a `k`-linear functional
`λ : K → k` with `λ(U_{iαν}) ≠ 0`, applied to the first factors, gives `c ∈ kⁿ ∖ 0` with
`Σ_ν c_ν R_{jνβ} = 0` for all `j, β`. -/
theorem exists_kRow_of_tensor {s n : ℕ} [Algebra (RatFunc Fq) K] (U : ℕ → Fin s → Fin n → K)
    (R : ℕ → Fin n → Fin n → K) (hU : ∃ i α ν, U i α ν ≠ 0)
    (hpair : ∀ i j α β, (∑ ν, U i α ν ⊗ₜ[RatFunc Fq] R j ν β : K ⊗[RatFunc Fq] K) = 0) :
    ∃ c : Fin n → RatFunc Fq, c ≠ 0 ∧
      ∀ j β, ∑ ν, algebraMap (RatFunc Fq) K (c ν) * R j ν β = 0 := by
  obtain ⟨i0, α0, ν0, hne⟩ := hU
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (RatFunc Fq) K, φ (U i0 α0 ν0) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff (RatFunc Fq) _).mp h)
  let f : K ⊗[RatFunc Fq] K →ₗ[RatFunc Fq] K :=
    (TensorProduct.lid (RatFunc Fq) K).toLinearMap ∘ₗ φ.rTensor K
  have hf : ∀ a b : K, f (a ⊗ₜ[RatFunc Fq] b) = φ a • b := fun a b => by
    simp [f]
  refine ⟨fun ν => φ (U i0 α0 ν), ?_, ?_⟩
  · intro h
    exact hφ (by simpa using congrFun h ν0)
  · intro j β
    have h := congrArg f (hpair i0 j α0 β)
    rw [map_sum, map_zero] at h
    simpa [hf, Algebra.smul_def] using h

/-! ### E17p: pair-tensor vanishing -/

/-- The pair tensors of `(U, R)` vanish: `Σ_ν Uᵢ(α,ν)^{p^{-i}} ⊗ Rⱼ(ν,β) = 0` in `K ⊗_k K` for
all `i, j, α, β` (pair tensors). -/
def PairVanishes [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n n' : ℕ}
    (U : Matrix (Fin s) (Fin n) (SkewSeries K p)) (R : Matrix (Fin n) (Fin n') (SkewSeries K p)) :
    Prop :=
  ∀ (i j : ℕ) (α : Fin s) (β : Fin n'),
    (∑ ν, (iterateFrobeniusEquiv K p i).symm ((U α ν).coeff i) ⊗ₜ[RatFunc Fq] (R ν β).coeff j :
      K ⊗[RatFunc Fq] K) = 0

/-- **E17p-1a. Left multiplication.** Vanishing survives `U ↦ X U` for `X` over `C⟦τ⟧`:
`(XU)ₖ^{p^{-k}} = Σ_{a+i=k} Xₐ^{p^{-k}} Uᵢ^{p^{-i}}`, a `K`-combination on the first factor. -/
theorem PairVanishes.mul_left [Algebra (RatFunc Fq) K] [PerfectRing K p] {r s n n' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries K p)} {R : Matrix (Fin n) (Fin n') (SkewSeries K p)}
    (h : PairVanishes (Fq := Fq) U R) (X : Matrix (Fin r) (Fin s) (SkewSeries K p)) :
    PairVanishes (Fq := Fq) (X * U) R := by
  intro k j ρ β
  have key : ∀ (a i : ℕ) (hai : a + i = k) (u : K),
      (iterateFrobeniusEquiv K p k).symm (u ^ (p ^ a)) = (iterateFrobeniusEquiv K p i).symm u := by
    intro a i hai u
    subst hai
    have := ‹PerfectRing K p›
    apply (iterateFrobeniusEquiv K p (a + i)).injective
    rw [(iterateFrobeniusEquiv K p (a + i)).apply_symm_apply]
    have e1 : ∀ y : K, (iterateFrobeniusEquiv K p (a + i)) y =
        ((iterateFrobeniusEquiv K p i) y) ^ (p ^ a) := fun y => by
      simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_add, pow_mul]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, (iterateFrobeniusEquiv K p i).apply_symm_apply]
  let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff k, rfl⟩, fun a b => rfl⟩
  have hcoeff : ∀ ν, ((X * U) ρ ν).coeff k = ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
      (X ρ σ).coeff a.1 * ((U σ ν).coeff a.2) ^ (p ^ a.1) := by
    intro ν
    rw [Matrix.mul_apply]
    have := map_sum cH (fun σ => X ρ σ * U σ ν) Finset.univ
    simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    exact Finset.sum_congr rfl fun σ _ => coeff_mul _ _ _
  have step : ∀ ν, ((iterateFrobeniusEquiv K p k).symm (((X * U) ρ ν).coeff k)) ⊗ₜ[RatFunc Fq]
        (R ν β).coeff j =
      ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
        (((iterateFrobeniusEquiv K p k).symm ((X ρ σ).coeff a.1)) ⊗ₜ[RatFunc Fq] (1 : K)) *
          ((iterateFrobeniusEquiv K p a.2).symm ((U σ ν).coeff a.2) ⊗ₜ[RatFunc Fq]
            (R ν β).coeff j) := by
    intro ν
    rw [hcoeff, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    rw [map_mul, key a.1 a.2 hai]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  calc (∑ ν, ((iterateFrobeniusEquiv K p k).symm (((X * U) ρ ν).coeff k)) ⊗ₜ[RatFunc Fq]
        (R ν β).coeff j : K ⊗[RatFunc Fq] K)
      = ∑ ν, ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
        (((iterateFrobeniusEquiv K p k).symm ((X ρ σ).coeff a.1)) ⊗ₜ[RatFunc Fq] (1 : K)) *
          ((iterateFrobeniusEquiv K p a.2).symm ((U σ ν).coeff a.2) ⊗ₜ[RatFunc Fq]
            (R ν β).coeff j) := Finset.sum_congr rfl fun ν _ => step ν
    _ = ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
        (((iterateFrobeniusEquiv K p k).symm ((X ρ σ).coeff a.1)) ⊗ₜ[RatFunc Fq] (1 : K)) *
          (∑ ν, (iterateFrobeniusEquiv K p a.2).symm ((U σ ν).coeff a.2) ⊗ₜ[RatFunc Fq]
            (R ν β).coeff j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun a _ => ?_
        rw [h a.2 j σ β, mul_zero]

/-- **E17p-1b. Right multiplication.** Vanishing survives `R ↦ R Z`: `(RZ)ⱼ` is a sum of
`R_{j₁} · Z_a^{p^{j₁}}`, and `x ⊗ yz = (x ⊗ y)(1 ⊗ z)`. -/
theorem PairVanishes.mul_right [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n n' n'' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries K p)} {R : Matrix (Fin n) (Fin n') (SkewSeries K p)}
    (h : PairVanishes (Fq := Fq) U R) (Z : Matrix (Fin n') (Fin n'') (SkewSeries K p)) :
    PairVanishes (Fq := Fq) U (R * Z) := by
  intro i j α γ
  set x : Fin n → K := fun ν => (iterateFrobeniusEquiv K p i).symm ((U α ν).coeff i) with hx
  have hcoeff : ∀ ν, ((R * Z) ν γ).coeff j = ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
      (R ν μ).coeff a.1 * ((Z μ γ).coeff a.2) ^ (p ^ a.1) := by
    intro ν
    rw [Matrix.mul_apply]
    let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff j, rfl⟩, fun a b => rfl⟩
    have := map_sum cH (fun μ => R ν μ * Z μ γ) Finset.univ
    simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    exact Finset.sum_congr rfl fun μ _ => coeff_mul _ _ _
  have step : ∀ ν, x ν ⊗ₜ[RatFunc Fq] ((R * Z) ν γ).coeff j =
      ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (x ν ⊗ₜ[RatFunc Fq] (R ν μ).coeff a.1) *
          ((1 : K) ⊗ₜ[RatFunc Fq] ((Z μ γ).coeff a.2) ^ (p ^ a.1)) := by
    intro ν
    rw [hcoeff, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  calc (∑ ν, x ν ⊗ₜ[RatFunc Fq] ((R * Z) ν γ).coeff j : K ⊗[RatFunc Fq] K)
      = ∑ ν, ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (x ν ⊗ₜ[RatFunc Fq] (R ν μ).coeff a.1) *
          ((1 : K) ⊗ₜ[RatFunc Fq] ((Z μ γ).coeff a.2) ^ (p ^ a.1)) :=
        Finset.sum_congr rfl fun ν _ => step ν
    _ = ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (∑ ν, x ν ⊗ₜ[RatFunc Fq] (R ν μ).coeff a.1) *
          ((1 : K) ⊗ₜ[RatFunc Fq] ((Z μ γ).coeff a.2) ^ (p ^ a.1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
    _ = 0 := by
        refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun a _ => ?_
        rw [h i a.1 α μ, zero_mul]

/-- **E17p-1c. Removing `τ^a` on the left.** `(τ^a U)ₖ^{p^{-k}} = U_{k−a}^{p^{-(k−a)}}`, so the
pair tensors of `τ^a U` are those of `U`, shifted. -/
theorem PairVanishes.of_tau_pow_mul [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n n' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries K p)} {R : Matrix (Fin n) (Fin n') (SkewSeries K p)}
    (a : ℕ) (h : PairVanishes (Fq := Fq) (fun α ν => tau ^ a * U α ν) R) :
    PairVanishes (Fq := Fq) U R := by
  intro i j α β
  have key : ∀ (x : K), (iterateFrobeniusEquiv K p (i + a)).symm (x ^ (p ^ a)) =
      (iterateFrobeniusEquiv K p i).symm x := by
    intro x
    apply (iterateFrobeniusEquiv K p (i + a)).injective
    rw [(iterateFrobeniusEquiv K p (i + a)).apply_symm_apply]
    have h1 : (iterateFrobeniusEquiv K p (i + a)) ((iterateFrobeniusEquiv K p i).symm x) =
        x ^ (p ^ a) := by
      have e1 : ∀ y : K, (iterateFrobeniusEquiv K p (i + a)) y =
          ((iterateFrobeniusEquiv K p i) y) ^ (p ^ a) := fun y => by
        simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_add, pow_mul]
      rw [e1, (iterateFrobeniusEquiv K p i).apply_symm_apply]
    exact h1.symm
  have hc : ∀ ν, ((tau ^ a * U α ν : SkewSeries K p)).coeff (i + a) = (U α ν).coeff i ^ (p ^ a) := by
    intro ν
    rw [tau_pow_mul]
    exact (coeff_mul_tau_pow _ a i).1
  have := h (i + a) j α β
  simpa only [hc, key] using this

/-- **E17p-1d. Removing `τ^a` on the right.** `(R τ^a)ⱼ = R_{j−a}`. -/
theorem PairVanishes.of_mul_tau_pow [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n n' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries K p)} {R : Matrix (Fin n) (Fin n') (SkewSeries K p)}
    (a : ℕ) (h : PairVanishes (Fq := Fq) U (fun ν β => R ν β * tau ^ a)) :
    PairVanishes (Fq := Fq) U R := by
  intro i j α β
  have := h i (j + a) α β
  simpa only [fun ν => (coeff_mul_tau_pow (R ν β) a j).1] using this

/-- **Coefficient control.** `X` is computed from `M` by a bounded recursion: there are a shift
`c` and a finite set `S` (pivot data, in the perfect closure of the field generated by the
coefficients of `M`) such that every subring closed under `p`-th roots that contains `S` and the
coefficients of `M` below index `t + c` contains the coefficients of `X` below index `t`. -/
def CoeffControlled [Algebra (RatFunc Fq) K] {s n a b : ℕ} (M : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) : Prop :=
  ∃ (c : ℕ) (S : Finset K),
    (∀ x ∈ S, ∃ k : ℕ, x ^ (p ^ k) ∈
      IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t}) ∧
    ∀ R : Subring K, (∀ x : K, x ^ p ∈ R → x ∈ R) → (∀ x ∈ S, x ∈ R) →
      ∀ t : ℕ, (∀ i j t', t' < t + c → (M i j).coeff t' ∈ R) →
        ∀ α β t', t' < t → (X α β).coeff t' ∈ R

/-! ### E17p-2: controlled echelon forms

Left: Gaussian elimination by row additions over `K⟦τ⟧` with the lowest-valuation pivot
`m = u τ^v`; multipliers `m' τ^{-v} u^{-1}` are series (no roots). Right: column additions with
multipliers `u^{-1} τ^{-v} m'` (roots, allowed by control). `L₀ = diag(0_r, 1) E`,
`R₀ = F diag(0_r, 1)`. -/

/-- Coefficients of a product of skew series lie in a subring if all coefficients of the
factors below the same bound do. -/
theorem coeff_mul_mem_subring (R : Subring K) {a b : SkewSeries K p} {N : ℕ}
    (ha : ∀ t < N, a.coeff t ∈ R) (hb : ∀ t < N, b.coeff t ∈ R) :
    ∀ t < N, (a * b).coeff t ∈ R := by
  intro t ht
  rw [coeff_mul]
  refine R.sum_mem fun x hx => ?_
  have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  exact R.mul_mem (ha x.1 (by omega)) (R.pow_mem (hb x.2 (by omega)) _)

/-- Coefficients of a matrix product of skew series lie in a subring if all coefficients of
the factors below the same bound do. -/
theorem coeff_mat_mul_mem_subring {ι κ μ : Type*} [Fintype κ] (R : Subring K)
    {A : Matrix ι κ (SkewSeries K p)} {B : Matrix κ μ (SkewSeries K p)} {N : ℕ}
    (hA : ∀ i j t, t < N → (A i j).coeff t ∈ R)
    (hB : ∀ j l t, t < N → (B j l).coeff t ∈ R) :
    ∀ i l t, t < N → ((A * B) i l).coeff t ∈ R := by
  intro i l t ht
  have hsum : ((A * B) i l).coeff t = ∑ j : κ, (A i j * B j l).coeff t := by
    rw [Matrix.mul_apply]
    let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    have := map_sum cH (fun j : κ => A i j * B j l) Finset.univ
    simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    exact this
  rw [hsum]
  refine R.sum_mem fun j _ => ?_
  exact coeff_mul_mem_subring R (fun s hs => hA i j s hs) (fun s hs => hB j l s hs) t ht

/-- **E17p-2t. Control is transitive** (`E₂ E₁` from `M`, given `E₁` from `M` and `E₂` from
`E₁ M`): compose the shifts, take `S₁ ∪ S₂`; the perfect closure of the coefficient field of `M`
contains that of `E₁ M`. -/
theorem CoeffControlled.trans [Algebra (RatFunc Fq) K] {s n : ℕ}
    {M : Matrix (Fin s) (Fin n) (SkewSeries K p)} {E₁ E₂ : Matrix (Fin s) (Fin s) (SkewSeries K p)}
    (h₁ : CoeffControlled (Fq := Fq) M E₁) (h₂ : CoeffControlled (Fq := Fq) (E₁ * M) E₂) :
    CoeffControlled (Fq := Fq) M (E₂ * E₁) := by
  obtain ⟨c₁, S₁, hS₁, h₁⟩ := h₁
  obtain ⟨c₂, S₂, hS₂, h₂⟩ := h₂
  classical
  let setM : Set K := {y : K | ∃ i j t, y = (M i j).coeff t}
  let A : IntermediateField (RatFunc Fq) K := IntermediateField.adjoin (RatFunc Fq) setM
  let Pcar : Set K := {x : K | ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K)}
  have hpow_split : ∀ (z : K) (a b : ℕ), z ^ (p ^ (a + b)) = (z ^ (p ^ a)) ^ (p ^ b) := by
    intro z a b
    rw [pow_add, pow_mul]
  have hzero : (0 : K) ∈ Pcar := ⟨0, by simpa using A.zero_mem⟩
  have hone : (1 : K) ∈ Pcar := ⟨0, by simpa using A.one_mem⟩
  have hadd : ∀ x, x ∈ Pcar → ∀ y, y ∈ Pcar → x + y ∈ Pcar := by
    rintro x ⟨a, ha⟩ y ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [add_pow_char_pow]
    apply A.add_mem
    · rw [hpow_split]
      exact A.toSubfield.pow_mem ha (p ^ b)
    · rw [show p ^ (a + b) = p ^ b * p ^ a by rw [pow_add, mul_comm], pow_mul]
      exact A.toSubfield.pow_mem hb (p ^ a)
  have hmul : ∀ x, x ∈ Pcar → ∀ y, y ∈ Pcar → x * y ∈ Pcar := by
    rintro x ⟨a, ha⟩ y ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [mul_pow, hpow_split x a b]
    have h2 : y ^ (p ^ (a + b)) = (y ^ (p ^ b)) ^ (p ^ a) := by
      rw [show p ^ (a + b) = p ^ b * p ^ a by rw [pow_add, mul_comm], pow_mul]
    rw [h2]
    exact A.mul_mem (A.toSubfield.pow_mem ha (p ^ b)) (A.toSubfield.pow_mem hb (p ^ a))
  have hneg : ∀ x, x ∈ Pcar → -x ∈ Pcar := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [neg_pow]
    exact A.mul_mem (A.toSubfield.pow_mem (A.neg_mem A.one_mem) (p ^ a)) ha
  have hinv : ∀ x, x ∈ Pcar → x⁻¹ ∈ Pcar := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [inv_pow]
    exact A.inv_mem ha
  let P : Subfield K :=
    { carrier := Pcar
      zero_mem' := hzero
      one_mem' := hone
      add_mem' := fun {x y} hx hy => hadd x hx y hy
      mul_mem' := fun {x y} hx hy => hmul x hx y hy
      neg_mem' := fun {x} hx => hneg x hx
      inv_mem' := fun {x} hx => hinv x hx }
  have hPmem : ∀ x : K, x ∈ P ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K) := by
    intro x
    change x ∈ Pcar ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K)
    rfl
  let PI : IntermediateField (RatFunc Fq) K :=
    P.toIntermediateField fun r => (hPmem _).mpr ⟨0, by simpa using A.algebraMap_mem r⟩
  have hProot : ∀ x : K, x ^ p ∈ P.toSubring → x ∈ P.toSubring := by
    intro x hx
    have hxP : x ^ p ∈ P := hx
    obtain ⟨k, hk⟩ := (hPmem _).mp hxP
    change x ∈ P
    refine (hPmem x).mpr ⟨k + 1, ?_⟩
    have h1 : x ^ (p ^ (k + 1)) = (x ^ p) ^ (p ^ k) := by
      rw [pow_succ, mul_comm, pow_mul]
    rw [h1]
    exact hk
  have hMmemA : ∀ i j t, (M i j).coeff t ∈ A := by
    intro i j t
    exact IntermediateField.subset_adjoin (RatFunc Fq) setM ⟨i, j, t, rfl⟩
  have hMP : ∀ i j t, (M i j).coeff t ∈ P := by
    intro i j t
    refine (hPmem _).mpr ⟨0, ?_⟩
    simpa using hMmemA i j t
  have hE1P : ∀ α β t, (E₁ α β).coeff t ∈ P := by
    intro α β t
    have h := h₁ P.toSubring hProot
      (fun x hx => by change x ∈ P; exact (hPmem x).mpr (hS₁ x hx))
      (t + 1) (fun i j t' _ => by change (M i j).coeff t' ∈ P; exact hMP i j t')
      α β t (Nat.lt_succ_self t)
    change (E₁ α β).coeff t ∈ P at h
    exact h
  have hNP : ∀ i j t, ((E₁ * M) i j).coeff t ∈ P := by
    intro i j t
    have h := coeff_mat_mul_mem_subring P.toSubring (A := E₁) (B := M) (N := t + 1)
      (fun i j s _ => by change (E₁ i j).coeff s ∈ P; exact hE1P i j s)
      (fun i j s _ => by change (M i j).coeff s ∈ P; exact hMP i j s)
      i j t (Nat.lt_succ_self t)
    change ((E₁ * M) i j).coeff t ∈ P at h
    exact h
  have hS2P : ∀ x ∈ S₂, x ∈ P := by
    intro x hx
    obtain ⟨k, hk⟩ := hS₂ x hx
    have hale : IntermediateField.adjoin (RatFunc Fq)
        {y : K | ∃ i j t, y = ((E₁ * M) i j).coeff t} ≤ PI := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, j, t, rfl⟩
      exact hNP i j t
    have hkP : x ^ (p ^ k) ∈ P := by
      change x ^ (p ^ k) ∈ P
      exact hale hk
    obtain ⟨m, hm⟩ := (hPmem _).mp hkP
    refine (hPmem x).mpr ⟨k + m, ?_⟩
    rw [pow_add, pow_mul]
    exact hm
  refine ⟨c₁ + c₂, S₁ ∪ S₂, ?_, ?_⟩
  · intro x hx
    change ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS₁ x hx
    · exact (hPmem x).mp (hS2P x hx)
  · intro R hRroot hSR t hMbound α β t' ht'
    have hS1R : ∀ x ∈ S₁, x ∈ R := fun x hx => hSR x (Finset.mem_union_left _ hx)
    have hS2R : ∀ x ∈ S₂, x ∈ R := fun x hx => hSR x (Finset.mem_union_right _ hx)
    have hMR1 : ∀ i j s, s < t + c₂ + c₁ → (M i j).coeff s ∈ R := by
      intro i j s hs
      exact hMbound i j s (by omega)
    have hE1R : ∀ α β s, s < t + c₂ → (E₁ α β).coeff s ∈ R :=
      h₁ R hRroot hS1R (t + c₂) hMR1
    have hMR2 : ∀ i j s, s < t + c₂ → (M i j).coeff s ∈ R := by
      intro i j s hs
      exact hMbound i j s (by omega)
    have hNR : ∀ i j s, s < t + c₂ → ((E₁ * M) i j).coeff s ∈ R :=
      coeff_mat_mul_mem_subring R (A := E₁) (B := M) (N := t + c₂)
        (fun i j s hs => hE1R i j s hs) (fun i j s hs => hMR2 i j s hs)
    have hE2R : ∀ α β s, s < t → (E₂ α β).coeff s ∈ R :=
      h₂ R hRroot hS2R t hNR
    have hE1Rt : ∀ α β s, s < t → (E₁ α β).coeff s ∈ R := by
      intro α β s hs
      exact hE1R α β s (by omega)
    exact coeff_mat_mul_mem_subring R (A := E₂) (B := E₁) (N := t)
      (fun i j s hs => hE2R i j s hs) (fun i j s hs => hE1Rt i j s hs) α β t' ht'

/-- **E17p-2t'. Right-hand version of transitivity.** -/
theorem CoeffControlled.trans_right [Algebra (RatFunc Fq) K] {s n : ℕ}
    {M : Matrix (Fin s) (Fin n) (SkewSeries K p)} {F₁ F₂ : Matrix (Fin n) (Fin n) (SkewSeries K p)}
    (h₁ : CoeffControlled (Fq := Fq) M F₁) (h₂ : CoeffControlled (Fq := Fq) (M * F₁) F₂) :
    CoeffControlled (Fq := Fq) M (F₁ * F₂) := by
  obtain ⟨c₁, S₁, hS₁, h₁⟩ := h₁
  obtain ⟨c₂, S₂, hS₂, h₂⟩ := h₂
  classical
  let setM : Set K := {y : K | ∃ i j t, y = (M i j).coeff t}
  let A : IntermediateField (RatFunc Fq) K := IntermediateField.adjoin (RatFunc Fq) setM
  let Pcar : Set K := {x : K | ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K)}
  have hpow_split : ∀ (z : K) (a b : ℕ), z ^ (p ^ (a + b)) = (z ^ (p ^ a)) ^ (p ^ b) := by
    intro z a b
    rw [pow_add, pow_mul]
  have hzero : (0 : K) ∈ Pcar := ⟨0, by simpa using A.zero_mem⟩
  have hone : (1 : K) ∈ Pcar := ⟨0, by simpa using A.one_mem⟩
  have hadd : ∀ x, x ∈ Pcar → ∀ y, y ∈ Pcar → x + y ∈ Pcar := by
    rintro x ⟨a, ha⟩ y ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [add_pow_char_pow]
    apply A.add_mem
    · rw [hpow_split]
      exact A.toSubfield.pow_mem ha (p ^ b)
    · rw [show p ^ (a + b) = p ^ b * p ^ a by rw [pow_add, mul_comm], pow_mul]
      exact A.toSubfield.pow_mem hb (p ^ a)
  have hmul : ∀ x, x ∈ Pcar → ∀ y, y ∈ Pcar → x * y ∈ Pcar := by
    rintro x ⟨a, ha⟩ y ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [mul_pow, hpow_split x a b]
    have h2 : y ^ (p ^ (a + b)) = (y ^ (p ^ b)) ^ (p ^ a) := by
      rw [show p ^ (a + b) = p ^ b * p ^ a by rw [pow_add, mul_comm], pow_mul]
    rw [h2]
    exact A.mul_mem (A.toSubfield.pow_mem ha (p ^ b)) (A.toSubfield.pow_mem hb (p ^ a))
  have hneg : ∀ x, x ∈ Pcar → -x ∈ Pcar := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [neg_pow]
    exact A.mul_mem (A.toSubfield.pow_mem (A.neg_mem A.one_mem) (p ^ a)) ha
  have hinv : ∀ x, x ∈ Pcar → x⁻¹ ∈ Pcar := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [inv_pow]
    exact A.inv_mem ha
  let P : Subfield K :=
    { carrier := Pcar
      zero_mem' := hzero
      one_mem' := hone
      add_mem' := fun {x y} hx hy => hadd x hx y hy
      mul_mem' := fun {x y} hx hy => hmul x hx y hy
      neg_mem' := fun {x} hx => hneg x hx
      inv_mem' := fun {x} hx => hinv x hx }
  have hPmem : ∀ x : K, x ∈ P ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K) := by
    intro x
    change x ∈ Pcar ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K)
    rfl
  let PI : IntermediateField (RatFunc Fq) K :=
    P.toIntermediateField fun r => (hPmem _).mpr ⟨0, by simpa using A.algebraMap_mem r⟩
  have hProot : ∀ x : K, x ^ p ∈ P.toSubring → x ∈ P.toSubring := by
    intro x hx
    have hxP : x ^ p ∈ P := hx
    obtain ⟨k, hk⟩ := (hPmem _).mp hxP
    change x ∈ P
    refine (hPmem x).mpr ⟨k + 1, ?_⟩
    have h1 : x ^ (p ^ (k + 1)) = (x ^ p) ^ (p ^ k) := by
      rw [pow_succ, mul_comm, pow_mul]
    rw [h1]
    exact hk
  have hMmemA : ∀ i j t, (M i j).coeff t ∈ A := by
    intro i j t
    exact IntermediateField.subset_adjoin (RatFunc Fq) setM ⟨i, j, t, rfl⟩
  have hMP : ∀ i j t, (M i j).coeff t ∈ P := by
    intro i j t
    refine (hPmem _).mpr ⟨0, ?_⟩
    simpa using hMmemA i j t
  have hF1P : ∀ α β t, (F₁ α β).coeff t ∈ P := by
    intro α β t
    have h := h₁ P.toSubring hProot
      (fun x hx => by change x ∈ P; exact (hPmem x).mpr (hS₁ x hx))
      (t + 1) (fun i j t' _ => by change (M i j).coeff t' ∈ P; exact hMP i j t')
      α β t (Nat.lt_succ_self t)
    change (F₁ α β).coeff t ∈ P at h
    exact h
  have hNP : ∀ i j t, ((M * F₁) i j).coeff t ∈ P := by
    intro i j t
    have h := coeff_mat_mul_mem_subring P.toSubring (A := M) (B := F₁) (N := t + 1)
      (fun i j s _ => by change (M i j).coeff s ∈ P; exact hMP i j s)
      (fun i j s _ => by change (F₁ i j).coeff s ∈ P; exact hF1P i j s)
      i j t (Nat.lt_succ_self t)
    change ((M * F₁) i j).coeff t ∈ P at h
    exact h
  have hS2P : ∀ x ∈ S₂, x ∈ P := by
    intro x hx
    obtain ⟨k, hk⟩ := hS₂ x hx
    have hale : IntermediateField.adjoin (RatFunc Fq)
        {y : K | ∃ i j t, y = ((M * F₁) i j).coeff t} ≤ PI := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, j, t, rfl⟩
      exact hNP i j t
    have hkP : x ^ (p ^ k) ∈ P := by
      change x ^ (p ^ k) ∈ P
      exact hale hk
    obtain ⟨m, hm⟩ := (hPmem _).mp hkP
    refine (hPmem x).mpr ⟨k + m, ?_⟩
    rw [pow_add, pow_mul]
    exact hm
  refine ⟨c₁ + c₂, S₁ ∪ S₂, ?_, ?_⟩
  · intro x hx
    change ∃ k : ℕ, x ^ (p ^ k) ∈ (A : Set K)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS₁ x hx
    · exact (hPmem x).mp (hS2P x hx)
  · intro R hRroot hSR t hMbound α β t' ht'
    have hS1R : ∀ x ∈ S₁, x ∈ R := fun x hx => hSR x (Finset.mem_union_left _ hx)
    have hS2R : ∀ x ∈ S₂, x ∈ R := fun x hx => hSR x (Finset.mem_union_right _ hx)
    have hMR1 : ∀ i j s, s < t + c₂ + c₁ → (M i j).coeff s ∈ R := by
      intro i j s hs
      exact hMbound i j s (by omega)
    have hF1R : ∀ α β s, s < t + c₂ → (F₁ α β).coeff s ∈ R :=
      h₁ R hRroot hS1R (t + c₂) hMR1
    have hMR2 : ∀ i j s, s < t + c₂ → (M i j).coeff s ∈ R := by
      intro i j s hs
      exact hMbound i j s (by omega)
    have hNR : ∀ i j s, s < t + c₂ → ((M * F₁) i j).coeff s ∈ R :=
      coeff_mat_mul_mem_subring R (A := M) (B := F₁) (N := t + c₂)
        (fun i j s hs => hMR2 i j s hs) (fun i j s hs => hF1R i j s hs)
    have hF2R : ∀ α β s, s < t → (F₂ α β).coeff s ∈ R :=
      h₂ R hRroot hS2R t hNR
    have hF1Rt : ∀ α β s, s < t → (F₁ α β).coeff s ∈ R := by
      intro α β s hs
      exact hF1R α β s (by omega)
    exact coeff_mat_mul_mem_subring R (A := F₁) (B := F₂) (N := t)
      (fun i j s hs => hF1Rt i j s hs) (fun i j s hs => hF2R i j s hs) α β t' ht'

/-- **E17p-2t''. Control survives multiplication by a 0/1 matrix** (entries become sums of
entries). -/
theorem CoeffControlled.mul_zeroOne [Algebra (RatFunc Fq) K] {s n a b c : ℕ}
    {M : Matrix (Fin s) (Fin n) (SkewSeries K p)} {E : Matrix (Fin a) (Fin b) (SkewSeries K p)}
    (h : CoeffControlled (Fq := Fq) M E) (D₁ : Matrix (Fin c) (Fin a) (SkewSeries K p))
    (D₂ : Matrix (Fin b) (Fin c) (SkewSeries K p))
    (hD₁ : ∀ i j, D₁ i j = 0 ∨ D₁ i j = 1) (hD₂ : ∀ i j, D₂ i j = 0 ∨ D₂ i j = 1) :
    CoeffControlled (Fq := Fq) M (D₁ * E) ∧ CoeffControlled (Fq := Fq) M (E * D₂) := by
  classical
  obtain ⟨sh, S, hS, hh⟩ := h
  have hsumF : ∀ (m : ℕ) (f : Fin m → SkewSeries K p) (n : ℕ),
      (∑ x : Fin m, f x).coeff n = ∑ x : Fin m, (f x).coeff n := by
    intro m f n
    have h : ∀ s : Finset (Fin m), (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    exact h Finset.univ
  constructor
  · refine ⟨sh, S, hS, fun R hroot hSR t hM α β t' ht' => ?_⟩
    have hcollapse : (D₁ * E) α β = ∑ k : Fin a, if D₁ α k = 0 then 0 else E k β := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hD₁ α k with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcollapse, hsumF a (fun k => if D₁ α k = 0 then 0 else E k β) t']
    refine R.sum_mem fun k _ => ?_
    split_ifs with h0
    · exact R.zero_mem
    · exact hh R hroot hSR t hM k β t' ht'
  · refine ⟨sh, S, hS, fun R hroot hSR t hM α β t' ht' => ?_⟩
    have hcollapse : (E * D₂) α β = ∑ μ : Fin b, if D₂ μ β = 0 then 0 else E α μ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rcases hD₂ μ β with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcollapse, hsumF b (fun μ => if D₂ μ β = 0 then 0 else E α μ) t']
    refine R.sum_mem fun μ _ => ?_
    split_ifs with h0
    · exact R.zero_mem
    · exact hh R hroot hSR t hM α μ t' ht'

/-- **E17p-2s-1. An entry of least order.** A nonzero matrix has an entry `M i j` of order `v`
such that every entry has all coefficients below `v` equal to zero. -/
theorem exists_min_order_entry {s n : ℕ} (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) (hM : M ≠ 0) :
    ∃ i j v, (M i j).HasOrder v ∧ ∀ i' j', ∀ t < v, (M i' j').coeff t = 0 := by
  classical
  have hP : ∃ t, ∃ i j, (M i j).coeff t ≠ 0 := by
    by_contra h
    push_neg at h
    apply hM
    ext i j t
    exact h t i j
  let v := Nat.find hP
  have hv : ∃ i j, (M i j).coeff v ≠ 0 := Nat.find_spec hP
  obtain ⟨i, j, hij⟩ := hv
  refine ⟨i, j, v, ⟨hij, fun t ht => ?_⟩, fun i' j' t ht => ?_⟩
  · by_contra hne
    exact Nat.find_min hP ht ⟨i, j, hne⟩
  · by_contra hne
    exact Nat.find_min hP ht ⟨i', j', hne⟩

/-- **E17p-2s-2. Left divisibility by an entry of least order** (no roots): if `a` has order `v`
and `b` vanishes below `v`, then `b = y * a` (`y = (b τ^{-v}) u^{-1}` with `a = u τ^v`). -/
theorem exists_left_mul_eq {a b : SkewSeries K p} {v : ℕ} (ha : a.HasOrder v)
    (hb : ∀ t < v, b.coeff t = 0) : ∃ y : SkewSeries K p, b = y * a := by
  classical
  have ha0 : a ≠ 0 := fun h => ha.1 (by rw [h]; rfl)
  obtain ⟨u, k, hu, hak, haeq⟩ := exists_isUnit_mul_tau_pow a ha0
  have hkv : k = v := by
    rcases lt_trichotomy k v with h | h | h
    · exact (hak.1 (ha.2 k h)).elim
    · exact h
    · exact (ha.1 (hak.2 v h)).elim
  rw [hkv] at haeq
  let b' : SkewSeries K p := ⟨fun n => b.coeff (n + v)⟩
  have hb_eq : b = b' * tau ^ v := by
    ext m
    by_cases hm : m < v
    · rw [(coeff_mul_tau_pow b' v m).2 m hm]
      exact hb m hm
    · have hmv : m - v + v = m := by omega
      have h := (coeff_mul_tau_pow b' v (m - v)).1
      rw [hmv] at h
      rw [h]
      show b.coeff m = b.coeff (m - v + v)
      rw [hmv]
  obtain ⟨bi, hubi, hbiu⟩ := isUnit_iff_exists.mp hu
  refine ⟨b' * bi, ?_⟩
  rw [hb_eq, haeq]
  calc b' * tau ^ v
      = (b' * (bi * u)) * tau ^ v := by rw [hbiu, mul_one]
    _ = b' * bi * (u * tau ^ v) := by
          rw [← mul_assoc (b' * bi) u (tau ^ v), mul_assoc b' bi u]

/-- **E17p-2s-3. Right divisibility** (needs roots): `b = a * z` under the same hypotheses
(`z = u^{-1} (τ^{-v} b)`, and `τ^{-v} b` is a series as `K` is perfect). -/
theorem exists_right_mul_eq [PerfectRing K p] {a b : SkewSeries K p} {v : ℕ} (ha : a.HasOrder v)
    (hb : ∀ t < v, b.coeff t = 0) : ∃ z : SkewSeries K p, b = a * z := by
  classical
  have ha0 : a ≠ 0 := fun h => ha.1 (by rw [h]; rfl)
  obtain ⟨u, k, hu, hak, haeq⟩ := exists_isUnit_mul_tau_pow a ha0
  have hkv : k = v := by
    rcases lt_trichotomy k v with h | h | h
    · exact (hak.1 (ha.2 k h)).elim
    · exact h
    · exact (ha.1 (hak.2 v h)).elim
  rw [hkv] at haeq
  let d : SkewSeries K p := ⟨fun n => b.coeff (n + v)⟩
  have hb_eq : b = d * tau ^ v := by
    ext m
    by_cases hm : m < v
    · rw [(coeff_mul_tau_pow d v m).2 m hm]
      exact hb m hm
    · have hmv : m - v + v = m := by omega
      have h := (coeff_mul_tau_pow d v (m - v)).1
      rw [hmv] at h
      rw [h]
      show b.coeff m = b.coeff (m - v + v)
      rw [hmv]
  obtain ⟨bi, hubi, hbiu⟩ := isUnit_iff_exists.mp hu
  let w : SkewSeries K p := bi * d
  let z : SkewSeries K p :=
    ⟨fun n => (iterateFrobeniusEquiv K p v).symm (w.coeff n)⟩
  have hfrob : frobTwist v z = w := by
    ext n
    change iterateFrobeniusEquiv K p v ((iterateFrobeniusEquiv K p v).symm (w.coeff n)) = w.coeff n
    exact (iterateFrobeniusEquiv K p v).apply_symm_apply (w.coeff n)
  have hright : u * tau ^ v * z = d * tau ^ v := by
    calc u * tau ^ v * z = u * (tau ^ v * z) := by rw [mul_assoc]
      _ = u * (frobTwist v z * tau ^ v) := by rw [tau_pow_mul]
      _ = (u * frobTwist v z) * tau ^ v := by rw [← mul_assoc]
      _ = (u * (bi * d)) * tau ^ v := by rw [hfrob]
      _ = ((u * bi) * d) * tau ^ v := by rw [mul_assoc u bi d]
      _ = d * tau ^ v := by rw [hubi, one_mul]
  refine ⟨z, ?_⟩
  rw [hb_eq, haeq, hright]

/-- **E17p-2s-4. Constant 0/1 matrices are controlled by anything** (permutations, identity). -/
theorem coeffControlled_zeroOne [Algebra (RatFunc Fq) K] {s n a b : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) (D : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (hD : ∀ i j, D i j = 0 ∨ D i j = 1) : CoeffControlled (Fq := Fq) M D := by
  classical
  refine ⟨0, ∅, by simp, fun R _ _ t _ α β t' _ => ?_⟩
  rcases hD α β with h | h
  · simp [h]
  · rw [h, SkewSeries.coeff_one]
    by_cases h0 : t' = 0
    · simp [h0, R.one_mem]
    · simp [h0, R.zero_mem]

/-- Coefficient formula for a product, isolating the term with left factor of index `0`. -/
theorem coeff_mul_eq_zero_add_sum (a b : SkewSeries K p) (n : ℕ) :
    (a * b).coeff n = a.coeff 0 * b.coeff n +
      ∑ i ∈ Finset.range n, a.coeff (i + 1) * (b.coeff (n - (i + 1))) ^ (p ^ (i + 1)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a.coeff i * b.coeff j ^ (p ^ i)) n]
  rw [Finset.sum_range_succ' (f := fun i => a.coeff i * b.coeff (n - i) ^ (p ^ i)) n]
  rw [add_comm]
  simp only [Nat.sub_zero, pow_zero, pow_one]

/-- Coefficients of a right inverse are controlled by those of the factor: if `R` contains the
inverse constant coefficient of `u` and the coefficients of `u` of index `≤ n`, it contains the
coefficients of a right inverse `v` of `u` up to index `n`. -/
theorem coeff_inv_mem_subring (R : Subring K) {u v : SkewSeries K p} (huv : u * v = 1)
    (hu0 : (u.coeff 0)⁻¹ ∈ R) :
    ∀ n, (∀ i, 1 ≤ i → i ≤ n → u.coeff i ∈ R) → v.coeff n ∈ R := by
  have huv0 : u.coeff 0 * v.coeff 0 = 1 := by
    have h := congrArg (fun s : SkewSeries K p => s.coeff 0) huv
    rw [coeff_mul_eq_zero_add_sum, Finset.range_zero, Finset.sum_empty, add_zero,
      coeff_one] at h
    simpa using h
  have hu0ne : u.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at huv0
    exact zero_ne_one huv0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hu
    cases n with
    | zero =>
      have hv0 : v.coeff 0 = (u.coeff 0)⁻¹ := by
        have h := congrArg (fun x : K => (u.coeff 0)⁻¹ * x) huv0
        rw [mul_one] at h
        rw [← h, ← mul_assoc, inv_mul_cancel₀ hu0ne, one_mul]
      rw [hv0]
      exact hu0
    | succ k =>
      have hcoeff : u.coeff 0 * v.coeff (k + 1) +
          ∑ i ∈ Finset.range (k + 1),
            u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1)) = 0 := by
        have h := congrArg (fun s : SkewSeries K p => s.coeff (k + 1)) huv
        rw [coeff_mul_eq_zero_add_sum, coeff_one] at h
        have hsum : (∑ i ∈ Finset.range (k + 1),
            u.coeff (i + 1) * (v.coeff (k + 1 - (i + 1))) ^ (p ^ (i + 1))) =
            ∑ i ∈ Finset.range (k + 1),
              u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show k + 1 - (i + 1) = k - i by omega]
        rw [hsum] at h
        simpa using h
      have hS : (∑ i ∈ Finset.range (k + 1),
          u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1))) ∈ R := by
        refine R.sum_mem fun i hi => ?_
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        have h1 : u.coeff (i + 1) ∈ R := hu (i + 1) (by omega) (by omega)
        have h2 : v.coeff (k - i) ∈ R :=
          ih (k - i) (by omega) (fun j hj1 hj2 => hu j hj1 (by omega))
        exact R.mul_mem h1 (R.pow_mem h2 _)
      have hv : v.coeff (k + 1) =
          -((u.coeff 0)⁻¹ * ∑ i ∈ Finset.range (k + 1),
            u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1))) := by
        have hmul : u.coeff 0 * v.coeff (k + 1) =
            -(∑ i ∈ Finset.range (k + 1),
              u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1))) :=
          eq_neg_of_add_eq_zero_left hcoeff
        calc v.coeff (k + 1) = (u.coeff 0)⁻¹ * (u.coeff 0 * v.coeff (k + 1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hu0ne, one_mul]
          _ = (u.coeff 0)⁻¹ * (-(∑ i ∈ Finset.range (k + 1),
                u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1)))) := by rw [hmul]
          _ = -((u.coeff 0)⁻¹ * ∑ i ∈ Finset.range (k + 1),
                u.coeff (i + 1) * (v.coeff (k - i)) ^ (p ^ (i + 1))) := by ring
      rw [hv]
      exact R.neg_mem (R.mul_mem hu0 hS)

/-- **E17p-2s-5. The left elimination matrix is controlled.** For a pivot `M i j` of least order
and `i' ≠ i`, the row-addition matrix `1 − y·E_{i'i}` with `M i' j = y * M i j` (E17p-2s-2) is
controlled by `M` (coefficients of `y` come from those of `M i' j` and of `u^{-1}`, whose
recursion only divides by `u₀`; put `u₀⁻¹` into `S`, shift `v + 1`). -/
theorem left_elim_controlled [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) (i₀ i' : Fin s) (j₀ : Fin n) (hii : i' ≠ i₀) (v : ℕ) (hv : (M i₀ j₀).HasOrder v)
    (hmin : ∀ i'' j'', ∀ t < v, (M i'' j'').coeff t = 0) :
    ∃ y : SkewSeries K p, M i' j₀ = y * M i₀ j₀ ∧
      CoeffControlled (Fq := Fq) M (1 - Matrix.single i' i₀ y) := by
  classical
  let a : SkewSeries K p := M i₀ j₀
  let b : SkewSeries K p := M i' j₀
  have ha0 : a.coeff v ≠ 0 := hv.1
  let u : SkewSeries K p := ⟨fun n => a.coeff (n + v)⟩
  have hu_coeff : ∀ n, u.coeff n = a.coeff (n + v) := fun n => rfl
  have hua : a = u * tau ^ v := by
    ext m
    by_cases hm : m < v
    · rw [(coeff_mul_tau_pow u v 0).2 m hm, hv.2 m hm]
    · have hmv : m - v + v = m := by omega
      have h := (coeff_mul_tau_pow u v (m - v)).1
      rw [hmv] at h
      rw [h]
      change a.coeff m = a.coeff (m - v + v)
      rw [hmv]
  let c : SkewSeries K p := ⟨fun n => b.coeff (n + v)⟩
  have hcb : b = c * tau ^ v := by
    ext m
    by_cases hm : m < v
    · rw [(coeff_mul_tau_pow c v 0).2 m hm, hmin i' j₀ m hm]
    · have hmv : m - v + v = m := by omega
      have h := (coeff_mul_tau_pow c v (m - v)).1
      rw [hmv] at h
      rw [h]
      change b.coeff m = b.coeff (m - v + v)
      rw [hmv]
  have hu_unit : IsUnit u :=
    SkewSeries.isUnit_of_coeff_zero_ne_zero u (by simpa [u] using ha0)
  obtain ⟨uInv, hu_mul, huInv_mul⟩ := isUnit_iff_exists.mp hu_unit
  let y : SkewSeries K p := c * uInv
  have hyu : y * u = c := by
    simp only [y]
    rw [mul_assoc, huInv_mul, mul_one]
  have hya : b = y * a := by
    calc b = c * tau ^ v := hcb
      _ = (y * u) * tau ^ v := by rw [hyu]
      _ = y * (u * tau ^ v) := by rw [mul_assoc]
      _ = y * a := by rw [← hua]
  refine ⟨y, hya, ?_⟩
  refine ⟨v, {((M i₀ j₀).coeff v)⁻¹}, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨0, ?_⟩
    have hmem : (M i₀ j₀).coeff v ∈
        IntermediateField.adjoin (RatFunc Fq)
          {y : K | ∃ i j t, y = (M i j).coeff t} :=
      IntermediateField.subset_adjoin (RatFunc Fq) _ ⟨i₀, j₀, v, rfl⟩
    have hinv := IntermediateField.inv_mem
      (IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t}) hmem
    simpa using hinv
  · intro R hRroot hSR t hMbound α β t' ht'
    have hu0mem : (u.coeff 0)⁻¹ ∈ R := by
      have h := hSR ((M i₀ j₀).coeff v)⁻¹ (Finset.mem_singleton_self _)
      simpa [u, a] using h
    have hc_mem : ∀ s < t, c.coeff s ∈ R := by
      intro s hs
      have hbound : s + v < t + v := by omega
      have := hMbound i' j₀ (s + v) hbound
      change b.coeff (s + v) ∈ R
      exact this
    have huInv_mem : ∀ s < t, uInv.coeff s ∈ R := by
      intro s hs
      refine coeff_inv_mem_subring R hu_mul hu0mem s ?_
      intro i hi1 hi2
      have hbound : i + v < t + v := by omega
      have hmem := hMbound i₀ j₀ (i + v) hbound
      change a.coeff (i + v) ∈ R
      exact hmem
    have hy_mem : ∀ s < t, (c * uInv).coeff s ∈ R :=
      coeff_mul_mem_subring R hc_mem huInv_mem
    have hy_coeff : ∀ s < t, y.coeff s ∈ R := hy_mem
    by_cases hpair : α = i' ∧ β = i₀
    · obtain ⟨hα, hβ⟩ := hpair
      rw [hα, hβ]
      have hEeq : (1 - Matrix.single i' i₀ y) i' i₀ = -y := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
        simp [hii]
      rw [hEeq, coeff_neg]
      exact R.neg_mem (hy_coeff t' ht')
    · have hpair' : ¬(i' = α ∧ i₀ = β) := fun h => hpair ⟨h.1.symm, h.2.symm⟩
      have hEeq : (1 - Matrix.single i' i₀ y) α β =
          if α = β then (1 : SkewSeries K p) else 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, if_neg hpair', sub_zero]
      rw [hEeq]
      by_cases hab : α = β
      · rw [if_pos hab]
        by_cases ht0 : t' = 0
        · subst ht0
          rw [coeff_one]
          simp [R.one_mem]
        · rw [coeff_one, if_neg ht0]
          exact R.zero_mem
      · rw [if_neg hab, coeff_zero]
        exact R.zero_mem

/-- Iterated Frobenius inverse images stay in a subring closed under `p`-th roots. -/
theorem inv_iterateFrobeniusEquiv_mem_subring [PerfectRing K p] (R : Subring K)
    (hRroot : ∀ x : K, x ^ p ∈ R → x ∈ R) (k : ℕ) {x : K} (hx : x ∈ R) :
    (iterateFrobeniusEquiv K p k).symm x ∈ R := by
  induction k generalizing x with
  | zero =>
      simpa using hx
  | succ k ih =>
      have hw : (iterateFrobeniusEquiv K p k).symm x ∈ R := ih hx
      have hEq : ((iterateFrobeniusEquiv K p (k + 1)).symm x) ^ p =
          (iterateFrobeniusEquiv K p k).symm x := by
        apply (iterateFrobeniusEquiv K p k).injective
        have e_formula : ∀ y : K, (iterateFrobeniusEquiv K p (k + 1)) y =
            ((iterateFrobeniusEquiv K p k) y) ^ p := by
          intro y
          simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_succ, pow_mul]
        have hleft : (iterateFrobeniusEquiv K p k)
            (((iterateFrobeniusEquiv K p (k + 1)).symm x) ^ p) =
            ((iterateFrobeniusEquiv K p k)
              ((iterateFrobeniusEquiv K p (k + 1)).symm x)) ^ p := by
          simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
          rw [← pow_mul, ← pow_mul, mul_comm p (p ^ k)]
        have hk1 : ((iterateFrobeniusEquiv K p k)
            ((iterateFrobeniusEquiv K p (k + 1)).symm x)) ^ p = x := by
          rw [← e_formula, (iterateFrobeniusEquiv K p (k + 1)).apply_symm_apply]
        rw [hleft, hk1, (iterateFrobeniusEquiv K p k).apply_symm_apply]
      apply hRroot
      rw [hEq]
      exact hw

/-- **E17p-2s-6. The right elimination matrix is controlled** (mirror of E17p-2s-5, `PerfectRing`;
roots are allowed by control). -/
theorem right_elim_controlled [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) (i₀ : Fin s) (j₀ j' : Fin n) (hjj : j' ≠ j₀)
    (v : ℕ) (hv : (M i₀ j₀).HasOrder v) (hmin : ∀ i'' j'', ∀ t < v, (M i'' j'').coeff t = 0) :
    ∃ z : SkewSeries K p, M i₀ j' = M i₀ j₀ * z ∧
      CoeffControlled (Fq := Fq) M (1 - Matrix.single j₀ j' z) := by
  classical
  let a : SkewSeries K p := M i₀ j₀
  let b : SkewSeries K p := M i₀ j'
  have ha0 : a.coeff v ≠ 0 := hv.1
  let u : SkewSeries K p := ⟨fun n => a.coeff (n + v)⟩
  have hu_coeff : ∀ n, u.coeff n = a.coeff (n + v) := fun n => rfl
  have hua : a = u * tau ^ v := by
    ext m
    by_cases hm : m < v
    · rw [(coeff_mul_tau_pow u v 0).2 m hm, hv.2 m hm]
    · have hmv : m - v + v = m := by omega
      have h := (coeff_mul_tau_pow u v (m - v)).1
      rw [hmv] at h
      rw [h]
      change a.coeff m = a.coeff (m - v + v)
      rw [hmv]
  let c : SkewSeries K p := ⟨fun n => b.coeff (n + v)⟩
  have hcb : b = c * tau ^ v := by
    ext m
    by_cases hm : m < v
    · rw [(coeff_mul_tau_pow c v 0).2 m hm, hmin i₀ j' m hm]
    · have hmv : m - v + v = m := by omega
      have h := (coeff_mul_tau_pow c v (m - v)).1
      rw [hmv] at h
      rw [h]
      change b.coeff m = b.coeff (m - v + v)
      rw [hmv]
  have hu_unit : IsUnit u :=
    SkewSeries.isUnit_of_coeff_zero_ne_zero u (by simpa [u] using ha0)
  obtain ⟨uInv, hu_mul, huInv_mul⟩ := isUnit_iff_exists.mp hu_unit
  let w : SkewSeries K p := uInv * c
  let z : SkewSeries K p := ⟨fun n => (iterateFrobeniusEquiv K p v).symm (w.coeff n)⟩
  have hfz : frobTwist v z = w := by
    ext n
    change ((iterateFrobeniusEquiv K p v).symm (w.coeff n)) ^ (p ^ v) = w.coeff n
    have h := (iterateFrobeniusEquiv K p v).apply_symm_apply (w.coeff n)
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
    exact h
  have huw : u * w = c := by
    simp only [w]
    rw [← mul_assoc, hu_mul, one_mul]
  have haz : a * z = b := by
    calc a * z = (u * tau ^ v) * z := by rw [hua]
      _ = u * (tau ^ v * z) := by rw [mul_assoc]
      _ = u * (frobTwist v z * tau ^ v) := by rw [tau_pow_mul]
      _ = u * (w * tau ^ v) := by rw [hfz]
      _ = (u * w) * tau ^ v := (mul_assoc u w (tau ^ v)).symm
      _ = c * tau ^ v := by rw [huw]
      _ = b := hcb.symm
  refine ⟨z, haz.symm, ?_⟩
  refine ⟨v, {(a.coeff v)⁻¹}, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨0, ?_⟩
    have hmem : (M i₀ j₀).coeff v ∈
        IntermediateField.adjoin (RatFunc Fq)
          {y : K | ∃ i j t, y = (M i j).coeff t} :=
      IntermediateField.subset_adjoin (RatFunc Fq) _ ⟨i₀, j₀, v, rfl⟩
    have hinv := IntermediateField.inv_mem
      (IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t}) hmem
    simpa [a] using hinv
  · intro R hRroot hSR t hMbound α β t' ht'
    have hu0mem : (u.coeff 0)⁻¹ ∈ R := by
      have h := hSR (a.coeff v)⁻¹ (Finset.mem_singleton_self _)
      simpa [u, a] using h
    have hc_mem : ∀ s < t, c.coeff s ∈ R := by
      intro s hs
      have hbound : s + v < t + v := by omega
      have := hMbound i₀ j' (s + v) hbound
      change b.coeff (s + v) ∈ R
      exact this
    have huInv_mem : ∀ s < t, uInv.coeff s ∈ R := by
      intro s hs
      refine coeff_inv_mem_subring R hu_mul hu0mem s ?_
      intro i hi1 hi2
      have hbound : i + v < t + v := by omega
      have hmem := hMbound i₀ j₀ (i + v) hbound
      change a.coeff (i + v) ∈ R
      exact hmem
    have hw_mem : ∀ s < t, w.coeff s ∈ R :=
      coeff_mul_mem_subring R huInv_mem hc_mem
    have hz_mem : ∀ s < t, z.coeff s ∈ R := by
      intro s hs
      exact inv_iterateFrobeniusEquiv_mem_subring R hRroot v (hw_mem s hs)
    by_cases hpair : α = j₀ ∧ β = j'
    · obtain ⟨hα, hβ⟩ := hpair
      rw [hα, hβ]
      have hEeq : (1 - Matrix.single j₀ j' z) j₀ j' = -z := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
        simp [Ne.symm hjj]
      rw [hEeq, coeff_neg]
      exact R.neg_mem (hz_mem t' ht')
    · have hpair' : ¬(j₀ = α ∧ j' = β) := fun h => hpair ⟨h.1.symm, h.2.symm⟩
      have hEeq : (1 - Matrix.single j₀ j' z) α β =
          if α = β then (1 : SkewSeries K p) else 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, if_neg hpair', sub_zero]
      rw [hEeq]
      by_cases hab : α = β
      · rw [if_pos hab]
        by_cases ht0 : t' = 0
        · subst ht0
          rw [coeff_one]
          simp [R.one_mem]
        · rw [coeff_one, if_neg ht0]
          exact R.zero_mem
      · rw [if_neg hab, coeff_zero]
        exact R.zero_mem

/-- `diag(1, E₁)` as an `(s+1) × (s+1)` matrix. -/
def blockOne {s : ℕ} (E₁ : Matrix (Fin s) (Fin s) (SkewSeries K p)) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p) :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => E₁ i' j') j) i

/-- **E17p-2s-7a. Block matrices: products and control.** `diag(1,E₁) diag(1,E₁') = diag(1, E₁E₁')`,
and control of `E₁` by the lower rows of `M` gives control of `diag(1, E₁)` by `M`. -/
theorem blockOne_mul_and_controlled [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p)) (E₁ E₂ : Matrix (Fin s) (Fin s) (SkewSeries K p))
    (h : CoeffControlled (Fq := Fq) (M.submatrix Fin.succ id) E₁) :
    blockOne E₁ * blockOne E₂ = blockOne (E₁ * E₂) ∧ CoeffControlled (Fq := Fq) M (blockOne E₁) := by
  constructor
  · ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
  · obtain ⟨sh, S, hS, hh⟩ := h
    have hS' : ∀ x ∈ S, ∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t} := by
      intro x hx
      obtain ⟨k, hk⟩ := hS x hx
      refine ⟨k, ?_⟩
      refine IntermediateField.adjoin.mono (RatFunc Fq) _ _ ?_ hk
      rintro y ⟨i, j, t, rfl⟩
      exact ⟨i.succ, j, t, rfl⟩
    refine ⟨sh, S, hS', fun R hroot hSR t hM α β t' ht' => ?_⟩
    refine Fin.cases ?_ (fun i' => ?_) α
    · refine Fin.cases ?_ (fun j' => ?_) β
      · change ((1 : SkewSeries K p)).coeff t' ∈ R
        rw [SkewSeries.coeff_one]
        by_cases h0 : t' = 0
        · simp [h0, R.one_mem]
        · simp [h0, R.zero_mem]
      · change ((0 : SkewSeries K p)).coeff t' ∈ R
        simp
    · refine Fin.cases ?_ (fun j' => ?_) β
      · change ((0 : SkewSeries K p)).coeff t' ∈ R
        simp
      · change (E₁ i' j').coeff t' ∈ R
        exact hh R hroot hSR t (fun i j t'' ht'' => hM i.succ j t'' ht'') i' j' t' ht'

/-- **E17p-2s-7b. Lower rows of `diag(1,E₁) M`.** Row `0` is unchanged and rows `i+1` are those of
`E₁ (rows 1..s of M)`. -/
theorem blockOne_mul_rows {s n : ℕ} (M : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p))
    (E₁ : Matrix (Fin s) (Fin s) (SkewSeries K p)) :
    (∀ j, (blockOne E₁ * M) 0 j = M 0 j) ∧
      ∀ (i : Fin s) j, (blockOne E₁ * M) i.succ j = (E₁ * M.submatrix Fin.succ id) i j := by
  constructor
  · intro j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockOne]
  · intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
    simp [blockOne, Matrix.submatrix_apply]

/-- **E17p-2s-8a. Right block matrices: products and control.** `diag(1,F₁) diag(1,F₂) =
diag(1, F₁F₂)`, and control of `F₁` by the right columns of `M` gives control of `diag(1,F₁)`. -/
theorem blockOne_mul_and_controlled_right [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p)) (F₁ F₂ : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (h : CoeffControlled (Fq := Fq) (M.submatrix id Fin.succ) F₁) :
    blockOne F₁ * blockOne F₂ = blockOne (F₁ * F₂) ∧ CoeffControlled (Fq := Fq) M (blockOne F₁) := by
  constructor
  · ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
  · obtain ⟨sh, S, hS, hh⟩ := h
    have hS' : ∀ x ∈ S, ∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t} := by
      intro x hx
      obtain ⟨k, hk⟩ := hS x hx
      refine ⟨k, ?_⟩
      refine IntermediateField.adjoin.mono (RatFunc Fq) _ _ ?_ hk
      rintro y ⟨i, j, t, rfl⟩
      exact ⟨i, Fin.succ j, t, rfl⟩
    refine ⟨sh, S, hS', fun R hroot hSR t hM α β t' ht' => ?_⟩
    refine Fin.cases ?_ (fun i' => ?_) α
    · refine Fin.cases ?_ (fun j' => ?_) β
      · change ((1 : SkewSeries K p)).coeff t' ∈ R
        rw [SkewSeries.coeff_one]
        by_cases h0 : t' = 0
        · simp [h0, R.one_mem]
        · simp [h0, R.zero_mem]
      · change ((0 : SkewSeries K p)).coeff t' ∈ R
        simp
    · refine Fin.cases ?_ (fun j' => ?_) β
      · change ((0 : SkewSeries K p)).coeff t' ∈ R
        simp
      · change (F₁ i' j').coeff t' ∈ R
        exact hh R hroot hSR t (fun i j t'' ht'' => hM i j.succ t'' ht'') i' j' t' ht'

/-- **E17p-2s-8b. Columns of `M diag(1,F₁)`.** Column `0` is unchanged and columns `j+1` are those
of `(columns 1..n of M) F₁`. -/
theorem mul_blockOne_cols {s n : ℕ} (M : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p))
    (F₁ : Matrix (Fin n) (Fin n) (SkewSeries K p)) :
    (∀ i, (M * blockOne F₁) i 0 = M i 0) ∧
      ∀ i (j : Fin n), (M * blockOne F₁) i j.succ = (M.submatrix id Fin.succ * F₁) i j := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockOne]
  · intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
    simp [blockOne, Matrix.submatrix_apply]

/-- **E17p-2s-9. Kernel property from a pivot row/column.** (left) If row `0` of `N` has a nonzero
entry in column `j`, the other rows vanish there, and `L N = 0`, then column `0` of `L` vanishes.
(right) If column `0` of `N` has a nonzero entry in row `i`, the other columns vanish there, and
`N R = 0`, then row `0` of `R` vanishes. (`D` has no zero divisors, `ι` injective.) -/
theorem kernel_pivot_zero {s n a : ℕ} (N : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p)) (j : Fin n)
    (hj : N 0 j ≠ 0) (hcol : ∀ i : Fin (s + 1), i ≠ 0 → N i j = 0)
    (L : Matrix (Fin a) (Fin (s + 1)) (SkewSeries K p)) (hL : L * N = 0) : ∀ α, L α 0 = 0 := by
  classical
  intro α
  have hs : ∑ k : Fin (s + 1), L α k * N k j = L α 0 * N 0 j := by
    refine Finset.sum_eq_single 0 (fun k _ hk => ?_) (fun h0 => ?_)
    · rw [hcol k hk, mul_zero]
    · exact absurd (Finset.mem_univ 0) h0
  have h : (L * N) α j = 0 := by rw [hL]; simp
  rw [Matrix.mul_apply, hs] at h
  exact (mul_eq_zero.mp h).resolve_right hj

theorem kernel_pivot_zero_right {s n a : ℕ} (N : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p))
    (i : Fin s) (hi : N i 0 ≠ 0) (hrow : ∀ j : Fin (n + 1), j ≠ 0 → N i j = 0)
    (R : Matrix (Fin (n + 1)) (Fin a) (SkewSeries K p)) (hR : N * R = 0) : ∀ β, R 0 β = 0 := by
  classical
  intro β
  have hs : ∑ k : Fin (n + 1), N i k * R k β = N i 0 * R 0 β := by
    refine Finset.sum_eq_single 0 (fun k _ hk => ?_) (fun h0 => ?_)
    · rw [hrow k hk, zero_mul]
    · exact absurd (Finset.mem_univ 0) h0
  have h : (N * R) i β = 0 := by rw [hR]; simp
  rw [Matrix.mul_apply, hs] at h
  exact (mul_eq_zero.mp h).resolve_left hi

/-- `blockOne` is multiplicative. -/
theorem blockOne_mul_same {s : ℕ} (A B : Matrix (Fin s) (Fin s) (SkewSeries K p)) :
    blockOne A * blockOne B = blockOne (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `blockOne` of the identity matrix is the identity. -/
theorem blockOne_one {s : ℕ} :
    blockOne (1 : Matrix (Fin s) (Fin s) (SkewSeries K p)) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockOne, Matrix.one_apply]
    · simp [blockOne, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockOne, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero i')]
    · simp [blockOne, Matrix.one_apply]

/-- **E17p-2s-7. Extending a left echelon form by a pivot row.** If row `0` of `M` has a nonzero
entry in column `j` and the other rows vanish in column `j`, an echelon form (with kernel property
and control, as in E17p-2a) of the rows `1..s` extends to one of `M` (block matrix
`diag(1, E₁)`; row `0` is independent of the others because of column `j`). *asm*: E17p-2s-7a/b,
E17p-2s-9 (kernel property). -/
theorem left_echelon_extend [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p)) (j : Fin n) (hj : M 0 j ≠ 0)
    (hcol : ∀ i : Fin (s + 1), i ≠ 0 → M i j = 0)
    (E₁ E₁' : Matrix (Fin s) (Fin s) (SkewSeries K p)) (r : ℕ) (hE : E₁ * E₁' = 1)
    (hE' : E₁' * E₁ = 1)
    (hzero : ∀ i : Fin s, r ≤ i.val → ∀ j', (E₁ * M.submatrix Fin.succ id) i j' = 0)
    (hker : ∀ (a : ℕ) (L : Matrix (Fin a) (Fin s) (SkewSeries K p)),
      L * M.submatrix Fin.succ id = 0 → ∀ α (i : Fin s), i.val < r → (L * E₁') α i = 0)
    (hctrl : CoeffControlled (Fq := Fq) (M.submatrix Fin.succ id) E₁) :
    ∃ (E E' : Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p)), E * E' = 1 ∧ E' * E = 1 ∧
      (∀ i : Fin (s + 1), r + 1 ≤ i.val → ∀ j', (E * M) i j' = 0) ∧
      (∀ (a : ℕ) (L : Matrix (Fin a) (Fin (s + 1)) (SkewSeries K p)), L * M = 0 →
        ∀ α (i : Fin (s + 1)), i.val < r + 1 → (L * E') α i = 0) ∧
      CoeffControlled (Fq := Fq) M E := by
  classical
  refine ⟨blockOne E₁, blockOne E₁', ?_, ?_, ?_, ?_, ?_⟩
  · rw [blockOne_mul_same, hE]
    exact blockOne_one
  · rw [blockOne_mul_same, hE']
    exact blockOne_one
  · intro i hi j'
    revert hi
    refine Fin.cases ?_ (fun k => ?_) i
    · intro hi
      exfalso
      simp at hi
    · intro hi
      rw [(blockOne_mul_rows M E₁).2 k j']
      exact hzero k (by simp only [Fin.val_succ] at hi; omega) j'
  · intro a L hL α i hi
    let N : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p) := blockOne E₁ * M
    have hN0j : N 0 j ≠ 0 := by
      change (blockOne E₁ * M) 0 j ≠ 0
      rw [(blockOne_mul_rows M E₁).1 j]
      exact hj
    have hNcol : ∀ i : Fin (s + 1), i ≠ 0 → N i j = 0 := by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · intro hi
        exact absurd rfl hi
      · intro _
        change (blockOne E₁ * M) k.succ j = 0
        rw [(blockOne_mul_rows M E₁).2 k j]
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hsub : M.submatrix Fin.succ id l j = 0 := by
          change M l.succ j = 0
          exact hcol l.succ (Fin.succ_ne_zero l)
        rw [hsub, mul_zero]
    have hE'E : blockOne E₁' * blockOne E₁ = 1 := by
      rw [blockOne_mul_same, hE']
      exact blockOne_one
    have hLE'N : (L * blockOne E₁') * N = 0 := by
      calc (L * blockOne E₁') * N = ((L * blockOne E₁') * blockOne E₁) * M := by
            dsimp only [N]
            rw [← Matrix.mul_assoc (L * blockOne E₁') (blockOne E₁) M]
        _ = (L * (blockOne E₁' * blockOne E₁)) * M := by
            rw [Matrix.mul_assoc L (blockOne E₁') (blockOne E₁)]
        _ = L * M := by rw [hE'E, Matrix.mul_one]
        _ = 0 := hL
    have hcolLE' : ∀ α', (L * blockOne E₁') α' 0 = 0 :=
      kernel_pivot_zero N j hN0j hNcol (L * blockOne E₁') hLE'N
    have hL0 : ∀ α', L α' 0 = 0 := by
      intro α'
      have h := hcolLE' α'
      have hentry : (L * blockOne E₁') α' 0 = L α' 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [blockOne]
      rw [← hentry]
      exact h
    revert hi
    refine Fin.cases ?_ (fun k => ?_) i
    · intro _
      exact hcolLE' α
    · intro hi
      have hklt : k.val < r := by
        simp only [Fin.val_succ] at hi
        omega
      let Lrest : Matrix (Fin a) (Fin s) (SkewSeries K p) := L.submatrix id Fin.succ
      have hLrestM : Lrest * M.submatrix Fin.succ id = 0 := by
        refine Matrix.ext fun α' j' => ?_
        rw [Matrix.zero_apply]
        have h0 : (L * M) α' j' = 0 := by rw [hL]; simp
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at h0
        simp only [hL0 α', zero_mul, zero_add] at h0
        have hsum : (Lrest * M.submatrix Fin.succ id) α' j' =
            ∑ l : Fin s, L α' l.succ * M l.succ j' := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [Lrest, Matrix.submatrix_apply]
        rw [hsum]
        exact h0
      have hkres := hker a Lrest hLrestM α k hklt
      have hentry : (L * blockOne E₁') α k.succ = (Lrest * E₁') α k := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Lrest, Matrix.mul_apply, Matrix.submatrix_apply]
        simp [blockOne]
      rw [hentry]
      exact hkres
  · exact (blockOne_mul_and_controlled M E₁ E₁' hctrl).2

/-- **E17p-2s-8. Extending a right echelon form by a pivot column** (mirror of E17p-2s-7).
*asm*: E17p-2s-8a/b, E17p-2s-9 (right). -/
theorem right_echelon_extend [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p)) (i : Fin s) (hi : M i 0 ≠ 0)
    (hrow : ∀ j : Fin (n + 1), j ≠ 0 → M i j = 0)
    (F₁ F₁' : Matrix (Fin n) (Fin n) (SkewSeries K p)) (r : ℕ) (hF : F₁ * F₁' = 1)
    (hF' : F₁' * F₁ = 1)
    (hzero : ∀ j : Fin n, r ≤ j.val → ∀ i', (M.submatrix id Fin.succ * F₁) i' j = 0)
    (hker : ∀ (a : ℕ) (R : Matrix (Fin n) (Fin a) (SkewSeries K p)),
      M.submatrix id Fin.succ * R = 0 → ∀ (j : Fin n) β, j.val < r → (F₁' * R) j β = 0)
    (hctrl : CoeffControlled (Fq := Fq) (M.submatrix id Fin.succ) F₁) :
    ∃ (F F' : Matrix (Fin (n + 1)) (Fin (n + 1)) (SkewSeries K p)), F * F' = 1 ∧ F' * F = 1 ∧
      (∀ j : Fin (n + 1), r + 1 ≤ j.val → ∀ i', (M * F) i' j = 0) ∧
      (∀ (a : ℕ) (R : Matrix (Fin (n + 1)) (Fin a) (SkewSeries K p)), M * R = 0 →
        ∀ (j : Fin (n + 1)) β, j.val < r + 1 → (F' * R) j β = 0) ∧
      CoeffControlled (Fq := Fq) M F := by
  classical
  refine ⟨blockOne F₁, blockOne F₁', ?_, ?_, ?_, ?_, ?_⟩
  · rw [blockOne_mul_same, hF]
    exact blockOne_one
  · rw [blockOne_mul_same, hF']
    exact blockOne_one
  · intro j hi i'
    revert hi
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hi
      exfalso
      simp at hi
    · intro hi
      rw [(mul_blockOne_cols M F₁).2 i' k]
      exact hzero k (by simp only [Fin.val_succ] at hi; omega) i'
  · intro a R hR j β hj
    let N : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p) := M * blockOne F₁
    have hN0 : N i 0 ≠ 0 := by
      dsimp only [N]
      rw [(mul_blockOne_cols M F₁).1 i]
      exact hi
    have hNrow : ∀ j' : Fin (n + 1), j' ≠ 0 → N i j' = 0 := by
      intro j'
      refine Fin.cases ?_ (fun k => ?_) j'
      · intro hne
        exact absurd rfl hne
      · intro _
        dsimp only [N]
        rw [(mul_blockOne_cols M F₁).2 i k]
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hsub : M.submatrix id Fin.succ i l = 0 := by
          change M i l.succ = 0
          exact hrow l.succ (Fin.succ_ne_zero l)
        rw [hsub, zero_mul]
    have hFF' : blockOne F₁ * blockOne F₁' = 1 := by
      rw [blockOne_mul_same, hF]
      exact blockOne_one
    have hNB : N * blockOne F₁' = M := by
      dsimp only [N]
      rw [Matrix.mul_assoc, hFF', Matrix.mul_one]
    have hNR : N * (blockOne F₁' * R) = 0 := by
      rw [← Matrix.mul_assoc N (blockOne F₁') R, hNB, hR]
    have hrowF'R : ∀ β', (blockOne F₁' * R) 0 β' = 0 :=
      kernel_pivot_zero_right N i hN0 hNrow (blockOne F₁' * R) hNR
    have hR0 : ∀ β', R 0 β' = 0 := by
      intro β'
      have h := hrowF'R β'
      have hentry : (blockOne F₁' * R) 0 β' = R 0 β' := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [blockOne]
      rw [← hentry]
      exact h
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro _
      exact hrowF'R β
    · intro hj
      have hklt : k.val < r := by
        simp only [Fin.val_succ] at hj
        omega
      let Rrest : Matrix (Fin n) (Fin a) (SkewSeries K p) := R.submatrix Fin.succ id
      have hMRrest : M.submatrix id Fin.succ * Rrest = 0 := by
        refine Matrix.ext fun i' β' => ?_
        rw [Matrix.zero_apply]
        have h0 : (M * R) i' β' = 0 := by rw [hR]; simp
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at h0
        simp only [hR0 β', mul_zero, zero_add] at h0
        have hsum : (M.submatrix id Fin.succ * Rrest) i' β' =
            ∑ l : Fin n, M i' l.succ * R l.succ β' := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [Rrest, Matrix.submatrix_apply]
        rw [hsum]
        exact h0
      have hkres := hker a Rrest hMRrest k β hklt
      have hentry : (blockOne F₁' * R) k.succ β = (F₁' * Rrest) k β := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Rrest, Matrix.mul_apply, Matrix.submatrix_apply]
        simp [blockOne]
      rw [hentry]
      exact hkres
  · exact (blockOne_mul_and_controlled_right M F₁ F₁' hctrl).2

/-- The permutation matrix of a permutation of row indices: `(permMatrix σ) i j` is `1` when
`j = σ i` and `0` otherwise. -/
def permMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin m) (Fin m) (SkewSeries K p) :=
  Matrix.of fun i j => if j = σ i then 1 else 0

/-- Left multiplication by a permutation matrix permutes rows. -/
theorem permMatrix_mul_apply {m d : ℕ} (σ : Equiv.Perm (Fin m))
    (N : Matrix (Fin m) (Fin d) (SkewSeries K p)) (i : Fin m) (j : Fin d) :
    (permMatrix (K := K) (p := p) σ * N) i j = N (σ i) j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ (σ i))]
  · simp [permMatrix]
  · intro k _ hk
    have hzero : permMatrix (K := K) (p := p) σ i k = 0 := by
      simp [permMatrix, hk]
    rw [hzero, zero_mul]

/-- Permutation matrices compose contravariantly. -/
theorem permMatrix_mul_same {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    permMatrix (K := K) (p := p) σ * permMatrix (K := K) (p := p) τ =
      permMatrix (K := K) (p := p) (σ.trans τ) := by
  ext i j
  rw [permMatrix_mul_apply (K := K) (p := p) σ (permMatrix (K := K) (p := p) τ) i j]
  simp only [permMatrix, Matrix.of_apply]
  rfl

/-- The permutation matrix of the identity is the identity matrix. -/
theorem permMatrix_one {m : ℕ} :
    permMatrix (K := K) (p := p) (Equiv.refl (Fin m)) = 1 := by
  ext i j
  simp [permMatrix, Matrix.one_apply, eq_comm]

/-- The permutation matrix of a transposition is an involution. -/
theorem permMatrix_swap_mul_self {m : ℕ} [NeZero m] (i₀ : Fin m) :
    permMatrix (K := K) (p := p) (Equiv.swap (0 : Fin m) i₀) *
      permMatrix (K := K) (p := p) (Equiv.swap (0 : Fin m) i₀) = 1 := by
  rw [permMatrix_mul_same]
  ext i j
  have hσσ : (Equiv.swap (0 : Fin m) i₀) ((Equiv.swap (0 : Fin m) i₀) i) = i := by
    by_cases hi0 : i = 0
    · subst hi0
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hii : i = i₀
      · subst hii
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hii, Equiv.swap_apply_of_ne_of_ne hi0 hii]
  simp [permMatrix, hσσ, Matrix.one_apply, eq_comm]

/-- Entries of a permutation matrix are `0` or `1`. -/
theorem permMatrix_zeroOne {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∀ i j, permMatrix (K := K) (p := p) σ i j = 0 ∨
      permMatrix (K := K) (p := p) σ i j = 1 := by
  intro i j
  simp only [permMatrix, Matrix.of_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Combine control of the single-row elimination matrices `1 - single k 0 (y k)` into control of
the whole row-elimination matrix `1 - Σ_k y k E_{k0}`. -/
theorem coeffControlled_of_row_elim [Algebra (RatFunc Fq) K] {m n : ℕ} [NeZero m]
    (N : Matrix (Fin m) (Fin n) (SkewSeries K p)) (y : Fin m → SkewSeries K p)
    (hy0 : y 0 = 0)
    (h : ∀ k : Fin m, k ≠ 0 →
      CoeffControlled (Fq := Fq) N (1 - Matrix.single k (0 : Fin m) (y k))) :
    CoeffControlled (Fq := Fq) N
      (1 - Matrix.of fun (k l : Fin m) => if l = 0 then y k else 0) := by
  classical
  have hex : ∀ k : Fin m, ∃ (c : ℕ) (S : Finset K),
      (∀ x ∈ S, ∃ j : ℕ, x ^ (p ^ j) ∈
        IntermediateField.adjoin (RatFunc Fq) {z : K | ∃ i l t, z = (N i l).coeff t}) ∧
      ∀ R : Subring K, (∀ x : K, x ^ p ∈ R → x ∈ R) → (∀ x ∈ S, x ∈ R) →
        ∀ t : ℕ, (∀ i l t', t' < t + c → (N i l).coeff t' ∈ R) →
          ∀ α β t', t' < t →
            ((1 - Matrix.single k (0 : Fin m) (y k)) α β).coeff t' ∈ R := by
    intro k
    by_cases hk : k = 0
    · subst hk
      refine coeffControlled_zeroOne N (1 - Matrix.single (0 : Fin m) (0 : Fin m) (y 0)) ?_
      intro α β
      have hsingle : Matrix.single (0 : Fin m) (0 : Fin m) (y 0) α β = 0 := by
        rw [hy0, Matrix.single_apply]
        split_ifs <;> simp
      rw [Matrix.sub_apply, hsingle, sub_zero, Matrix.one_apply]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact h k hk
  choose c S hS hbound using hex
  let C : ℕ := Finset.univ.sup c
  have hc_le : ∀ k : Fin m, c k ≤ C := fun k =>
    Finset.le_sup (f := c) (Finset.mem_univ k)
  refine ⟨C, Finset.univ.biUnion S, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hkx⟩
    exact hS k x hkx
  · intro R hRroot hSR t hN α β t' ht'
    by_cases hβ : β = 0
    · subst hβ
      have hentry : (1 - Matrix.of fun (k l : Fin m) => if l = 0 then y k else 0) α 0 =
          (1 - Matrix.single α (0 : Fin m) (y α)) α 0 := by
        rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
          Matrix.of_apply]
        by_cases hα0 : α = 0
        · subst hα0
          simp [hy0]
        · have : ¬ ((α : Fin m) = 0 ∧ α = 0) ∨ True := Or.inr trivial
          by_cases hcond : α = 0
          · exact absurd hcond hα0
          · simp [hα0]
      rw [hentry]
      have hSα : ∀ x ∈ S α, x ∈ Finset.univ.biUnion S := fun x hx =>
        Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, hx⟩
      refine hbound α R hRroot (fun x hx => hSR x (hSα x hx)) t ?_ α 0 t' ht'
      intro i l t'' ht''
      exact hN i l t'' (by have := hc_le α; omega)
    · have hentry : (1 - Matrix.of fun (k l : Fin m) => if l = 0 then y k else 0) α β =
          if α = β then (1 : SkewSeries K p) else 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
        simp [hβ]
      rw [hentry]
      by_cases hab : α = β
      · rw [if_pos hab]
        by_cases ht0 : t' = 0
        · subst ht0
          rw [coeff_one]
          simp [R.one_mem]
        · rw [coeff_one, if_neg ht0]
          exact R.zero_mem
      · rw [if_neg hab, coeff_zero]
        exact R.zero_mem

/-- **E17p-2a-1. Left pivot step.** A nonzero `M` has, after an invertible controlled row
operation (a swap and row additions), a nonzero entry in row `0` of some column `j` and zeros in
column `j` below it. Pivot = an entry of least order; multipliers `m_{i'j} τ^{-v} u^{-1}`.
*asm*: E17p-2s-1, swap (E17p-2s-4), E17p-2s-5 for each other row, E17p-2t. -/
theorem left_pivot_step [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p)) (hM : M ≠ 0) :
    ∃ (E E' : Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p)) (j : Fin n),
      E * E' = 1 ∧ E' * E = 1 ∧ CoeffControlled (Fq := Fq) M E ∧
      (E * M) 0 j ≠ 0 ∧ ∀ i : Fin (s + 1), i ≠ 0 → (E * M) i j = 0 := by
  classical
  obtain ⟨i₀, j₀, v, hv, hmin⟩ := exists_min_order_entry M hM
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap (0 : Fin (s + 1)) i₀
  let P : Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p) := permMatrix σ
  let N : Matrix (Fin (s + 1)) (Fin n) (SkewSeries K p) := P * M
  have hσ0 : σ 0 = i₀ := Equiv.swap_apply_left _ _
  have hNapply : ∀ i j, N i j = M (σ i) j := by
    intro i j
    change (permMatrix (K := K) (p := p) σ * M) i j = M (σ i) j
    exact permMatrix_mul_apply (K := K) (p := p) σ M i j
  have hN0j : (N 0 j₀).HasOrder v := by
    constructor
    · rw [hNapply 0 j₀, hσ0]
      exact hv.1
    · intro t ht
      rw [hNapply 0 j₀, hσ0]
      exact hv.2 t ht
  have hminN : ∀ i j, ∀ t < v, (N i j).coeff t = 0 := by
    intro i j t ht
    rw [hNapply i j]
    exact hmin (σ i) j t ht
  have hy_exist : ∀ k : Fin (s + 1), k ≠ 0 →
      ∃ y : SkewSeries K p, N k j₀ = y * N 0 j₀ ∧
        CoeffControlled (Fq := Fq) N (1 - Matrix.single k (0 : Fin (s + 1)) y) := by
    intro k hk
    exact left_elim_controlled N 0 k j₀ hk v hN0j hminN
  let y : Fin (s + 1) → SkewSeries K p := fun k =>
    if hk : k = 0 then 0 else Classical.choose (hy_exist k hk)
  have hy0 : y 0 = 0 := by simp [y]
  have hy_eq : ∀ k : Fin (s + 1), k ≠ 0 → N k j₀ = y k * N 0 j₀ := by
    intro k hk
    have hk' : y k = Classical.choose (hy_exist k hk) := by
      simp only [y, dif_neg hk]
    rw [hk']
    exact (Classical.choose_spec (hy_exist k hk)).1
  have hy_ctrl : ∀ k : Fin (s + 1), k ≠ 0 →
      CoeffControlled (Fq := Fq) N (1 - Matrix.single k (0 : Fin (s + 1)) (y k)) := by
    intro k hk
    have hk' : y k = Classical.choose (hy_exist k hk) := by
      simp only [y, dif_neg hk]
    rw [hk']
    exact (Classical.choose_spec (hy_exist k hk)).2
  let Smat : Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p) :=
    Matrix.of fun (k l : Fin (s + 1)) => if l = 0 then y k else 0
  let E : Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p) := 1 - Smat
  let E' : Matrix (Fin (s + 1)) (Fin (s + 1)) (SkewSeries K p) := 1 + Smat
  have hS2 : Smat * Smat = 0 := by
    refine Matrix.ext fun k l => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      have h0 : Smat 0 l = 0 := by simp [Smat, hy0]
      rw [h0, mul_zero]
    · have hzero : Smat k j = 0 := by simp [Smat, hj]
      rw [hzero, zero_mul]
  have hEE' : E * E' = 1 := by
    show (1 - Smat) * (1 + Smat) = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hS2, add_zero]
    abel
  have hE'E : E' * E = 1 := by
    show (1 + Smat) * (1 - Smat) = 1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hS2, sub_zero]
    abel
  have hctrlE : CoeffControlled (Fq := Fq) N E := by
    simpa [E, Smat] using coeffControlled_of_row_elim N y hy0 hy_ctrl
  have hPctrl : CoeffControlled (Fq := Fq) M P :=
    coeffControlled_zeroOne M P (permMatrix_zeroOne σ)
  have hEPctrl : CoeffControlled (Fq := Fq) M (E * P) :=
    CoeffControlled.trans hPctrl hctrlE
  have hP2 : P * P = 1 := permMatrix_swap_mul_self i₀
  have hN0j0 : N 0 j₀ = M i₀ j₀ := by
    rw [hNapply 0 j₀, hσ0]
  have hEN : E * N = N - Smat * N := by
    dsimp only [E]
    rw [Matrix.sub_mul, Matrix.one_mul]
  have hSmatN : ∀ k j, (Smat * N) k j = y k * N 0 j := by
    intro k j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem (0 : Fin (s + 1)) (Finset.mem_univ 0)]
    · simp [Smat]
    · intro l _ hl
      have hzero : Smat k l = 0 := by simp [Smat, hl]
      rw [hzero, zero_mul]
  refine ⟨E * P, P * E', j₀, ?_, ?_, hEPctrl, ?_, ?_⟩
  · calc (E * P) * (P * E') = E * (P * P) * E' := by simp only [Matrix.mul_assoc]
      _ = E * E' := by rw [hP2, Matrix.mul_one]
      _ = 1 := hEE'
  · calc (P * E') * (E * P) = P * (E' * E) * P := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [hE'E, Matrix.mul_one]
      _ = 1 := hP2
  · have hmain : (E * P) * M = E * N := by
      rw [Matrix.mul_assoc]
    have hrow : ∀ j, (E * N) 0 j = N 0 j := by
      intro j
      rw [hEN, Matrix.sub_apply, hSmatN 0 j, hy0, zero_mul, sub_zero]
    rw [hmain, hrow j₀, hN0j0]
    intro hzero
    exact hv.1 (by rw [hzero]; rfl)
  · intro k hk
    have hmain : (E * P) * M = E * N := by
      rw [Matrix.mul_assoc]
    rw [hmain, hEN, Matrix.sub_apply, hSmatN k j₀, hy_eq k hk, sub_self]

/-- **E17p-2a. Left echelon form with kernel property.** Induction on `s` with E17p-2a-1 on the
rows below the pivot (block matrices), E17p-2t. The first `r` rows of `E M` are independent over
`D` (distinct pivot columns), so any `L` with `L M = 0` has `L E'` vanishing in the first `r`
columns. *asm*: induction on `s`; if `M = 0` take `r = 0`; else E17p-2a-1 then E17p-2s-7 on
`E M`, E17p-2t. -/
theorem exists_left_echelon [Algebra (RatFunc Fq) K] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) :
    ∃ (E E' : Matrix (Fin s) (Fin s) (SkewSeries K p)) (r : ℕ), E * E' = 1 ∧ E' * E = 1 ∧
      (∀ i : Fin s, r ≤ i.val → ∀ j, (E * M) i j = 0) ∧
      (∀ (a : ℕ) (L : Matrix (Fin a) (Fin s) (SkewSeries K p)), L * M = 0 →
        ∀ α (i : Fin s), i.val < r → (L * E') α i = 0) ∧
      CoeffControlled (Fq := Fq) M E := by
  classical
  suffices H : ∀ s (n : ℕ) (M : Matrix (Fin s) (Fin n) (SkewSeries K p)),
      ∃ (E E' : Matrix (Fin s) (Fin s) (SkewSeries K p)) (r : ℕ), E * E' = 1 ∧ E' * E = 1 ∧
        (∀ i : Fin s, r ≤ i.val → ∀ j, (E * M) i j = 0) ∧
        (∀ (a : ℕ) (L : Matrix (Fin a) (Fin s) (SkewSeries K p)), L * M = 0 →
          ∀ α (i : Fin s), i.val < r → (L * E') α i = 0) ∧
        CoeffControlled (Fq := Fq) M E from H s n M
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n M
    cases s with
    | zero =>
        refine ⟨1, 1, 0, by simp, by simp, ?_, ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · intro a L hL α i
          exact Fin.elim0 i
        · refine ⟨0, ∅, ?_, ?_⟩
          · intro x hx
            simp at hx
          · intro R _ _ t _ α β t' ht'
            exact Fin.elim0 α
    | succ s' =>
        by_cases hM0 : M = 0
        · subst hM0
          refine ⟨1, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
          · simpa using Matrix.one_mul (1 : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (SkewSeries K p))
          · simpa using Matrix.one_mul (1 : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (SkewSeries K p))
          · intro i _ j
            rw [Matrix.one_mul, Matrix.zero_apply]
          · intro a L hL α i hi
            exact absurd hi (Nat.not_lt_zero i.val)
          · refine ⟨0, ∅, ?_, ?_⟩
            · intro x hx
              simp at hx
            · intro R _ _ t _ α β t' ht'
              rw [Matrix.one_apply]
              split_ifs
              · by_cases ht0 : t' = 0
                · subst ht0
                  rw [coeff_one]
                  simp [R.one_mem]
                · rw [coeff_one, if_neg ht0]
                  exact R.zero_mem
              · rw [coeff_zero]
                exact R.zero_mem
        · obtain ⟨E0, E0', j, hE0, hE0', hctrl0, hj, hcol⟩ := left_pivot_step (Fq := Fq) M hM0
          let N : Matrix (Fin (s' + 1)) (Fin n) (SkewSeries K p) := E0 * M
          let Nsub : Matrix (Fin s') (Fin n) (SkewSeries K p) := N.submatrix Fin.succ id
          obtain ⟨E1, E1', r, hE1, hE1', hzero, hker, hctrl1⟩ :=
            ih s' (Nat.lt_succ_self s') n Nsub
          have hjN : N 0 j ≠ 0 := by simpa [N] using hj
          have hcolN : ∀ i : Fin (s' + 1), i ≠ 0 → N i j = 0 := by simpa [N] using hcol
          obtain ⟨Eext, Eext', hEext, hEext', hzerox, hkerx, hctrlx⟩ :=
            left_echelon_extend (Fq := Fq) N j hjN hcolN E1 E1' r hE1 hE1' hzero hker hctrl1
          refine ⟨Eext * E0, E0' * Eext', r + 1, ?_, ?_, ?_, ?_, ?_⟩
          · calc (Eext * E0) * (E0' * Eext') = Eext * (E0 * E0') * Eext' := by simp only [Matrix.mul_assoc]
              _ = Eext * Eext' := by rw [hE0, Matrix.mul_one]
              _ = 1 := hEext
          · calc (E0' * Eext') * (Eext * E0) = E0' * (Eext' * Eext) * E0 := by simp only [Matrix.mul_assoc]
              _ = E0' * E0 := by rw [hEext', Matrix.mul_one]
              _ = 1 := hE0'
          · intro i hi m
            have hEM : (Eext * E0) * M = Eext * N := by
              rw [Matrix.mul_assoc]
            rw [hEM]
            exact hzerox i hi m
          · intro a L hL α i hi
            have hL0N : (L * E0') * N = 0 := by
              calc (L * E0') * N = ((L * E0') * E0) * M := by
                    dsimp only [N]
                    rw [← Matrix.mul_assoc (L * E0') E0 M]
                _ = (L * (E0' * E0)) * M := by
                    rw [Matrix.mul_assoc L E0' E0]
                _ = L * M := by rw [hE0', Matrix.mul_one]
                _ = 0 := hL
            have h := hkerx a (L * E0') hL0N α i hi
            rw [← Matrix.mul_assoc L E0' Eext']
            exact h
          · exact CoeffControlled.trans (Fq := Fq) hctrl0 hctrlx

/-- Right multiplication by a permutation matrix permutes columns. -/
theorem permMatrix_mul_apply_right {m d : ℕ} (σ : Equiv.Perm (Fin m))
    (M : Matrix (Fin d) (Fin m) (SkewSeries K p)) (i : Fin d) (j : Fin m) :
    (M * permMatrix (K := K) (p := p) σ) i j = M i (σ.symm j) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem (σ.symm j) (Finset.mem_univ (σ.symm j))]
  · simp [permMatrix]
  · intro k _ hk
    have hne : j ≠ σ k := by
      intro h
      apply hk
      have h' : σ.symm j = k := by
        rw [h, σ.symm_apply_apply]
      exact h'.symm
    have hzero : permMatrix (K := K) (p := p) σ k j = 0 := by
      simp [permMatrix, hne]
    rw [hzero, mul_zero]

/-- Combine control of the single-column elimination matrices `1 - single 0 k (z k)` into
control of the whole column-elimination matrix `1 - Σ_k z k E_{0k}`. -/
theorem coeffControlled_of_col_elim [Algebra (RatFunc Fq) K] {m n : ℕ} [NeZero n]
    (N : Matrix (Fin m) (Fin n) (SkewSeries K p)) (z : Fin n → SkewSeries K p)
    (hz0 : z 0 = 0)
    (h : ∀ k : Fin n, k ≠ 0 →
      CoeffControlled (Fq := Fq) N (1 - Matrix.single (0 : Fin n) k (z k))) :
    CoeffControlled (Fq := Fq) N
      (1 - Matrix.of fun (k l : Fin n) => if k = 0 then z l else 0) := by
  classical
  have hex : ∀ k : Fin n, ∃ (c : ℕ) (S : Finset K),
      (∀ x ∈ S, ∃ j : ℕ, x ^ (p ^ j) ∈
        IntermediateField.adjoin (RatFunc Fq) {w : K | ∃ i l t, w = (N i l).coeff t}) ∧
      ∀ R : Subring K, (∀ x : K, x ^ p ∈ R → x ∈ R) → (∀ x ∈ S, x ∈ R) →
        ∀ t : ℕ, (∀ i l t', t' < t + c → (N i l).coeff t' ∈ R) →
          ∀ α β t', t' < t →
            ((1 - Matrix.single (0 : Fin n) k (z k)) α β).coeff t' ∈ R := by
    intro k
    by_cases hk : k = 0
    · subst hk
      refine coeffControlled_zeroOne N (1 - Matrix.single (0 : Fin n) (0 : Fin n) (z 0)) ?_
      intro α β
      have hsingle : Matrix.single (0 : Fin n) (0 : Fin n) (z 0) α β = 0 := by
        rw [hz0, Matrix.single_apply]
        split_ifs <;> simp
      rw [Matrix.sub_apply, hsingle, sub_zero, Matrix.one_apply]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact h k hk
  choose c S hS hbound using hex
  let C : ℕ := Finset.univ.sup c
  have hc_le : ∀ k : Fin n, c k ≤ C := fun k =>
    Finset.le_sup (f := c) (Finset.mem_univ k)
  refine ⟨C, Finset.univ.biUnion S, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, _, hkx⟩
    exact hS k x hkx
  · intro R hRroot hSR t hN α β t' ht'
    by_cases hα : α = 0
    · subst hα
      have hentry : (1 - Matrix.of fun (k l : Fin n) => if k = 0 then z l else 0) 0 β =
          (1 - Matrix.single (0 : Fin n) β (z β)) 0 β := by
        rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
          Matrix.of_apply]
        by_cases hβ : β = 0
        · subst hβ
          simp [hz0]
        · simp [hβ]
      rw [hentry]
      have hSβ : ∀ x ∈ S β, x ∈ Finset.univ.biUnion S := fun x hx =>
        Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ β, hx⟩
      refine hbound β R hRroot (fun x hx => hSR x (hSβ x hx)) t ?_ 0 β t' ht'
      intro i l t'' ht''
      exact hN i l t'' (by have := hc_le β; omega)
    · have hentry : (1 - Matrix.of fun (k l : Fin n) => if k = 0 then z l else 0) α β =
          if α = β then (1 : SkewSeries K p) else 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
        simp [hα]
      rw [hentry]
      by_cases hab : α = β
      · rw [if_pos hab]
        by_cases ht0 : t' = 0
        · subst ht0
          rw [coeff_one]
          simp [R.one_mem]
        · rw [coeff_one, if_neg ht0]
          exact R.zero_mem
      · rw [if_neg hab, coeff_zero]
        exact R.zero_mem

/-- **E17p-2b-1. Right pivot step** (column additions; multipliers `u^{-1} τ^{-v} m_{ij'}` need
`p`-th roots, hence `PerfectRing`). *asm*: E17p-2s-1, E17p-2s-4, E17p-2s-6, E17p-2t'. -/
theorem right_pivot_step [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n : ℕ}
    (M : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p)) (hM : M ≠ 0) :
    ∃ (F F' : Matrix (Fin (n + 1)) (Fin (n + 1)) (SkewSeries K p)) (i : Fin s),
      F * F' = 1 ∧ F' * F = 1 ∧ CoeffControlled (Fq := Fq) M F ∧
      (M * F) i 0 ≠ 0 ∧ ∀ j : Fin (n + 1), j ≠ 0 → (M * F) i j = 0 := by
  classical
  obtain ⟨i₀, j₀, v, hv, hmin⟩ := exists_min_order_entry M hM
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (0 : Fin (n + 1)) j₀
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) (SkewSeries K p) := permMatrix σ
  let N : Matrix (Fin s) (Fin (n + 1)) (SkewSeries K p) := M * P
  have hσj0 : σ j₀ = 0 := Equiv.swap_apply_right _ _
  have hσsymm0 : σ.symm 0 = j₀ := by
    apply σ.injective
    rw [σ.apply_symm_apply, hσj0]
  have hNapply : ∀ i j, N i j = M i (σ.symm j) := by
    intro i j
    change (M * permMatrix (K := K) (p := p) σ) i j = M i (σ.symm j)
    exact permMatrix_mul_apply_right σ M i j
  have hN0 : N i₀ 0 = M i₀ j₀ := by
    rw [hNapply, hσsymm0]
  have hNv : (N i₀ 0).HasOrder v := by
    rw [hN0]
    exact hv
  have hminN : ∀ i j, ∀ t < v, (N i j).coeff t = 0 := by
    intro i j t ht
    rw [hNapply]
    exact hmin i (σ.symm j) t ht
  have hz_exist : ∀ k : Fin (n + 1), k ≠ 0 →
      ∃ z : SkewSeries K p, N i₀ k = N i₀ 0 * z ∧
        CoeffControlled (Fq := Fq) N
          (1 - Matrix.single (0 : Fin (n + 1)) k z) := by
    intro k hk
    exact right_elim_controlled N i₀ 0 k hk v hNv hminN
  let z : Fin (n + 1) → SkewSeries K p := fun k =>
    if hk : k = 0 then 0 else Classical.choose (hz_exist k hk)
  have hz0 : z 0 = 0 := by simp [z]
  have hz_eq : ∀ k : Fin (n + 1), k ≠ 0 → N i₀ k = N i₀ 0 * z k := by
    intro k hk
    have hk' : z k = Classical.choose (hz_exist k hk) := by
      simp only [z, dif_neg hk]
    rw [hk']
    exact (Classical.choose_spec (hz_exist k hk)).1
  have hz_ctrl : ∀ k : Fin (n + 1), k ≠ 0 →
      CoeffControlled (Fq := Fq) N
        (1 - Matrix.single (0 : Fin (n + 1)) k (z k)) := by
    intro k hk
    have hk' : z k = Classical.choose (hz_exist k hk) := by
      simp only [z, dif_neg hk]
    rw [hk']
    exact (Classical.choose_spec (hz_exist k hk)).2
  let Smat : Matrix (Fin (n + 1)) (Fin (n + 1)) (SkewSeries K p) :=
    Matrix.of fun (k l : Fin (n + 1)) => if k = 0 then z l else 0
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) (SkewSeries K p) := 1 - Smat
  let D' : Matrix (Fin (n + 1)) (Fin (n + 1)) (SkewSeries K p) := 1 + Smat
  have hS2 : Smat * Smat = 0 := by
    refine Matrix.ext fun k l => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      have h0 : Smat k 0 = 0 := by
        by_cases hk : k = 0
        · subst hk; simp [Smat, hz0]
        · simp [Smat, hk]
      rw [h0, zero_mul]
    · have hzero : Smat j l = 0 := by simp [Smat, hj]
      rw [hzero, mul_zero]
  have hDD' : D * D' = 1 := by
    show (1 - Smat) * (1 + Smat) = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hS2, add_zero]
    abel
  have hD'D : D' * D = 1 := by
    show (1 + Smat) * (1 - Smat) = 1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hS2, sub_zero]
    abel
  have hDctrl : CoeffControlled (Fq := Fq) N D := by
    simpa [D, Smat] using coeffControlled_of_col_elim N z hz0 hz_ctrl
  have hPctrl : CoeffControlled (Fq := Fq) M P :=
    coeffControlled_zeroOne M P (permMatrix_zeroOne σ)
  have hFctrl : CoeffControlled (Fq := Fq) M (P * D) :=
    CoeffControlled.trans_right hPctrl hDctrl
  have hP2 : P * P = 1 := permMatrix_swap_mul_self j₀
  have hNS : ∀ i j, (N * Smat) i j = N i 0 * z j := by
    intro i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem (0 : Fin (n + 1)) (Finset.mem_univ 0)]
    · simp [Smat]
    · intro k _ hk
      have hzero : Smat k j = 0 := by simp [Smat, hk]
      rw [hzero, mul_zero]
  have hND : N * D = N - N * Smat := by
    dsimp only [D]
    rw [Matrix.mul_sub, Matrix.mul_one]
  refine ⟨P * D, D' * P, i₀, ?_, ?_, hFctrl, ?_, ?_⟩
  · calc (P * D) * (D' * P) = P * (D * D') * P := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [hDD', Matrix.mul_one]
      _ = 1 := hP2
  · calc (D' * P) * (P * D) = D' * (P * P) * D := by simp only [Matrix.mul_assoc]
      _ = D' * D := by rw [hP2, Matrix.mul_one]
      _ = 1 := hD'D
  · have hmain : M * (P * D) = N * D := by
      rw [Matrix.mul_assoc]
    have hcol0 : (N * D) i₀ 0 = N i₀ 0 := by
      rw [hND, Matrix.sub_apply, hNS i₀ 0, hz0, mul_zero, sub_zero]
    rw [hmain, hcol0, hN0]
    intro hzero
    exact hv.1 (by rw [hzero]; rfl)
  · intro j hj
    have hmain : M * (P * D) = N * D := by
      rw [Matrix.mul_assoc]
    rw [hmain, hND, Matrix.sub_apply, hNS i₀ j, hz_eq j hj, sub_self]

/-- **E17p-2b. Right echelon form with kernel property** (mirror of E17p-2a). *asm*: induction on
`n`, E17p-2b-1, E17p-2s-8, E17p-2t'. -/
theorem exists_right_echelon [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) :
    ∃ (F F' : Matrix (Fin n) (Fin n) (SkewSeries K p)) (r : ℕ), F * F' = 1 ∧ F' * F = 1 ∧
      (∀ j : Fin n, r ≤ j.val → ∀ i, (M * F) i j = 0) ∧
      (∀ (a : ℕ) (R : Matrix (Fin n) (Fin a) (SkewSeries K p)), M * R = 0 →
        ∀ (j : Fin n) β, j.val < r → (F' * R) j β = 0) ∧
      CoeffControlled (Fq := Fq) M F := by
  classical
  suffices H : ∀ n (s : ℕ) (M : Matrix (Fin s) (Fin n) (SkewSeries K p)),
      ∃ (F F' : Matrix (Fin n) (Fin n) (SkewSeries K p)) (r : ℕ), F * F' = 1 ∧ F' * F = 1 ∧
        (∀ j : Fin n, r ≤ j.val → ∀ i, (M * F) i j = 0) ∧
        (∀ (a : ℕ) (R : Matrix (Fin n) (Fin a) (SkewSeries K p)), M * R = 0 →
          ∀ (j : Fin n) β, j.val < r → (F' * R) j β = 0) ∧
        CoeffControlled (Fq := Fq) M F from H n s M
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s M
    cases n with
    | zero =>
        refine ⟨1, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using Matrix.one_mul (1 : Matrix (Fin 0) (Fin 0) (SkewSeries K p))
        · simpa using Matrix.one_mul (1 : Matrix (Fin 0) (Fin 0) (SkewSeries K p))
        · intro j
          exact Fin.elim0 j
        · intro a R hR j
          exact Fin.elim0 j
        · refine ⟨0, ∅, ?_, ?_⟩
          · intro x hx
            simp at hx
          · intro R _ _ t _ α β t' ht'
            exact Fin.elim0 β
    | succ n' =>
        by_cases hM0 : M = 0
        · subst hM0
          refine ⟨1, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
          · simpa using Matrix.one_mul (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (SkewSeries K p))
          · simpa using Matrix.one_mul (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (SkewSeries K p))
          · intro j _ i
            rw [Matrix.mul_one, Matrix.zero_apply]
          · intro a R hR j β hj
            exact absurd hj (Nat.not_lt_zero j.val)
          · refine ⟨0, ∅, ?_, ?_⟩
            · intro x hx
              simp at hx
            · intro R _ _ t _ α β t' ht'
              rw [Matrix.one_apply]
              split_ifs
              · by_cases ht0 : t' = 0
                · subst ht0
                  rw [coeff_one]
                  simp [R.one_mem]
                · rw [coeff_one, if_neg ht0]
                  exact R.zero_mem
              · rw [coeff_zero]
                exact R.zero_mem
        · obtain ⟨F0, F0', i, hF0, hF0', hctrl0, hi, hrow⟩ :=
            right_pivot_step (Fq := Fq) M hM0
          let N : Matrix (Fin s) (Fin (n' + 1)) (SkewSeries K p) := M * F0
          let Nsub : Matrix (Fin s) (Fin n') (SkewSeries K p) := N.submatrix id Fin.succ
          obtain ⟨F1, F1', r, hF1, hF1', hzero, hker, hctrl1⟩ :=
            ih n' (Nat.lt_succ_self n') s Nsub
          have hiN : N i 0 ≠ 0 := by simpa [N] using hi
          have hrowN : ∀ j : Fin (n' + 1), j ≠ 0 → N i j = 0 := by simpa [N] using hrow
          obtain ⟨Fext, Fext', hFext, hFext', hzerox, hkerx, hctrlx⟩ :=
            right_echelon_extend (Fq := Fq) N i hiN hrowN F1 F1' r hF1 hF1' hzero hker hctrl1
          refine ⟨F0 * Fext, Fext' * F0', r + 1, ?_, ?_, ?_, ?_, ?_⟩
          · calc (F0 * Fext) * (Fext' * F0') = F0 * (Fext * Fext') * F0' := by simp only [Matrix.mul_assoc]
              _ = F0 * F0' := by rw [hFext, Matrix.mul_one]
              _ = 1 := hF0
          · calc (Fext' * F0') * (F0 * Fext) = Fext' * (F0' * F0) * Fext := by simp only [Matrix.mul_assoc]
              _ = Fext' * Fext := by rw [hF0', Matrix.mul_one]
              _ = 1 := hFext'
          · intro j hj m
            have hMF : M * (F0 * Fext) = N * Fext := by
              rw [Matrix.mul_assoc]
            rw [hMF]
            exact hzerox j hj m
          · intro a R hR j β hj
            have hR0N : N * (F0' * R) = 0 := by
              have e1 : N * (F0' * R) = ((M * F0) * F0') * R := by
                dsimp only [N]
                rw [← Matrix.mul_assoc (M * F0) F0' R]
              rw [e1, Matrix.mul_assoc M F0 F0', hF0, Matrix.mul_one, hR]
            have h := hkerx a (F0' * R) hR0N j β hj
            rw [Matrix.mul_assoc]
            exact h
          · exact CoeffControlled.trans_right (Fq := Fq) hctrl0 hctrlx

/-- The diagonal `0/1` matrix which is `0` on indices below `r` and `1` on the rest. -/
def diagMask {m : ℕ} (r : ℕ) : Matrix (Fin m) (Fin m) (SkewSeries K p) :=
  Matrix.diagonal fun i : Fin m => if i.val < r then 0 else 1

/-- Entries of `diagMask` are `0` or `1`. -/
theorem diagMask_zeroOne {m : ℕ} (r : ℕ) :
    ∀ i j, diagMask (K := K) (p := p) (m := m) r i j = 0 ∨
      diagMask (K := K) (p := p) (m := m) r i j = 1 := by
  intro i j
  rw [diagMask, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Left multiplication by `diagMask`. -/
theorem diagMask_mul_apply {m d : ℕ} (r : ℕ)
    (N : Matrix (Fin m) (Fin d) (SkewSeries K p)) (i : Fin m) (j : Fin d) :
    (diagMask (K := K) (p := p) (m := m) r * N) i j =
      (if i.val < r then 0 else 1) * N i j := by
  rw [diagMask, Matrix.diagonal_mul]

/-- Right multiplication by `diagMask`. -/
theorem mul_diagMask_apply {d m : ℕ} (r : ℕ)
    (N : Matrix (Fin d) (Fin m) (SkewSeries K p)) (i : Fin d) (j : Fin m) :
    (N * diagMask (K := K) (p := p) (m := m) r) i j =
      N i j * (if j.val < r then 0 else 1) := by
  rw [diagMask, Matrix.mul_diagonal]

/-- **E17p-2. Canonical annihilators** (*asm* of E17p-2a, E17p-2b, E17p-2t'': `L₀ = diag(0_r,1) E`,
`R₀ = F diag(0_r,1)`, `b = 0`, `X = L E'`, `Z = F' R`). (pure algebra over `D`, refines E17a). For `M` there are
`L₀, R₀` over `C⟦τ⟧` with `L₀ M = 0`, `M R₀ = 0`, through which every annihilator factors up to a
power of `τ`: `τ^b L = X L₀` and `R τ^b = R₀ Z`. Route: `L₀ = τ^a (I − M G)`,
`R₀ = (I − G M) τ^a` as in E17a; `L M = 0 ⇒ L = L (I − MG)`, so
`τ^a L = frobTwist a L · L₀` (`tau_pow_mul`); `M R = 0 ⇒ R = (I − GM) R`, so
`R τ^a = R₀ · (τ^{-a} R τ^a)` and `τ^{-a} R τ^a` is a series because `K` is perfect. -/
theorem exists_canonical_LR [Algebra (RatFunc Fq) K] [PerfectRing K p] {s n : ℕ} (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) :
    ∃ (L₀ : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R₀ : Matrix (Fin n) (Fin n) (SkewSeries K p)),
      L₀ * M = 0 ∧ M * R₀ = 0 ∧
      (∀ L : Matrix (Fin s) (Fin s) (SkewSeries K p), L * M = 0 →
        ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries K p)), (fun α ν => tau ^ b * L α ν) = X * L₀) ∧
      (∀ R : Matrix (Fin n) (Fin n) (SkewSeries K p), M * R = 0 →
        ∃ (b : ℕ) (Z : Matrix (Fin n) (Fin n) (SkewSeries K p)), (fun ν β => R ν β * tau ^ b) = R₀ * Z) ∧
      CoeffControlled (Fq := Fq) M L₀ ∧ CoeffControlled (Fq := Fq) M R₀ := by
  classical
  obtain ⟨E, E', rL, hEE', hE'E, hzeroL, hkerL, hctrlE⟩ :=
    exists_left_echelon (Fq := Fq) M
  obtain ⟨F, F', rR, hFF', hF'F, hzeroR, hkerR, hctrlF⟩ :=
    exists_right_echelon (Fq := Fq) M
  let DL : Matrix (Fin s) (Fin s) (SkewSeries K p) := diagMask (p := p) rL
  let DR : Matrix (Fin n) (Fin n) (SkewSeries K p) := diagMask (p := p) rR
  let L₀ : Matrix (Fin s) (Fin s) (SkewSeries K p) := DL * E
  let R₀ : Matrix (Fin n) (Fin n) (SkewSeries K p) := F * DR
  have hL0M : L₀ * M = 0 := by
    have hassoc : L₀ * M = DL * (E * M) := by
      dsimp only [L₀]
      rw [Matrix.mul_assoc]
    rw [hassoc]
    refine Matrix.ext fun α β => ?_
    rw [Matrix.zero_apply, diagMask_mul_apply]
    by_cases hα : α.val < rL
    · simp [hα]
    · have hz : (E * M) α β = 0 := hzeroL α (by omega) β
      rw [hz, mul_zero]
  have hMR0 : M * R₀ = 0 := by
    have hassoc : M * R₀ = (M * F) * DR := by
      dsimp only [R₀]
      rw [Matrix.mul_assoc]
    rw [hassoc]
    refine Matrix.ext fun α β => ?_
    rw [Matrix.zero_apply, mul_diagMask_apply]
    by_cases hβ : β.val < rR
    · simp [hβ]
    · have hz : (M * F) α β = 0 := hzeroR β (by omega) α
      rw [hz, zero_mul]
  have hleft : ∀ L : Matrix (Fin s) (Fin s) (SkewSeries K p), L * M = 0 →
      ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries K p)),
        (fun α ν => tau ^ b * L α ν) = X * L₀ := by
    intro L hL
    refine ⟨0, L * E', ?_⟩
    have hLED : (L * E') * DL = L * E' := by
      refine Matrix.ext fun α k => ?_
      rw [mul_diagMask_apply]
      by_cases hk : k.val < rL
      · have hz : (L * E') α k = 0 := hkerL s L hL α k hk
        rw [hz, zero_mul]
      · simp [hk]
    have hmain : (L * E') * L₀ = L := by
      calc (L * E') * L₀ = ((L * E') * DL) * E := by
            dsimp only [L₀]
            exact (Matrix.mul_assoc (L * E') DL E).symm
        _ = (L * E') * E := by rw [hLED]
        _ = L * (E' * E) := by rw [Matrix.mul_assoc]
        _ = L := by rw [hE'E, Matrix.mul_one]
    funext α ν
    simpa using (congrArg (fun X : Matrix (Fin s) (Fin s) (SkewSeries K p) => X α ν) hmain).symm
  have hright : ∀ R : Matrix (Fin n) (Fin n) (SkewSeries K p), M * R = 0 →
      ∃ (b : ℕ) (Z : Matrix (Fin n) (Fin n) (SkewSeries K p)),
        (fun ν β => R ν β * tau ^ b) = R₀ * Z := by
    intro R hR
    refine ⟨0, F' * R, ?_⟩
    have hDR : DR * (F' * R) = F' * R := by
      refine Matrix.ext fun j β => ?_
      rw [diagMask_mul_apply]
      by_cases hj : j.val < rR
      · have hz : (F' * R) j β = 0 := hkerR n R hR j β hj
        rw [hz, mul_zero]
      · simp [hj]
    have hmain : R₀ * (F' * R) = R := by
      calc R₀ * (F' * R) = F * (DR * (F' * R)) := by
            dsimp only [R₀]
            rw [Matrix.mul_assoc]
        _ = F * (F' * R) := by rw [hDR]
        _ = (F * F') * R := by rw [Matrix.mul_assoc]
        _ = R := by rw [hFF', Matrix.one_mul]
    funext ν β
    simpa using (congrArg (fun X : Matrix (Fin n) (Fin n) (SkewSeries K p) => X ν β) hmain).symm
  have hDLzero : ∀ i j, DL i j = 0 ∨ DL i j = 1 := diagMask_zeroOne rL
  have hDRzero : ∀ i j, DR i j = 0 ∨ DR i j = 1 := diagMask_zeroOne rR
  have hctrlL0 : CoeffControlled (Fq := Fq) M L₀ :=
    (CoeffControlled.mul_zeroOne (Fq := Fq) hctrlE DL DL hDLzero hDLzero).1
  have hctrlR0 : CoeffControlled (Fq := Fq) M R₀ :=
    (CoeffControlled.mul_zeroOne (Fq := Fq) hctrlF DR DR hDRzero hDRzero).2
  exact ⟨L₀, R₀, hL0M, hMR0, hleft, hright, hctrlL0, hctrlR0⟩

/-! ### E17q: the arithmetic core

`M = P + Q𝓔`, `q = p^f`, `h₀ = fN`, `d_N = D_N⁻¹`. Plan: (algebraic case) for kernel matrices
`L, R` whose coefficients below `fN − c` are integral away from every degree-`N` prime
(`TruncIntegral`), the truncation identity (E17q-1) and the pole replacement (E17q-3) make
`Σ_{i+j=v} Σ_ν U_{iν} d_N^{p^i} R_{jν}^{p^i q^N}` integral (E17q-4), `U = L Q 𝓔`; then
`separation_normalized` in a finite Galois model gives the pair tensors (E17q-5). (General case)
specialize (E16) to algebraic coefficients (E17q-6, E17q-spec). -/

/-- `x` is integral away from `π`: `d·x` is integral over `𝔽_q[θ]` for some `d` prime to `π`. -/
def IntegralAway [Algebra (RatFunc Fq) K] (π : Fq[X]) (x : K) : Prop :=
  ∃ d : Fq[X], ¬ π ∣ d ∧
    ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))).IsIntegralElem
      (algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) d) * x)

/-- Coefficients below `fN − c` integral away from every degree-`N` prime, for large `N`. -/
def TruncIntegral [Algebra (RatFunc Fq) K] (f : ℕ) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) : Prop :=
  ∃ c N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
    ∀ α β t, t + c < f * N → IntegralAway π ((X α β).coeff t)

/-- The truncation `𝓔_{<N} = Σ_{a<N} D_a⁻¹ τ^{fa}`. -/
noncomputable def carlitzOpTrunc (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (p N : ℕ) :
    SkewSeries K p :=
  ⟨fun t => if p ^ t < Fintype.card Fq ^ N then (carlitzOp (Fq := Fq) K p).coeff t else 0⟩

/-- **E17q-0a. Integral-away elements form a subring** (integral elements form a subring;
denominators prime to `π` multiply). -/
theorem exists_integralAwaySubring [Algebra (RatFunc Fq) K] (π : Fq[X]) (hπ : Irreducible π) :
    ∃ R : Subring K, ∀ x, x ∈ R ↔ IntegralAway π x := by
  classical
  let f : Fq[X] →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))
  letI : Algebra Fq[X] K := f.toAlgebra
  have hprime : Prime π := hπ.prime
  have hone : IntegralAway (Fq := Fq) π (1 : K) :=
    ⟨1, fun h => hπ.not_isUnit (isUnit_of_dvd_one h), by
      show IsIntegral Fq[X] (f 1 * 1)
      rw [map_one, one_mul]; exact isIntegral_one⟩
  have hmul : ∀ x y : K, IntegralAway (Fq := Fq) π x → IntegralAway (Fq := Fq) π y →
      IntegralAway (Fq := Fq) π (x * y) := by
    rintro x y ⟨d₁, h₁, i₁⟩ ⟨d₂, h₂, i₂⟩
    refine ⟨d₁ * d₂, fun h => ?_, ?_⟩
    · rcases hprime.dvd_or_dvd h with h | h
      exacts [h₁ h, h₂ h]
    · have := IsIntegral.mul (R := Fq[X]) (A := K) i₁ i₂
      have e : f (d₁ * d₂) * (x * y) = (f d₁ * x) * (f d₂ * y) := by rw [map_mul]; ring
      show IsIntegral Fq[X] (f (d₁ * d₂) * (x * y))
      rw [e]; exact this
  have hadd : ∀ x y : K, IntegralAway (Fq := Fq) π x → IntegralAway (Fq := Fq) π y →
      IntegralAway (Fq := Fq) π (x + y) := by
    rintro x y ⟨d₁, h₁, i₁⟩ ⟨d₂, h₂, i₂⟩
    refine ⟨d₁ * d₂, fun h => ?_, ?_⟩
    · rcases hprime.dvd_or_dvd h with h | h
      exacts [h₁ h, h₂ h]
    · have h2 : IsIntegral Fq[X] (f d₂) := isIntegral_algebraMap (R := Fq[X]) (A := K) (x := d₂)
      have h1 : IsIntegral Fq[X] (f d₁) := isIntegral_algebraMap (R := Fq[X]) (A := K) (x := d₁)
      have := IsIntegral.add (IsIntegral.mul h2 i₁) (IsIntegral.mul h1 i₂)
      have e : f (d₁ * d₂) * (x + y) = f d₂ * (f d₁ * x) + f d₁ * (f d₂ * y) := by
        rw [map_mul]; ring
      show IsIntegral Fq[X] (f (d₁ * d₂) * (x + y))
      rw [e]; exact this
  have hneg : ∀ x : K, IntegralAway (Fq := Fq) π x → IntegralAway (Fq := Fq) π (-x) := by
    rintro x ⟨d, h, i⟩
    refine ⟨d, h, ?_⟩
    have := i.neg
    have e : f d * -x = -(f d * x) := by ring
    show IsIntegral Fq[X] (f d * -x)
    rw [e]; exact this
  have hzero : IntegralAway (Fq := Fq) π (0 : K) :=
    ⟨1, fun h => hπ.not_isUnit (isUnit_of_dvd_one h), by
      show IsIntegral Fq[X] (f 1 * 0)
      rw [mul_zero]; exact isIntegral_zero⟩
  exact ⟨{ carrier := {x | IntegralAway (Fq := Fq) π x}
           mul_mem' := fun {x y} hx hy => hmul x y hx hy
           one_mem' := hone
           add_mem' := fun {x y} hx hy => hadd x y hx hy
           zero_mem' := hzero
           neg_mem' := fun {x} hx => hneg x hx }, fun x => Iff.rfl⟩

/-- **E17q-0b. Closed under `p`-th roots:** if `d x^p` is integral then so is `d x`
(`(dx)^p = d^{p−1}·(d x^p)`). -/
theorem IntegralAway.of_pow [Algebra (RatFunc Fq) K] {π : Fq[X]} {x : K}
    (h : IntegralAway π (x ^ p)) : IntegralAway π x := by
  obtain ⟨d, hd, hint⟩ := h
  refine ⟨d, hd, ?_⟩
  let f : Fq[X] →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))
  letI : Algebra Fq[X] K := f.toAlgebra
  have hint' : IsIntegral Fq[X] (f d * x ^ p) := hint
  have hdint : IsIntegral Fq[X] (f d) := isIntegral_algebraMap (R := Fq[X]) (A := K) (x := d)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  show IsIntegral Fq[X] (f d * x)
  refine IsIntegral.of_pow hp ?_
  have e : (f d * x) ^ p = f d ^ (p - 1) * (f d * x ^ p) := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [hm]; simp only [Nat.add_sub_cancel]; ring
  rw [e]
  exact (hdint.pow _).mul hint'

/-- **E17q-0c. Algebraic elements are integral away from all large primes.** -/
theorem eventually_integralAway [Algebra (RatFunc Fq) K] (x : K) (hx : IsAlgebraic (RatFunc Fq) x) :
    ∃ N₀ : ℕ, ∀ π : Fq[X], Irreducible π → N₀ ≤ π.natDegree → IntegralAway π x := by
  let f : Fq[X] →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))
  letI : Algebra Fq[X] K := f.toAlgebra
  haveI : IsScalarTower Fq[X] (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx' : IsAlgebraic Fq[X] x := (IsFractionRing.isAlgebraic_iff Fq[X] (RatFunc Fq) K).mpr hx
  obtain ⟨a, ha0, hint⟩ := hx'.exists_integral_multiple
  refine ⟨a.natDegree + 1, fun π hπ hdeg => ⟨a, fun hdvd => ?_, ?_⟩⟩
  · have := Polynomial.natDegree_le_of_dvd hdvd ha0
    omega
  · have e : f a * x = a • x := by rw [Algebra.smul_def]; rfl
    show IsIntegral Fq[X] (f a * x)
    rw [e]; exact hint

/-- **E17q-0d. Integral-away elements are algebraic.** -/
theorem IntegralAway.isAlgebraic [Algebra (RatFunc Fq) K] {π : Fq[X]} (hπ : Irreducible π) {x : K}
    (h : IntegralAway π x) : IsAlgebraic (RatFunc Fq) x := by
  obtain ⟨d, hd, hint⟩ := h
  let f : Fq[X] →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))
  letI : Algebra Fq[X] K := f.toAlgebra
  haveI : IsScalarTower Fq[X] (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint' : IsIntegral Fq[X] (f d * x) := hint
  have hy : IsAlgebraic (RatFunc Fq) (f d * x) :=
    ((IsFractionRing.isAlgebraic_iff Fq[X] (RatFunc Fq) K).mp hint'.isAlgebraic)
  have hd0 : d ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero π)
  have hd1 : algebraMap Fq[X] (RatFunc Fq) d ≠ 0 :=
    fun h0 => hd0 (IsFractionRing.injective Fq[X] (RatFunc Fq) (h0.trans (map_zero _).symm))
  have e : x = algebraMap (RatFunc Fq) K ((algebraMap Fq[X] (RatFunc Fq) d)⁻¹) * (f d * x) := by
    show x = algebraMap (RatFunc Fq) K ((algebraMap Fq[X] (RatFunc Fq) d)⁻¹) *
      (algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) d) * x)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd1, map_one, one_mul]
  rw [e]
  exact (isAlgebraic_algebraMap _).mul hy

/-- **E17q-0e. Elements of `k` integral at `π`** (`IntegralAtPoly`, used by R3) are integral away
from `π`; in particular `D_a⁻¹` for `a < deg π` (`not_dvd_D_of_lt`). -/
theorem integralAway_of_integralAtPoly [Algebra (RatFunc Fq) K] {π : Fq[X]} (y : RatFunc Fq)
    (h : Arithmetic.IntegralAtPoly π y) : IntegralAway π (algebraMap (RatFunc Fq) K y) := by
  obtain ⟨a, b, hb, hab⟩ := h
  refine ⟨b, hb, ?_⟩
  let f : Fq[X] →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))
  letI : Algebra Fq[X] K := f.toAlgebra
  show IsIntegral Fq[X] (f b * algebraMap (RatFunc Fq) K y)
  have e : f b * algebraMap (RatFunc Fq) K y = f a := by
    show algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) b) *
      algebraMap (RatFunc Fq) K y = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) a)
    rw [← map_mul, hab]
  rw [e]
  exact isIntegral_algebraMap (R := Fq[X]) (A := K) (x := a)

/-- **E17q-0f.** `D_a⁻¹` is integral away from every monic irreducible `π` with `a < deg π`. -/
theorem integralAway_Dk_inv [Algebra (RatFunc Fq) K] {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (a : ℕ) (ha : a < π.natDegree) : IntegralAway π (algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹) := by
  apply integralAway_of_integralAtPoly
  refine ⟨1, Carlitz.D (Fq := Fq) a, Arithmetic.not_dvd_D_of_lt ha hm hi rfl, ?_⟩
  have hne : algebraMap Fq[X] (RatFunc Fq) (Carlitz.D (Fq := Fq) a) ≠ 0 := by
    intro h0
    have := (IsFractionRing.injective Fq[X] (RatFunc Fq)) (h0.trans (map_zero _).symm)
    exact Carlitz.D_ne_zero Fintype.one_lt_card a this
  show algebraMap Fq[X] (RatFunc Fq) (Carlitz.D (Fq := Fq) a) * (Dk Fq a)⁻¹ = _
  rw [map_one]
  have : Dk Fq a = algebraMap Fq[X] (RatFunc Fq) (Carlitz.D (Fq := Fq) a) := rfl
  rw [this, mul_inv_cancel₀ hne]

/-- Helper (E17q-0g): coefficients of a product of skew series with algebraic coefficients are
algebraic. -/
theorem isAlgebraic_coeff_mul [Algebra (RatFunc Fq) K] (a b : SkewSeries K p)
    (ha : ∀ t, IsAlgebraic (RatFunc Fq) (a.coeff t)) (hb : ∀ t, IsAlgebraic (RatFunc Fq) (b.coeff t))
    (t : ℕ) : IsAlgebraic (RatFunc Fq) ((a * b).coeff t) := by
  rw [← mem_algebraicClosure_iff, SkewSeries.coeff_mul]
  refine sum_mem fun x _ => ?_
  exact mul_mem ((mem_algebraicClosure_iff).mpr (ha _))
    (pow_mem ((mem_algebraicClosure_iff).mpr (hb _)) _)

/-- Helper (E17q-0g): the coefficients of `carlitzOp` are algebraic (they lie in `k`). -/
theorem isAlgebraic_coeff_carlitzOp [Algebra (RatFunc Fq) K] (t : ℕ) :
    IsAlgebraic (RatFunc Fq) ((carlitzOp (Fq := Fq) K p).coeff t) :=
  isAlgebraic_algebraMap _

/-- Helper (E17q-0g): all coefficients of `P + Q 𝓔` are algebraic when those of `P, Q` are. -/
theorem isAlgebraic_coeff_M [Algebra (RatFunc Fq) K] {s n : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t)) (i : Fin s) (j : Fin n) (t : ℕ) :
    IsAlgebraic (RatFunc Fq) (((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t) := by
  rw [← mem_algebraicClosure_iff]
  have hF : ∀ (ν j : Fin n) (u : ℕ), IsAlgebraic (RatFunc Fq)
      (((carlitzMatrix (Fq := Fq) K p n) ν j).coeff u) := by
    intro ν j u
    by_cases h : ν = j
    · subst h
      have : (carlitzMatrix (Fq := Fq) K p n) ν ν = carlitzOp (Fq := Fq) K p :=
        Matrix.diagonal_apply_eq _ _
      rw [this]; exact isAlgebraic_coeff_carlitzOp u
    · have : (carlitzMatrix (Fq := Fq) K p n) ν j = 0 := Matrix.diagonal_apply_ne _ h
      rw [this]; simpa using isAlgebraic_zero
  have hadd : ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
      (P i j).coeff t + ∑ ν, ((Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t) := by
    show (P i j + (Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t = _
    rw [SkewSeries.coeff_add, Matrix.mul_apply]
    congr 1
    let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
  rw [hadd]
  refine add_mem ((mem_algebraicClosure_iff).mpr (hPa _ _ _)) (sum_mem fun ν _ => ?_)
  exact (mem_algebraicClosure_iff).mpr (isAlgebraic_coeff_mul _ _ (hQa i ν) (hF ν j) t)

/-- Helper (E17q-0g): `0` is integral away. -/
theorem integralAway_zero [Algebra (RatFunc Fq) K] {π : Fq[X]} (hπ : Irreducible π) :
    IntegralAway (Fq := Fq) π (0 : K) := by
  obtain ⟨R, hR⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hπ
  exact (hR 0).mp R.zero_mem

/-- Helper (E17q-0g): finitely many algebraic elements are integral away from every prime of
large degree. -/
theorem exists_N₀_finset [Algebra (RatFunc Fq) K] (T : Finset K)
    (hT : ∀ x ∈ T, IsAlgebraic (RatFunc Fq) x) :
    ∃ N₀ : ℕ, ∀ π : Fq[X], Irreducible π → N₀ ≤ π.natDegree → ∀ x ∈ T, IntegralAway π x := by
  classical
  have h := fun x : T => eventually_integralAway (Fq := Fq) x.1 (hT x.1 x.2)
  choose N hN using h
  refine ⟨T.attach.sup N, fun π hπ hdeg x hx => ?_⟩
  exact hN ⟨x, hx⟩ π hπ (le_trans (Finset.le_sup (f := N) (Finset.mem_attach T ⟨x, hx⟩)) hdeg)

/-- Helper (E17q-0g): a polynomial skew series with algebraic coefficients has all coefficients
integral away from every prime of large degree. -/
theorem exists_N₀_poly [Algebra (RatFunc Fq) K] (a : SkewSeries K p) (ha : a.IsPoly)
    (haa : ∀ t, IsAlgebraic (RatFunc Fq) (a.coeff t)) :
    ∃ N₀ : ℕ, ∀ π : Fq[X], Irreducible π → N₀ ≤ π.natDegree → ∀ t, IntegralAway π (a.coeff t) := by
  classical
  obtain ⟨b, hb⟩ := ha
  obtain ⟨N₀, hN₀⟩ := exists_N₀_finset (Fq := Fq) ((Finset.range b).image a.coeff) (by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    exact haa t)
  refine ⟨N₀, fun π hπ hdeg t => ?_⟩
  by_cases ht : t < b
  · exact hN₀ π hπ hdeg _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  · rw [hb t (not_lt.mp ht)]
    exact integralAway_zero hπ

/-- Helper (E17q-0g): the coefficients of `carlitzOp` below `f * deg π` are integral away from
`π` (they are `D_a⁻¹` with `a < deg π`, or `0`). -/
theorem integralAway_coeff_carlitzOp [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq) (f : ℕ)
    (hf : Fintype.card Fq = p ^ f) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (t : ℕ)
    (ht : t < f * π.natDegree) : IntegralAway π ((carlitzOp (Fq := Fq) K p).coeff t) := by
  show IntegralAway π (algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t)))
  unfold expCoeff
  split_ifs with h
  · set a := Nat.find h with ha
    have hspec : p ^ t = Fintype.card Fq ^ a := Nat.find_spec h
    have hta : t = f * a := by
      rw [hf, ← pow_mul] at hspec
      exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hspec
    have hf0 : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · rw [h0] at hf; simp at hf
        exact absurd hf (Nat.ne_of_gt (Fintype.one_lt_card))
      · exact h0
    have hlt : a < π.natDegree := by
      by_contra hge
      push Not at hge
      have : f * π.natDegree ≤ f * a := Nat.mul_le_mul_left f hge
      omega
    exact integralAway_Dk_inv hm hi a hlt
  · rw [map_zero]
    exact integralAway_zero hi

/-- Helper (E17q-0g): same as E17q-2 (`integralAway_coeff_mul`, which sits further down in the
file), stated before its first use in E17q-0g. -/
theorem integralAway_coeff_mul_aux [Algebra (RatFunc Fq) K] {π : Fq[X]} (hπ : Irreducible π)
    (a b : SkewSeries K p) (t : ℕ) (ha : ∀ i ≤ t, IntegralAway π (a.coeff i))
    (hb : ∀ i ≤ t, IntegralAway π (b.coeff i)) : IntegralAway π ((a * b).coeff t) := by
  obtain ⟨R, hR⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hπ
  rw [← hR, SkewSeries.coeff_mul]
  refine Subring.sum_mem R fun x hx => ?_
  have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  exact R.mul_mem ((hR _).mpr (ha _ (by omega))) (R.pow_mem ((hR _).mpr (hb _ (by omega))) _)

/-- **E17q-0g. Control gives truncated integrality** in the algebraic case. Take `R` = the
integral-away subring (E17q-0a/0b): it contains `S` for large `deg π` (E17q-0c; `S` is algebraic
since the coefficients of `M` are), and the coefficients of `M` below `fN` (those of `P, Q`, which
are algebraic, and `D_a⁻¹` with `a < N`, E17q-0f). -/
theorem truncIntegral_of_controlled [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq) (f : ℕ)
    (hf : Fintype.card Fq = p ^ f) {s n a b : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (hX : CoeffControlled (Fq := Fq) (P + Q * carlitzMatrix (Fq := Fq) K p n) X) :
    TruncIntegral (Fq := Fq) f X := by
  classical
  obtain ⟨c, S, hS, hctrl⟩ := hX
  -- the pivot data are algebraic
  have hSalg : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    obtain ⟨k, hk⟩ := hS x hx
    have hle : IntermediateField.adjoin (RatFunc Fq)
        {y : K | ∃ i j t, y = ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t} ≤
        algebraicClosure (RatFunc Fq) K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, j, t, rfl⟩
      exact (mem_algebraicClosure_iff).mpr (isAlgebraic_coeff_M P Q hPa hQa i j t)
    have h1 : IsAlgebraic (RatFunc Fq) (x ^ (p ^ k)) := (mem_algebraicClosure_iff).mp (hle hk)
    exact h1.of_pow (pow_pos (Fact.out : p.Prime).pos k)
  obtain ⟨N₁, hN₁⟩ := exists_N₀_finset (Fq := Fq) S hSalg
  have hP' := fun i j => exists_N₀_poly (Fq := Fq) (P i j) (hP i j) (hPa i j)
  have hQ' := fun i j => exists_N₀_poly (Fq := Fq) (Q i j) (hQ i j) (hQa i j)
  choose NP hNP using hP'
  choose NQ hNQ using hQ'
  refine ⟨c + 1, max N₁ (max (Finset.univ.sup fun ij : Fin s × Fin n => NP ij.1 ij.2)
    (Finset.univ.sup fun ij : Fin s × Fin n => NQ ij.1 ij.2)), ?_⟩
  intro N hN π hm hi hdeg α β t ht
  subst hdeg
  have hN1 : N₁ ≤ π.natDegree := le_trans (le_max_left _ _) hN
  have hNP' : ∀ i j, NP i j ≤ π.natDegree := fun i j =>
    le_trans (le_trans (Finset.le_sup (f := fun ij : Fin s × Fin n => NP ij.1 ij.2)
      (Finset.mem_univ (i, j))) (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hNQ' : ∀ i j, NQ i j ≤ π.natDegree := fun i j =>
    le_trans (le_trans (Finset.le_sup (f := fun ij : Fin s × Fin n => NQ ij.1 ij.2)
      (Finset.mem_univ (i, j))) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  obtain ⟨R, hR⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
  -- every coefficient of M below f * deg π is integral away
  have hM : ∀ i j t', t' < f * π.natDegree →
      IntegralAway π (((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t') := by
    intro i j t' ht'
    have hadd : ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t' =
        (P i j).coeff t' + ∑ ν, ((Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t') := by
      show (P i j + (Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t' = _
      rw [SkewSeries.coeff_add, Matrix.mul_apply]
      congr 1
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t', rfl⟩, fun a b => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
    rw [hadd, ← hR]
    refine R.add_mem ((hR _).mpr (hNP i j π hi (hNP' i j) t')) (Subring.sum_mem R fun ν _ => ?_)
    rw [hR]
    refine integralAway_coeff_mul_aux hi _ _ t' (fun u _ => hNQ i ν π hi (hNQ' i ν) u) (fun u hu => ?_)
    by_cases hν : ν = j
    · subst hν
      have : (carlitzMatrix (Fq := Fq) K p n) ν ν = carlitzOp (Fq := Fq) K p :=
        Matrix.diagonal_apply_eq _ _
      rw [this]
      exact integralAway_coeff_carlitzOp hp f hf hm hi u (by omega)
    · have : (carlitzMatrix (Fq := Fq) K p n) ν j = 0 := Matrix.diagonal_apply_ne _ hν
      rw [this]
      exact integralAway_zero hi
  have hroot : ∀ x : K, x ^ p ∈ R → x ∈ R := by
    intro x hx
    rw [hR] at hx ⊢
    have := IntegralAway.of_pow (Fq := Fq) (π := π) (x := x) (by simpa using hx)
    exact this
  have hSR : ∀ x ∈ S, x ∈ R := fun x hx => (hR x).mpr (hN₁ π hi hN1 x hx)
  have := hctrl R hroot hSR (t + 1) (fun i j t' ht' => (hR _).mpr (hM i j t' (by omega))) α β t
    (Nat.lt_succ_self t)
  exact (hR _).mp this

/-- **E17q-1. Truncation identity** (Schur identity, pure skew-series algebra). If `x M = 0`,
`M z = 0`, `x − x'` and `z − z'` have order `≥ A` and `M − M'` has order `≥ h`, then
`x (M − M') z + x' M' z'` has order `≥ min (A + h) (2A)`. Expand:
`x(M−M')z + x'M'z' = (x−x')(M−M')z + x'(M−M')(z−z') + (x'−x)M(z'−z)`. Needs
`ord (a b) ≥ ord a + ord b`. -/
theorem trunc_identity {s n : ℕ} (M M' : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (x x' : Fin s → SkewSeries K p) (z z' : Fin n → SkewSeries K p)
    (hx : ∀ j, ∑ i, x i * M i j = 0) (hz : ∀ i, ∑ j, M i j * z j = 0) (A h : ℕ)
    (hxx : ∀ i, ∀ t < A, (x i - x' i).coeff t = 0) (hzz : ∀ j, ∀ t < A, (z j - z' j).coeff t = 0)
    (hMM : ∀ i j, ∀ t < h, (M i j - M' i j).coeff t = 0) :
    ∀ t < min (A + h) (2 * A),
      (∑ i, ∑ j, (x i * (M i j - M' i j) * z j + x' i * M' i j * z' j)).coeff t = 0 := by
  classical
  have hord : ∀ (a b : SkewSeries K p) (A B : ℕ), (∀ t < A, a.coeff t = 0) → (∀ t < B, b.coeff t = 0) →
      ∀ t < A + B, (a * b).coeff t = 0 := by
    intro a b A B ha hb t ht
    rw [SkewSeries.coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy' : y.1 + y.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    by_cases h1 : y.1 < A
    · rw [ha _ h1, zero_mul]
    · have h2 : y.2 < B := by omega
      rw [hb _ h2, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
  have hsum : ∀ (ι₁ : Type) (s₁ : Finset ι₁) (g : ι₁ → SkewSeries K p) (t : ℕ),
      (∑ i ∈ s₁, g i).coeff t = ∑ i ∈ s₁, (g i).coeff t := by
    intro ι₁ s₁ g t
    let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH g s₁
  have e : ∀ i j, x i * (M i j - M' i j) * z j + x' i * M' i j * z' j =
      ((x i - x' i) * (M i j - M' i j) * z j + x' i * (M i j - M' i j) * (z j - z' j) +
        (x' i - x i) * M i j * (z' j - z j)) +
      (-(x i * M i j * z j) + x' i * M i j * z j + x i * M i j * z' j) := by
    intro i j; noncomm_ring
  have hA1 : ∑ i, ∑ j, x i * M i j * z j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, hz i, mul_zero]
  have hA2 : ∑ i, ∑ j, x' i * M i j * z j = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, hz i, mul_zero]
  have hA3 : ∑ i, ∑ j, x i * M i j * z' j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hx j, zero_mul]
  have htot : ∑ i, ∑ j, (x i * (M i j - M' i j) * z j + x' i * M' i j * z' j) =
      ∑ i, ∑ j, ((x i - x' i) * (M i j - M' i j) * z j + x' i * (M i j - M' i j) * (z j - z' j) +
        (x' i - x i) * M i j * (z' j - z j)) := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, hA1, hA2, hA3]
    simp
  intro t ht
  rw [htot, hsum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have c1 : ∀ t < A + h, ((x i - x' i) * (M i j - M' i j) * z j).coeff t = 0 := by
    intro t ht
    have := hord ((x i - x' i) * (M i j - M' i j)) (z j) (A + h) 0
      (hord _ _ A h (hxx i) (hMM i j)) (fun t ht => absurd ht (by omega)) t (by omega)
    exact this
  have c2 : ∀ t < A + h, (x' i * (M i j - M' i j) * (z j - z' j)).coeff t = 0 := by
    intro t ht
    have h0 : ∀ t < 0 + h, (x' i * (M i j - M' i j)).coeff t = 0 :=
      hord (x' i) (M i j - M' i j) 0 h (fun t ht => absurd ht (by omega)) (hMM i j)
    have := hord (x' i * (M i j - M' i j)) (z j - z' j) h A
      (fun t ht => h0 t (by omega)) (hzz j) t (by omega)
    exact this
  have c3 : ∀ t < 2 * A, ((x' i - x i) * M i j * (z' j - z j)).coeff t = 0 := by
    intro t ht
    have h1 : ∀ t < A, (x' i - x i).coeff t = 0 := by
      intro t ht; have := hxx i t ht
      simp only [SkewSeries.coeff_sub] at this ⊢; linear_combination -this
    have h2 : ∀ t < A, (z' j - z j).coeff t = 0 := by
      intro t ht; have := hzz j t ht
      simp only [SkewSeries.coeff_sub] at this ⊢; linear_combination -this
    have hm : ∀ t < A + 0, ((x' i - x i) * M i j).coeff t = 0 :=
      hord _ _ A 0 h1 (fun t ht => absurd ht (by omega))
    exact hord _ _ (A + 0) A hm h2 t (by omega)
  rw [SkewSeries.coeff_add, SkewSeries.coeff_add, c1 t (by omega), c2 t (by omega),
    c3 t (by omega)]
  simp

/-- **E17q-2. Products of integral-away coefficients.** The `t`-th coefficient of `a·b` only
involves `aᵢ` and `bⱼ^{p^i}` with `i + j = t`. -/
theorem integralAway_coeff_mul [Algebra (RatFunc Fq) K] {π : Fq[X]} (hπ : Irreducible π)
    (a b : SkewSeries K p) (t : ℕ) (ha : ∀ i ≤ t, IntegralAway π (a.coeff i))
    (hb : ∀ i ≤ t, IntegralAway π (b.coeff i)) : IntegralAway π ((a * b).coeff t) := by
  obtain ⟨R, hR⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hπ
  rw [← hR, SkewSeries.coeff_mul]
  refine Subring.sum_mem R fun x hx => ?_
  have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  exact R.mul_mem ((hR _).mpr (ha _ (by omega))) (R.pow_mem ((hR _).mpr (hb _ (by omega))) _)

/-- **E17q-3a. Tail coefficients, exact formula.** With `q = p^f`, the coefficient at `fN + v`
of `Σ_ν y_ν (𝓔 − 𝓔_{<N}) z_ν` is `Σ_{i + fa + j = v} yᵢ (D_{N+a}⁻¹)^{p^i} zⱼ^{p^{i+fN+fa}}`
(`coeff_mul`; the tail has coefficient `D_{N+a}⁻¹` at `f(N+a)` and `0` elsewhere). -/
theorem coeff_tail_eq [Algebra (RatFunc Fq) K] (f : ℕ) (hf : Fintype.card Fq = p ^ f) {n : ℕ}
    (y z : Fin n → SkewSeries K p) (N v : ℕ) :
    (∑ ν, y ν * (carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N) * z ν).coeff (f * N + v) =
      ∑ ν, ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1), ∑ j ∈ Finset.range (v + 1),
        if i + f * a + j = v then (y ν).coeff i * (algebraMap (RatFunc Fq) K (Dk Fq (N + a))⁻¹) ^ (p ^ i) *
          ((z ν).coeff j) ^ (p ^ (i + f * N + f * a)) else 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · exfalso
      rw [h, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact h
  have htor : ∀ t : ℕ, p ^ t < Fintype.card Fq ^ N ↔ t < f * N := by
    intro t
    have hq : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, pow_mul]
    rw [hq, Nat.pow_lt_pow_iff_right (by omega : 1 < p)]
  have hqpow : ∀ b : ℕ, Fintype.card Fq ^ b = p ^ (f * b) := by
    intro b
    rw [hf, pow_mul]
  have htail : ∀ t : ℕ,
      (carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N).coeff t =
      if h : ∃ a : ℕ, t = f * (N + a) then
        algebraMap (RatFunc Fq) K (Dk Fq (N + Nat.find h))⁻¹ else 0 := by
    intro t
    have hsub : (carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N).coeff t =
        algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t)) -
          (if p ^ t < Fintype.card Fq ^ N then
            algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t)) else 0) := rfl
    rw [hsub]
    by_cases hlt : t < f * N
    · have hpowlt : p ^ t < Fintype.card Fq ^ N := (htor t).mpr hlt
      rw [if_pos hpowlt, sub_self]
      symm
      rw [dif_neg]
      rintro ⟨a, rfl⟩
      have : f * N ≤ f * (N + a) := Nat.mul_le_mul_left f (Nat.le_add_right N a)
      omega
    · have hpowge : ¬ p ^ t < Fintype.card Fq ^ N := fun hp => hlt ((htor t).mp hp)
      rw [if_neg hpowge, sub_zero]
      by_cases h : ∃ a : ℕ, t = f * (N + a)
      · rw [dif_pos h]
        let a := Nat.find h
        have ha : t = f * (N + a) := by
          dsimp only [a]
          exact Nat.find_spec h
        have hwit : ∃ b : ℕ, p ^ t = Fintype.card Fq ^ b := by
          refine ⟨N + a, ?_⟩
          calc p ^ t = p ^ (f * (N + a)) := by rw [ha]
            _ = (p ^ f) ^ (N + a) := pow_mul p f (N + a)
            _ = Fintype.card Fq ^ (N + a) := by rw [hf]
        unfold expCoeff
        rw [dif_pos hwit]
        have hspec := Nat.find_spec hwit
        rw [hqpow] at hspec
        have htb : t = f * Nat.find hwit := Nat.pow_right_injective hp2 hspec
        have hfind : Nat.find hwit = N + Nat.find h := by
          have hm := Nat.eq_of_mul_eq_mul_left hfpos (htb.symm.trans ha)
          simpa [a] using hm
        rw [hfind]
      · have hnex : ¬ ∃ b : ℕ, p ^ t = Fintype.card Fq ^ b := by
          rintro ⟨b, hb⟩
          have h1 : p ^ t = p ^ (f * b) := by
            calc p ^ t = Fintype.card Fq ^ b := hb
              _ = p ^ (f * b) := hqpow b
          have htb : t = f * b := Nat.pow_right_injective hp2 h1
          have htge : f * N ≤ t := le_of_not_gt hlt
          have hbge : N ≤ b := by
            rw [htb] at htge
            exact Nat.le_of_mul_le_mul_left htge hfpos
          apply h
          refine ⟨b - N, ?_⟩
          rw [htb]
          congr 1
          omega
        rw [dif_neg h]
        unfold expCoeff
        rw [dif_neg hnex]
        rw [map_zero]
  let T := carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N
  let cc : ℕ → K := fun a => algebraMap (RatFunc Fq) K (Dk Fq (N + a))⁻¹
  let m := f * N + v
  have htail_sum : ∀ t : ℕ, t ≤ m → T.coeff t =
      ∑ a ∈ Finset.range (v + 1), if t = f * (N + a) then cc a else 0 := by
    intro t ht
    by_cases h : ∃ a : ℕ, t = f * (N + a)
    · have hT : T.coeff t = cc (Nat.find h) := by
        dsimp only [T, cc]
        rw [htail t, dif_pos h]
      rw [hT]
      let a0 := Nat.find h
      have ha0 : t = f * (N + a0) := by
        dsimp only [a0]; exact Nat.find_spec h
      have hle : f * a0 ≤ v := by
        have hmul : f * (N + a0) = f * N + f * a0 := by ring
        rw [hmul] at ha0
        omega
      have ha0_le_v : a0 ≤ v := by
        have h1 : 1 ≤ f := hfpos
        have h2 : a0 ≤ f * a0 := by
          simpa using Nat.mul_le_mul_right a0 h1
        omega
      have huniq : ∀ a ∈ Finset.range (v + 1), (t = f * (N + a)) → a = a0 := by
        intro a _ ha
        have hmul1 : f * (N + a) = f * N + f * a := by ring
        have hmul2 : f * (N + a0) = f * N + f * a0 := by ring
        rw [hmul1] at ha
        rw [hmul2] at ha0
        exact Nat.eq_of_mul_eq_mul_left hfpos (by omega)
      have hsum : (∑ a ∈ Finset.range (v + 1), if t = f * (N + a) then cc a else 0) = cc a0 := by
        rw [Finset.sum_eq_single a0]
        · rw [if_pos ha0]
        · intro a ha hne
          rw [if_neg (fun h' => hne (huniq a ha h'))]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega : a0 < v + 1)) hnot
      rw [hsum]
    · rw [htail t]
      rw [dif_neg h]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg]
      intro h'; exact h ⟨a, h'⟩
  have hmul_range : ∀ (a b : SkewSeries K p) (m : ℕ),
      (a * b).coeff m = ∑ i ∈ Finset.range (m + 1), a.coeff i * b.coeff (m - i) ^ (p ^ i) := by
    intro a b m
    rw [SkewSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => a.coeff i * b.coeff j ^ (p ^ i))]
  have htriple : ∀ ν : Fin n, (y ν * T * z ν).coeff m =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * (N + a) then
            (y ν).coeff l * (cc a) ^ (p ^ l) * (z ν).coeff (m - k) ^ (p ^ k) else 0 := by
    intro ν
    rw [hmul_range (y ν * T) (z ν) m]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hmul_range (y ν) T k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hkl : k - l ≤ m := by
      have hk' := Finset.mem_range.mp hk
      omega
    have hpowT : T.coeff (k - l) ^ (p ^ l) =
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * (N + a) then (cc a) ^ (p ^ l) else 0 := by
      rw [htail_sum (k - l) hkl]
      have hfrob : ∀ (u : ℕ → K),
          (∑ a ∈ Finset.range (v + 1), u a) ^ (p ^ l) =
            ∑ a ∈ Finset.range (v + 1), u a ^ (p ^ l) := by
        intro u
        simpa only [iterateFrobenius_def] using
          (map_sum (iterateFrobenius K p l) u (Finset.range (v + 1)))
      rw [hfrob]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : k - l = f * (N + a)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, zero_pow (pow_ne_zero l (Fact.out : p.Prime).ne_zero)]
    rw [hpowT]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : k - l = f * (N + a)
    · rw [if_pos hc, if_pos hc]
    · simp [hc]
  have hreindex : ∀ ν : Fin n,
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * (N + a) then
            (y ν).coeff l * (cc a) ^ (p ^ l) * (z ν).coeff (m - k) ^ (p ^ k) else 0)
      = ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1), ∑ j ∈ Finset.range (v + 1),
          if i + f * a + j = v then
            (y ν).coeff i * (cc a) ^ (p ^ i) *
              (z ν).coeff j ^ (p ^ (i + f * N + f * a)) else 0 := by
    intro ν
    let s1 : Finset (Σ k : ℕ, Σ l : ℕ, ℕ) :=
      (Finset.range (m + 1)).sigma (fun k =>
        (Finset.range (k + 1)).sigma (fun l => Finset.range (v + 1)))
    let s2 : Finset (Σ i : ℕ, Σ a : ℕ, ℕ) :=
      (Finset.range (v + 1)).sigma (fun i =>
        (Finset.range (v + 1)).sigma (fun a => Finset.range (v + 1)))
    let f1 : (Σ k : ℕ, Σ l : ℕ, ℕ) → K := fun x =>
      if x.1 - x.2.1 = f * (N + x.2.2) then
        (y ν).coeff x.2.1 * (cc x.2.2) ^ (p ^ x.2.1) *
          (z ν).coeff (m - x.1) ^ (p ^ x.1)
      else 0
    let g1 : (Σ i : ℕ, Σ a : ℕ, ℕ) → K := fun x =>
      if x.1 + f * x.2.1 + x.2.2 = v then
        (y ν).coeff x.1 * (cc x.2.1) ^ (p ^ x.1) *
          (z ν).coeff x.2.2 ^ (p ^ (x.1 + f * N + f * x.2.1))
      else 0
    have hL : (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (v + 1),
          if k - l = f * (N + a) then
            (y ν).coeff l * (cc a) ^ (p ^ l) * (z ν).coeff (m - k) ^ (p ^ k) else 0)
        = ∑ x ∈ s1, f1 x := by
      simp only [s1, Finset.sum_sigma]
      rfl
    have hR : (∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ j ∈ Finset.range (v + 1),
          if i + f * a + j = v then
            (y ν).coeff i * (cc a) ^ (p ^ i) *
              (z ν).coeff j ^ (p ^ (i + f * N + f * a)) else 0)
        = ∑ x ∈ s2, g1 x := by
      simp only [s2, Finset.sum_sigma]
      rfl
    rw [hL, hR]
    refine Finset.sum_bij_ne_zero
      (fun x _ _ => ⟨x.2.1, ⟨x.2.2, m - x.1⟩⟩)
      ?_ ?_ ?_ ?_
    · -- image membership
      rintro ⟨k, ⟨l, a⟩⟩ hx _hxf
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hk, hl, ha⟩ := hx
      have hl_le_k : l ≤ k := by omega
      have hcond : k - l = f * (N + a) := by
        by_contra hc
        exact _hxf (by simp [f1, hc])
      have hmul : f * (N + a) = f * N + f * a := by ring
      have hm_def : m = f * N + v := rfl
      have hlk : f * a + l ≤ v := by omega
      have hlv : l < v + 1 := by omega
      have hav : a < v + 1 := by
        have h1 : a ≤ f * a := by
          simpa using Nat.mul_le_mul_right a (Nat.succ_le_of_lt hfpos)
        omega
      have hmkv : m - k < v + 1 := by omega
      simp only [s2, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hlv, hav, hmkv⟩
    · -- injectivity
      rintro ⟨k₁, ⟨l₁, a₁⟩⟩ hx₁ _hxf₁ ⟨k₂, ⟨l₂, a₂⟩⟩ hx₂ _hxf₂ heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨hl, ha, hmk⟩ := heq
      subst hl; subst ha
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      have hk₁ := hx₁.1
      have hk₂ := hx₂.1
      have hkk : k₁ = k₂ := by omega
      subst hkk
      rfl
    · -- surjectivity onto nonzero terms
      intro b hb hbg
      rcases b with ⟨i, ⟨a, j⟩⟩
      simp only [s2, Finset.mem_sigma, Finset.mem_range] at hb
      obtain ⟨hi, ha, hj⟩ := hb
      have hcond : i + f * a + j = v := by
        by_contra hc
        exact hbg (by simp [g1, hc])
      have hm_def : m = f * N + v := rfl
      refine ⟨⟨m - j, ⟨i, a⟩⟩, ?_, ?_, ?_⟩
      · simp only [s1, Finset.mem_sigma, Finset.mem_range]
        have h1 : i ≤ m - j := by omega
        have h2 : m - j < m + 1 := by omega
        exact ⟨h2, by omega, ha⟩
      · -- f1 of preimage is not zero
        have hne : f1 ⟨m - j, ⟨i, a⟩⟩ = g1 ⟨i, ⟨a, j⟩⟩ := by
          have hkcond : (m - j) - i = f * (N + a) := by
            have hmul : f * (N + a) = f * N + f * a := by ring
            have hm_def : m = f * N + v := rfl
            omega
          have hsub : m - (m - j) = j := by omega
          have hi_eq : i + f * N + f * a = m - j := by
            have hmul : f * (N + a) = f * N + f * a := by ring
            have hm_def : m = f * N + v := rfl
            omega
          simp only [f1, g1, if_pos hkcond, hsub]
          rw [if_pos hcond]
          have hzexp : p ^ (i + f * N + f * a) = p ^ (m - j) := by rw [hi_eq]
          rw [hzexp]
        rw [hne]
        exact hbg
      · have hsub : m - (m - j) = j := by omega
        simp only [hsub]
    · -- term equality on nonzero terms
      rintro ⟨k, ⟨l, a⟩⟩ hx hxf
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hk, hl, ha⟩ := hx
      have hcond : k - l = f * (N + a) := by
        by_contra hc
        exact hxf (by simp [f1, hc])
      have hm_def : m = f * N + v := rfl
      have hmul : f * (N + a) = f * N + f * a := by ring
      have hl_le : l ≤ k := by omega
      have hk_eq : k = f * N + f * a + l := by omega
      have hsumcond : l + f * a + (m - k) = v := by omega
      have hexp : l + f * N + f * a = k := by omega
      simp only [f1, g1, if_pos hcond, if_pos hsumcond]
      rw [hexp]
  have hsum_coeff : (∑ ν, y ν * T * z ν).coeff m =
      ∑ ν, (y ν * T * z ν).coeff m := by
    let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff m, rfl⟩, fun a b => rfl⟩
    exact map_sum cH (fun ν => y ν * T * z ν) Finset.univ
  calc (∑ ν, y ν * (carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N) * z ν).coeff (f * N + v)
      = (∑ ν, y ν * T * z ν).coeff m := rfl
    _ = ∑ ν, (y ν * T * z ν).coeff m := hsum_coeff
    _ = ∑ ν, ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1), ∑ j ∈ Finset.range (v + 1),
          if i + f * a + j = v then (y ν).coeff i * (algebraMap (RatFunc Fq) K (Dk Fq (N + a))⁻¹) ^ (p ^ i) *
            ((z ν).coeff j) ^ (p ^ (i + f * N + f * a)) else 0 := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [htriple ν, hreindex ν]

/-- **E17q-3b. Main term, exact formula.** `Σ_{i≤v} Σ_ν (y_ν𝓔)ᵢ d_N^{p^i} z_{ν,v−i}^{p^i q^N}`
equals `Σ_{i + fa + j = v} yᵢ (D_a⁻¹)^{p^i} d_N^{p^{i+fa}} zⱼ^{p^{i+fa} q^N}`. -/
theorem coeff_main_eq [Algebra (RatFunc Fq) K] (f : ℕ) (hf : Fintype.card Fq = p ^ f) {n : ℕ}
    (y z : Fin n → SkewSeries K p) (N v : ℕ) :
    ∑ i ∈ Finset.range (v + 1), ∑ ν, (y ν * carlitzOp (Fq := Fq) K p).coeff i *
        (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
        ((z ν).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N) =
      ∑ ν, ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1), ∑ j ∈ Finset.range (v + 1),
        if i + f * a + j = v then (y ν).coeff i * (algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹) ^ (p ^ i) *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ (i + f * a)) *
          ((z ν).coeff j) ^ (p ^ (i + f * a) * Fintype.card Fq ^ N) else 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · exfalso
      rw [h, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact h
  have hqpow : ∀ b : ℕ, Fintype.card Fq ^ b = p ^ (f * b) := by
    intro b
    rw [hf, pow_mul]
  let E := carlitzOp (Fq := Fq) K p
  let dN := algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹
  have hE_coeff : ∀ t : ℕ, E.coeff t =
      if h : ∃ a : ℕ, t = f * a then
        algebraMap (RatFunc Fq) K (Dk Fq (Nat.find h))⁻¹ else 0 := by
    intro t
    dsimp only [E]
    change algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t)) = _
    by_cases h : ∃ a : ℕ, t = f * a
    · rw [dif_pos h]
      let a := Nat.find h
      have ha : t = f * a := by
        dsimp only [a]; exact Nat.find_spec h
      have hwit : ∃ b : ℕ, p ^ t = Fintype.card Fq ^ b := by
        refine ⟨a, ?_⟩
        calc p ^ t = p ^ (f * a) := by rw [ha]
          _ = (p ^ f) ^ a := pow_mul p f a
          _ = Fintype.card Fq ^ a := by rw [hf]
      unfold expCoeff
      rw [dif_pos hwit]
      have hspec := Nat.find_spec hwit
      rw [hqpow] at hspec
      have htb : t = f * Nat.find hwit := Nat.pow_right_injective hp2 hspec
      have hfind : Nat.find hwit = Nat.find h := by
        have hm := Nat.eq_of_mul_eq_mul_left hfpos (htb.symm.trans ha)
        simpa [a] using hm
      rw [hfind]
    · rw [dif_neg h]
      have hnex : ¬ ∃ b : ℕ, p ^ t = Fintype.card Fq ^ b := by
        rintro ⟨b, hb⟩
        have h1 : p ^ t = p ^ (f * b) := by
          calc p ^ t = Fintype.card Fq ^ b := hb
            _ = p ^ (f * b) := hqpow b
        have htb : t = f * b := Nat.pow_right_injective hp2 h1
        exact h ⟨b, htb⟩
      change algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t)) = 0
      unfold expCoeff
      rw [dif_neg hnex]
      rw [map_zero]
  have hE_fa : ∀ a : ℕ, E.coeff (f * a) = algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹ := by
    intro a
    have h : ∃ a' : ℕ, f * a = f * a' := ⟨a, rfl⟩
    have hval := hE_coeff (f * a)
    rw [dif_pos h] at hval
    rw [hval]
    have hfind : Nat.find h = a := by
      exact (Nat.eq_of_mul_eq_mul_left hfpos (Nat.find_spec h)).symm
    rw [hfind]
  have hmul_range : ∀ (a b : SkewSeries K p) (m : ℕ),
      (a * b).coeff m = ∑ i ∈ Finset.range (m + 1), a.coeff i * b.coeff (m - i) ^ (p ^ i) := by
    intro a b m
    rw [SkewSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => a.coeff i * b.coeff j ^ (p ^ i))]
  have hterm : ∀ ν : Fin n,
      (∑ i ∈ Finset.range (v + 1), (y ν * E).coeff i * dN ^ (p ^ i) *
          (z ν).coeff (v - i) ^ (p ^ i * Fintype.card Fq ^ N))
      = ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1), ∑ j ∈ Finset.range (v + 1),
          if i + f * a + j = v then
            (y ν).coeff i * (algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹) ^ (p ^ i) *
              dN ^ (p ^ (i + f * a)) *
              (z ν).coeff j ^ (p ^ (i + f * a) * Fintype.card Fq ^ N) else 0 := by
    intro ν
    let yn := y ν
    let zn := z ν
    let s1 : Finset (Σ i0 : ℕ, ℕ) :=
      (Finset.range (v + 1)).sigma (fun i0 => Finset.range (i0 + 1))
    let s2 : Finset (Σ i : ℕ, Σ a : ℕ, ℕ) :=
      (Finset.range (v + 1)).sigma (fun i =>
        (Finset.range (v + 1)).sigma (fun a => Finset.range (v + 1)))
    let f1 : (Σ i0 : ℕ, ℕ) → K := fun x =>
      yn.coeff x.2 * (E.coeff (x.1 - x.2)) ^ (p ^ x.2) *
        dN ^ (p ^ x.1) * zn.coeff (v - x.1) ^ (p ^ x.1 * Fintype.card Fq ^ N)
    let g1 : (Σ i : ℕ, Σ a : ℕ, ℕ) → K := fun x =>
      if x.1 + f * x.2.1 + x.2.2 = v then
        yn.coeff x.1 * (algebraMap (RatFunc Fq) K (Dk Fq x.2.1)⁻¹) ^ (p ^ x.1) *
          dN ^ (p ^ (x.1 + f * x.2.1)) *
          zn.coeff x.2.2 ^ (p ^ (x.1 + f * x.2.1) * Fintype.card Fq ^ N)
      else 0
    have hL : (∑ i0 ∈ Finset.range (v + 1), (yn * E).coeff i0 *
        dN ^ (p ^ i0) * zn.coeff (v - i0) ^ (p ^ i0 * Fintype.card Fq ^ N))
        = ∑ x ∈ s1, f1 x := by
      simp only [s1, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i0 _ => ?_
      rw [hmul_range yn E i0]
      simp only [Finset.sum_mul]
      rfl
    have hR : (∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1),
        ∑ j ∈ Finset.range (v + 1),
          if i + f * a + j = v then
            yn.coeff i * (algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹) ^ (p ^ i) *
              dN ^ (p ^ (i + f * a)) *
              zn.coeff j ^ (p ^ (i + f * a) * Fintype.card Fq ^ N) else 0)
        = ∑ x ∈ s2, g1 x := by
      simp only [s2, Finset.sum_sigma]
      rfl
    have hEx : ∀ x : (Σ i0 : ℕ, ℕ), f1 x ≠ 0 → ∃ a : ℕ, x.1 - x.2 = f * a := by
      rintro ⟨i0, k⟩ hx
      by_contra h
      apply hx
      have hE0 : E.coeff (i0 - k) = 0 := by
        simp [hE_coeff, h]
      have hEpow : E.coeff (i0 - k) ^ (p ^ k) = 0 := by
        rw [hE0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
      simp [f1, hEpow]
    rw [hL, hR]
    refine Finset.sum_bij_ne_zero
      (fun x _ hxf => ⟨x.2, ⟨(hEx x hxf).choose, v - x.1⟩⟩)
      ?_ ?_ ?_ ?_
    · -- membership
      rintro ⟨i0, k⟩ hx hxf
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hi0, hk⟩ := hx
      have ha_spec : i0 - k = f * (hEx ⟨i0, k⟩ hxf).choose :=
        (hEx ⟨i0, k⟩ hxf).choose_spec
      have hk_le : k ≤ i0 := by omega
      have hik : i0 = k + f * (hEx ⟨i0, k⟩ hxf).choose := by omega
      have hv1 : k < v + 1 := by omega
      have hfa_le : f * (hEx ⟨i0, k⟩ hxf).choose ≤ v := by omega
      have hav : (hEx ⟨i0, k⟩ hxf).choose < v + 1 := by
        have h1 : (hEx ⟨i0, k⟩ hxf).choose ≤ f * (hEx ⟨i0, k⟩ hxf).choose := by
          simpa using Nat.mul_le_mul_right (hEx ⟨i0, k⟩ hxf).choose
            (Nat.succ_le_of_lt hfpos)
        omega
      have hjv : v - i0 < v + 1 := by omega
      simp only [s2, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hv1, hav, hjv⟩
    · -- injectivity
      rintro ⟨i01, k1⟩ hx1 hxf1 ⟨i02, k2⟩ hx2 hxf2 heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨hk, ha, hj⟩ := heq
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx1 hx2
      have hi01_le : i01 ≤ v := by omega
      have hi02_le : i02 ≤ v := by omega
      have hi0eq : i01 = i02 := by omega
      subst hk
      subst hi0eq
      rfl
    · -- surjectivity
      intro b hb hbg
      rcases b with ⟨i, ⟨a, j⟩⟩
      simp only [s2, Finset.mem_sigma, Finset.mem_range] at hb
      obtain ⟨hi, ha, hj⟩ := hb
      have hcond : i + f * a + j = v := by
        by_contra hc
        exact hbg (by simp [g1, hc])
      have hpre : (i + f * a) - i = f * a := by omega
      have hsubj : v - (i + f * a) = j := by omega
      have hf1eq : f1 ⟨i + f * a, i⟩ = g1 ⟨i, ⟨a, j⟩⟩ := by
        simp only [f1, g1, if_pos hcond, hpre, hE_fa, hsubj]
      have hxmem : (⟨i + f * a, i⟩ : Σ i0 : ℕ, ℕ) ∈ s1 := by
        simp only [s1, Finset.mem_sigma, Finset.mem_range]
        omega
      have hxne : f1 ⟨i + f * a, i⟩ ≠ 0 := by
        rw [hf1eq]; exact hbg
      refine ⟨⟨i + f * a, i⟩, hxmem, hxne, ?_⟩
      have hna : (hEx ⟨i + f * a, i⟩ hxne).choose = a := by
        have hs := (hEx ⟨i + f * a, i⟩ hxne).choose_spec
        have hpre' : (i + f * a) - i = f * (hEx ⟨i + f * a, i⟩ hxne).choose := hs
        have hmul_eq : f * a = f * (hEx ⟨i + f * a, i⟩ hxne).choose :=
          hpre.symm.trans hpre'
        exact (Nat.eq_of_mul_eq_mul_left hfpos hmul_eq).symm
      simp only [hna, hsubj]
    · -- term equality
      rintro ⟨i0, k⟩ hx hxf
      simp only [s1, Finset.mem_sigma, Finset.mem_range] at hx
      obtain ⟨hi0, hk⟩ := hx
      let hh := hEx ⟨i0, k⟩ hxf
      let a := hh.choose
      have ha_spec : i0 - k = f * a := hh.choose_spec
      have hk_le : k ≤ i0 := by omega
      have hik : i0 = k + f * a := by omega
      have hcond : k + f * a + (v - i0) = v := by omega
      simp only [f1, g1]
      dsimp only [a, hh] at hcond
      rw [if_pos hcond]
      have hEeq : E.coeff (i0 - k) = algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹ := by
        rw [ha_spec, hE_fa a]
      rw [hEeq]
      have hpoweq : p ^ i0 = p ^ (k + f * a) := by rw [hik]
      rw [hpoweq]
  have hswap : (∑ i ∈ Finset.range (v + 1), ∑ ν,
      (y ν * E).coeff i * dN ^ (p ^ i) *
        (z ν).coeff (v - i) ^ (p ^ i * Fintype.card Fq ^ N))
      = ∑ ν, ∑ i ∈ Finset.range (v + 1),
      (y ν * E).coeff i * dN ^ (p ^ i) *
        (z ν).coeff (v - i) ^ (p ^ i * Fintype.card Fq ^ N) := Finset.sum_comm
  calc (∑ i ∈ Finset.range (v + 1), ∑ ν, (y ν * carlitzOp (Fq := Fq) K p).coeff i *
        (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
        ((z ν).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N))
      = (∑ i ∈ Finset.range (v + 1), ∑ ν, (y ν * E).coeff i * dN ^ (p ^ i) *
          (z ν).coeff (v - i) ^ (p ^ i * Fintype.card Fq ^ N)) := rfl
    _ = ∑ ν, ∑ i ∈ Finset.range (v + 1), (y ν * E).coeff i * dN ^ (p ^ i) *
        (z ν).coeff (v - i) ^ (p ^ i * Fintype.card Fq ^ N) := hswap
    _ = ∑ ν, ∑ i ∈ Finset.range (v + 1), ∑ a ∈ Finset.range (v + 1), ∑ j ∈ Finset.range (v + 1),
        if i + f * a + j = v then (y ν).coeff i * (algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹) ^ (p ^ i) *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ (i + f * a)) *
          ((z ν).coeff j) ^ (p ^ (i + f * a) * Fintype.card Fq ^ N) else 0 := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        exact hterm ν

/-- **E17q-3c. Pole replacement, integral-away form** (R3 `pole_identity` + E17q-0e):
`D_{N+a}⁻¹ − D_a⁻¹ d_N^{q^a}` is integral away from `π` for `deg π = N > a`. -/
theorem integralAway_pole [Algebra (RatFunc Fq) K] (N a : ℕ) (hN : 1 ≤ N) (ha : a < N) {π : Fq[X]}
    (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N) :
    IntegralAway π (algebraMap (RatFunc Fq) K ((Dk Fq (N + a))⁻¹ -
      (Dk Fq a)⁻¹ * ((Dk Fq N)⁻¹) ^ (Fintype.card Fq ^ a))) := by
  exact integralAway_of_integralAtPoly _ (Arithmetic.pole_identity N a hN ha hm hi hd)

/-- **E17q-3. Pole replacement and expansion** (pole replacement and the expansion before the pair-tensor identity). At
index `fN + v`, `y (𝓔 − 𝓔_{<N}) z ≡ Σ_{i+j=v} (y𝓔)ᵢ d_N^{p^i} zⱼ^{p^i q^N}` modulo integral-away
elements: the tail coefficients `D_{N+a}⁻¹` are replaced by `D_a⁻¹ d_N^{q^a}` (R3
`pole_identity`, E17q-0e), and `τ^{fa} d_N = d_N^{q^a} τ^{fa}`. *asm*: E17q-3a, 3b, 3c and the
integral-away subring (E17q-0a); termwise `(D_{N+a}⁻¹)^{p^i} − (D_a⁻¹)^{p^i} d_N^{p^{i+fa}} =
(D_{N+a}⁻¹ − D_a⁻¹ d_N^{q^a})^{p^i}`. -/
theorem integralAway_tail_expansion [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq) (f : ℕ)
    (hf : Fintype.card Fq = p ^ f) {n : ℕ} (y z : Fin n → SkewSeries K p) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      (∀ ν t, t ≤ v → IntegralAway π ((y ν).coeff t) ∧ IntegralAway π ((z ν).coeff t)) →
      IntegralAway π ((∑ ν, y ν * (carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N) *
          z ν).coeff (f * N + v) -
        ∑ i ∈ Finset.range (v + 1), ∑ ν, (y ν * carlitzOp (Fq := Fq) K p).coeff i *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
          ((z ν).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)) := by
  classical
  refine ⟨v + 1, fun N hN π hm hi hd hyz => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hqpow : ∀ b : ℕ, Fintype.card Fq ^ b = p ^ (f * b) := by
    intro b
    rw [hf, pow_mul]
  let dN := algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
  rw [coeff_tail_eq (Fq := Fq) f hf y z N v,
    coeff_main_eq (Fq := Fq) f hf y z N v]
  rw [← Finset.sum_sub_distrib]
  refine (hI _).mp ?_
  refine Subring.sum_mem I fun ν _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Subring.sum_mem I fun i hi_mem => ?_
  rw [← Finset.sum_sub_distrib]
  refine Subring.sum_mem I fun a ha_mem => ?_
  rw [← Finset.sum_sub_distrib]
  refine Subring.sum_mem I fun j hj_mem => ?_
  by_cases hc : i + f * a + j = v
  · rw [if_pos hc, if_pos hc]
    have hi_le : i ≤ v := by
      have : i < v + 1 := Finset.mem_range.mp hi_mem
      omega
    have hj_le : j ≤ v := by
      have : j < v + 1 := Finset.mem_range.mp hj_mem
      omega
    have ha_le : a ≤ v := by
      have : a < v + 1 := Finset.mem_range.mp ha_mem
      omega
    have ha_lt : a < N := by omega
    let x : K := algebraMap (RatFunc Fq) K (Dk Fq (N + a))⁻¹
    let u : K := algebraMap (RatFunc Fq) K (Dk Fq a)⁻¹
    let vN : K := dN
    let ww : K := algebraMap (RatFunc Fq) K ((Dk Fq (N + a))⁻¹ -
      (Dk Fq a)⁻¹ * ((Dk Fq N)⁻¹) ^ (Fintype.card Fq ^ a))
    have hwint : IntegralAway π ww :=
      integralAway_pole (Fq := Fq) N a hN1 ha_lt hm hi hd
    have hwI : ww ∈ I := (hI _).mpr hwint
    have hcard : Fintype.card Fq ^ a = p ^ (f * a) := hqpow a
    have hwval : ww = x - u * vN ^ (p ^ (f * a)) := by
      simp only [ww, x, u, vN, dN, hcard, map_sub, map_mul, map_pow]
    have hpow : vN ^ (p ^ (i + f * a)) = (vN ^ (p ^ (f * a))) ^ (p ^ i) := by
      rw [show i + f * a = f * a + i by omega, pow_add, ← pow_mul]
    have hkey : x ^ (p ^ i) - u ^ (p ^ i) * vN ^ (p ^ (i + f * a)) = ww ^ (p ^ i) := by
      rw [hwval, hpow]
      have hmul : u ^ (p ^ i) * (vN ^ (p ^ (f * a))) ^ (p ^ i) =
          (u * vN ^ (p ^ (f * a))) ^ (p ^ i) := by rw [mul_pow]
      rw [hmul]
      have hsubpow : (x - u * vN ^ (p ^ (f * a))) ^ (p ^ i) =
          x ^ (p ^ i) - (u * vN ^ (p ^ (f * a))) ^ (p ^ i) := by
        simpa only [iterateFrobenius_def] using
          map_sub (iterateFrobenius K p i) x (u * vN ^ (p ^ (f * a)))
      rw [← hsubpow]
    have hE : p ^ (i + f * a) * Fintype.card Fq ^ N = p ^ (i + f * N + f * a) := by
      rw [hqpow N, ← pow_add]
      congr 1
      omega
    have hyI : (y ν).coeff i ∈ I := (hI _).mpr ((hyz ν i hi_le).1)
    have hzI : (z ν).coeff j ∈ I := (hI _).mpr ((hyz ν j hj_le).2)
    have hterm : (y ν).coeff i * x ^ (p ^ i) * (z ν).coeff j ^ (p ^ (i + f * N + f * a)) -
        (y ν).coeff i * u ^ (p ^ i) * vN ^ (p ^ (i + f * a)) *
          (z ν).coeff j ^ (p ^ (i + f * a) * Fintype.card Fq ^ N) =
        (y ν).coeff i * ww ^ (p ^ i) * (z ν).coeff j ^ (p ^ (i + f * N + f * a)) := by
      rw [hE]
      have hfactor : (y ν).coeff i * x ^ (p ^ i) * (z ν).coeff j ^ (p ^ (i + f * N + f * a)) -
          (y ν).coeff i * u ^ (p ^ i) * vN ^ (p ^ (i + f * a)) *
            (z ν).coeff j ^ (p ^ (i + f * N + f * a)) =
          ((y ν).coeff i * (x ^ (p ^ i) - u ^ (p ^ i) * vN ^ (p ^ (i + f * a)))) *
            (z ν).coeff j ^ (p ^ (i + f * N + f * a)) := by ring
      rw [hfactor, hkey]
    rw [hterm]
    refine I.mul_mem (I.mul_mem hyI ?_) (I.pow_mem hzI _)
    exact I.pow_mem hwI _
  · rw [if_neg hc, if_neg hc]
    simpa using I.zero_mem

/-- **E17q-4. Integrality of the pair sums** (algebraic case). For kernel matrices `L, R` with
truncated integrality: apply E17q-1 to row `α` of `L`, column `β` of `R`, `M' = P + Q𝓔_{<N}`, and
truncations at `fN − c`; the term `x' M' z'` has integral-away coefficients (E17q-2, E17q-0f), so
the coefficient at `fN + v` of `x Q (𝓔 − 𝓔_{<N}) z` is integral away; conclude with E17q-3. -/
theorem integralAway_pairSum [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq) (f : ℕ)
    (hf : Fintype.card Fq = p ^ f) {s n : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (hL : L * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0)
    (hR : (P + Q * carlitzMatrix (Fq := Fq) K p n) * R = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f R)
    (α : Fin s) (β : Fin n) (v : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway π (∑ i ∈ Finset.range (v + 1), ∑ ν,
        ((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
          ((R ν β).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · exfalso
      rw [h, pow_zero] at hf
      exact (Fintype.one_lt_card (α := Fq)).ne' (by simpa using hf)
    · exact h
  have hqpow : ∀ b : ℕ, Fintype.card Fq ^ b = p ^ (f * b) := by
    intro b
    rw [hf, pow_mul]
  obtain ⟨cL, N0L, hLtr⟩ := hLI
  obtain ⟨cR, N0R, hRtr⟩ := hRI
  choose dP hdP using fun ij : Fin s × Fin n => hP ij.1 ij.2
  choose dQ hdQ using fun ij : Fin s × Fin n => hQ ij.1 ij.2
  let DP := (Finset.univ : Finset (Fin s × Fin n)).sup dP
  let DQ := (Finset.univ : Finset (Fin s × Fin n)).sup dQ
  have hP_ev : ∀ idx : (Fin s × Fin n) × Fin DP, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
      N ≤ π.natDegree → IntegralAway π ((P idx.1.1 idx.1.2).coeff (idx.2 : ℕ)) :=
    fun idx => eventually_integralAway (Fq := Fq) _
      (hPa idx.1.1 idx.1.2 (idx.2 : ℕ))
  choose NP hNP using hP_ev
  have hQ_ev : ∀ idx : (Fin s × Fin n) × Fin DQ, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
      N ≤ π.natDegree → IntegralAway π ((Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ)) :=
    fun idx => eventually_integralAway (Fq := Fq) _
      (hQa idx.1.1 idx.1.2 (idx.2 : ℕ))
  choose NQ hNQ using hQ_ev
  let NPmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DP)).sup NP
  let NQmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DQ)).sup NQ
  let yvec : Fin n → SkewSeries K p := fun ν => (L * Q) α ν
  let zvec : Fin n → SkewSeries K p := fun ν => R ν β
  obtain ⟨N3, h3⟩ := integralAway_tail_expansion (Fq := Fq) (K := K) hp f hf yvec zvec v
  let cbig := max cL cR
  let N0 := max (max N0L N0R)
    (max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)))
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
    have h2 : max NPmax NQmax ≤
        max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) := le_max_left _ _
    have h3 : max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) ≤ N0 :=
      le_max_right _ _
    exact le_trans (le_trans h1 (le_trans h2 h3)) hN
  have hNQmax : NQmax ≤ N := by
    have h1 : NQmax ≤ max NPmax NQmax := le_max_right _ _
    have h2 : max NPmax NQmax ≤
        max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) := le_max_left _ _
    have h3 : max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) ≤ N0 :=
      le_max_right _ _
    exact le_trans (le_trans h1 (le_trans h2 h3)) hN
  have hN3 : N3 ≤ N := by
    have h1 : N3 ≤ max N3 (v + 2 * cbig + 3) := le_max_left _ _
    have h2 : max N3 (v + 2 * cbig + 3) ≤
        max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) := le_max_right _ _
    have h3 : max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) ≤ N0 :=
      le_max_right _ _
    exact le_trans (le_trans h1 (le_trans h2 h3)) hN
  have hNbig : v + 2 * cbig + 3 ≤ N := by
    have h1 : v + 2 * cbig + 3 ≤ max N3 (v + 2 * cbig + 3) := le_max_right _ _
    have h2 : max N3 (v + 2 * cbig + 3) ≤
        max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) := le_max_right _ _
    have h3 : max (max NPmax NQmax) (max N3 (v + 2 * cbig + 3)) ≤ N0 :=
      le_max_right _ _
    exact le_trans (le_trans h1 (le_trans h2 h3)) hN
  have hfN_le : N ≤ f * N := by
    have h1 : 1 ≤ f := hfpos
    simpa using Nat.mul_le_mul_right N h1
  have hfNbig : v + 2 * cbig + 2 < f * N := by omega
  have hcL_le : cL ≤ cbig := le_max_left _ _
  have hcR_le : cR ≤ cbig := le_max_right _ _
  have hL_big : v + cL < f * N := by omega
  have hR_big : v + cR < f * N := by omega
  let A := f * N - cbig - 1
  have hA_def : A = f * N - cbig - 1 := rfl
  have hA_cL : A + cL < f * N := by omega
  have hA_cR : A + cR < f * N := by omega
  have hvA : v < A := by omega
  have ht0lt : f * N + v < min (A + f * N) (2 * A) := by omega
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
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
  have coeff_mul_I : ∀ (a b : SkewSeries K p) (t : ℕ),
      (∀ u ≤ t, a.coeff u ∈ I) → (∀ u ≤ t, b.coeff u ∈ I) →
      (a * b).coeff t ∈ I := by
    intro a b t ha hb
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem I fun x hx => ?_
    have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact I.mul_mem (ha x.1 (by omega)) (I.pow_mem (hb x.2 (by omega)) _)
  have coeff_sum_fin : ∀ {ι : Type} (G : Finset ι) (g : ι → SkewSeries K p) (t : ℕ),
      (∑ a ∈ G, g a).coeff t = ∑ a ∈ G, (g a).coeff t := by
    intro ι G g t
    let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH g G
  have htorN : ∀ t : ℕ, p ^ t < Fintype.card Fq ^ N ↔ t < f * N := by
    intro t
    have hq : Fintype.card Fq ^ N = p ^ (f * N) := by rw [hf, pow_mul]
    rw [hq, Nat.pow_lt_pow_iff_right (by omega : 1 < p)]
  let T0 : SkewSeries K p :=
    carlitzOp (Fq := Fq) K p - carlitzOpTrunc (Fq := Fq) K p N
  have hT0zero : ∀ t < f * N, T0.coeff t = 0 := by
    intro t ht
    have hlt : p ^ t < Fintype.card Fq ^ N := (htorN t).mpr ht
    change (carlitzOp (Fq := Fq) K p).coeff t -
      (if p ^ t < Fintype.card Fq ^ N then (carlitzOp (Fq := Fq) K p).coeff t else 0) = 0
    rw [if_pos hlt, sub_self]
  let EN : Matrix (Fin n) (Fin n) (SkewSeries K p) :=
    Matrix.diagonal (fun _ => carlitzOpTrunc (Fq := Fq) K p N)
  let Fmat : Matrix (Fin n) (Fin n) (SkewSeries K p) := carlitzMatrix (Fq := Fq) K p n
  let M : Matrix (Fin s) (Fin n) (SkewSeries K p) := P + Q * Fmat
  let M' : Matrix (Fin s) (Fin n) (SkewSeries K p) := P + Q * EN
  have hFdiff : Fmat - EN = Matrix.diagonal (fun _ : Fin n => T0) := by
    apply Matrix.ext
    intro ν j
    by_cases hν : ν = j
    · subst hν
      simp [Fmat, EN, T0, carlitzMatrix]
    · simp [Fmat, EN, carlitzMatrix, Matrix.diagonal_apply_ne _ hν]
  have hMdiff : M - M' = Q * (Fmat - EN) := by
    change (P + Q * Fmat) - (P + Q * EN) = Q * (Fmat - EN)
    rw [Matrix.mul_sub]
    abel
  have hMM : ∀ i j t, t < f * N → ((M - M') i j).coeff t = 0 := by
    intro i j t ht
    rw [hMdiff, Matrix.mul_apply]
    have hsum : (∑ ν : Fin n, Q i ν * (Fmat - EN) ν j).coeff t =
        ∑ ν : Fin n, (Q i ν * (Fmat - EN) ν j).coeff t := by
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (Fmat - EN) ν j) Finset.univ
    rw [hsum]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hF0 : ((Fmat - EN) ν j).coeff x.2 = 0 := by
      rw [hFdiff]
      by_cases hν : ν = j
      · subst hν
        rw [show (Matrix.diagonal (fun _ : Fin n => T0)) ν ν = T0 from
          Matrix.diagonal_apply_eq _ _]
        exact hT0zero x.2 (by omega)
      · rw [show (Matrix.diagonal (fun _ : Fin n => T0)) ν j = 0 from
          Matrix.diagonal_apply_ne _ hν]
        rfl
    rw [hF0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
  let x : Fin s → SkewSeries K p := fun i => L α i
  let z : Fin n → SkewSeries K p := fun j => R j β
  let tr : SkewSeries K p → SkewSeries K p := fun a =>
    ⟨fun t => if t < A then a.coeff t else 0⟩
  let x' : Fin s → SkewSeries K p := fun i => tr (x i)
  let z' : Fin n → SkewSeries K p := fun j => tr (z j)
  have hx0 : ∀ j : Fin n, ∑ i : Fin s, x i * M i j = 0 := by
    intro j
    have h := congrFun (congrFun hL α) j
    simpa [x, M, Fmat, carlitzMatrix, Matrix.mul_apply] using h
  have hz0 : ∀ i : Fin s, ∑ j : Fin n, M i j * z j = 0 := by
    intro i
    have h := congrFun (congrFun hR i) β
    simpa [z, M, Fmat, carlitzMatrix, Matrix.mul_apply] using h
  have hxx : ∀ i : Fin s, ∀ t < A, (x i - x' i).coeff t = 0 := by
    intro i t ht
    simp [x', tr, ht]
  have hzz : ∀ j : Fin n, ∀ t < A, (z j - z' j).coeff t = 0 := by
    intro j t ht
    simp [z', tr, ht]
  have htrunc := trunc_identity (K := K) (p := p) M M' x x' z z' hx0 hz0 A (f * N) hxx hzz hMM
  have hx'_I : ∀ i : Fin s, ∀ t ≤ f * N + v, (x' i).coeff t ∈ I := by
    intro i t ht
    simp only [x', tr]
    by_cases htA : t < A
    · simp only [if_pos htA]
      apply (hI _).mpr
      exact hLtr N hNL π hm hi hd α i t (by omega)
    · simp only [if_neg htA]
      exact I.zero_mem
  have hz'_I : ∀ j : Fin n, ∀ t ≤ f * N + v, (z' j).coeff t ∈ I := by
    intro j t ht
    simp only [z', tr]
    by_cases htA : t < A
    · simp only [if_pos htA]
      apply (hI _).mpr
      exact hRtr N hNR π hm hi hd j β t (by omega)
    · simp only [if_neg htA]
      exact I.zero_mem
  have hEN_I : ∀ ν j t, (EN ν j).coeff t ∈ I := by
    intro ν j t
    by_cases hν : ν = j
    · subst hν
      rw [show EN ν ν = carlitzOpTrunc (Fq := Fq) K p N from Matrix.diagonal_apply_eq _ _]
      by_cases ht : t < f * N
      · have hlt : p ^ t < Fintype.card Fq ^ N := (htorN t).mpr ht
        have hcoeff : (carlitzOpTrunc (Fq := Fq) K p N).coeff t =
            (carlitzOp (Fq := Fq) K p).coeff t := by
          change (if p ^ t < Fintype.card Fq ^ N then
            (carlitzOp (Fq := Fq) K p).coeff t else 0) = _
          rw [if_pos hlt]
        rw [hcoeff]
        apply (hI _).mpr
        exact integralAway_coeff_carlitzOp hp f hf hm hi t (by rw [hd]; exact ht)
      · have hcoeff : (carlitzOpTrunc (Fq := Fq) K p N).coeff t = 0 := by
          change (if p ^ t < Fintype.card Fq ^ N then
            (carlitzOp (Fq := Fq) K p).coeff t else 0) = 0
          rw [if_neg (fun h => ht ((htorN t).mp h))]
        rw [hcoeff]
        exact I.zero_mem
    · rw [show EN ν j = 0 from Matrix.diagonal_apply_ne _ hν]
      exact I.zero_mem
  have hQEN_I : ∀ i j t, ((Q * EN) i j).coeff t ∈ I := by
    intro i j t
    have hsum : ((Q * EN) i j).coeff t =
        ∑ ν : Fin n, (Q i ν * EN ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * EN ν j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem I fun ν _ => ?_
    exact coeff_mul_I (Q i ν) (EN ν j) t (fun u _ => hQ_I i ν u) (fun u _ => hEN_I ν j u)
  have hM'_I : ∀ i j t, (M' i j).coeff t ∈ I := by
    intro i j t
    have h : (M' i j).coeff t =
        (P i j).coeff t + ((Q * EN) i j).coeff t := rfl
    rw [h]
    exact I.add_mem (hP_I i j t) (hQEN_I i j t)
  have htriple_I : ∀ {a b c : SkewSeries K p} {t : ℕ},
      (∀ u ≤ t, a.coeff u ∈ I) → (∀ u ≤ t, b.coeff u ∈ I) →
      (∀ u ≤ t, c.coeff u ∈ I) → (a * b * c).coeff t ∈ I := by
    intro a b c t ha hb hc
    have hab : ∀ u ≤ t, (a * b).coeff u ∈ I := fun u hu =>
      coeff_mul_I a b u (fun v hv => ha v (by omega)) (fun v hv => hb v (by omega))
    exact coeff_mul_I (a * b) c t hab hc
  have hS2I : (∑ i : Fin s, ∑ j : Fin n, x' i * M' i j * z' j).coeff (f * N + v) ∈ I := by
    rw [coeff_sum_fin Finset.univ _ (f * N + v)]
    refine Subring.sum_mem I fun i _ => ?_
    rw [coeff_sum_fin Finset.univ _ (f * N + v)]
    refine Subring.sum_mem I fun j _ => ?_
    exact htriple_I (fun u hu => hx'_I i u hu) (fun u _ => hM'_I i j u)
      (fun u hu => hz'_I j u hu)
  let S1 := ∑ i : Fin s, ∑ j : Fin n, x i * (M i j - M' i j) * z j
  let S2 := ∑ i : Fin s, ∑ j : Fin n, x' i * M' i j * z' j
  have hS2I' : (S2).coeff (f * N + v) ∈ I := hS2I
  have hsplit : (∑ i : Fin s, ∑ j : Fin n,
      (x i * (M i j - M' i j) * z j + x' i * M' i j * z' j)) = S1 + S2 := by
    simp only [S1, S2, Finset.sum_add_distrib]
  have h0 := htrunc (f * N + v) ht0lt
  rw [hsplit, SkewSeries.coeff_add] at h0
  have hS1I : (S1).coeff (f * N + v) ∈ I := by
    have hneg : - (S2).coeff (f * N + v) ∈ I := I.neg_mem hS2I'
    have hEq : (S1).coeff (f * N + v) = - (S2).coeff (f * N + v) := by
      have h := congrArg (fun t : K => t - (S2).coeff (f * N + v)) h0
      simpa using h
    rwa [hEq]
  have hS1_eq : S1 = ∑ ν : Fin n, yvec ν * T0 * zvec ν := by
    calc S1 = ∑ i : Fin s, ∑ j : Fin n,
          x i * (Q * Matrix.diagonal (fun _ : Fin n => T0)) i j * z j := by
            simp only [S1, ← Matrix.sub_apply, hMdiff, hFdiff]
      _ = ∑ i : Fin s, ∑ j : Fin n, x i * (Q i j * T0) * z j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_diagonal]
      _ = ∑ j : Fin n, ∑ i : Fin s, x i * (Q i j * T0) * z j := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin s, x i * Q i j) * T0 * z j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            noncomm_ring
      _ = ∑ ν : Fin n, yvec ν * T0 * zvec ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp only [x, z, yvec, zvec, Matrix.mul_apply]
  have hyz : ∀ ν t, t ≤ v →
      IntegralAway π ((yvec ν).coeff t) ∧ IntegralAway π ((zvec ν).coeff t) := by
    intro ν t ht
    constructor
    · apply (hI _).mp
      have hsum : ((L * Q) α ν).coeff t =
          ∑ i : Fin s, (L α i * Q i ν).coeff t := by
        rw [Matrix.mul_apply]
        let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
        exact map_sum cH (fun i => L α i * Q i ν) Finset.univ
      change ((L * Q) α ν).coeff t ∈ I
      rw [hsum]
      refine Subring.sum_mem I fun i _ => ?_
      exact coeff_mul_I (L α i) (Q i ν) t
        (fun u hu => (hI _).mpr (hLtr N hNL π hm hi hd α i u (by omega)))
        (fun u hu => hQ_I i ν u)
    · exact hRtr N hNR π hm hi hd ν β t (by omega)
  have h3res := h3 N hN3 π hm hi hd hyz
  have hdiffI : ((∑ ν : Fin n, yvec ν * T0 * zvec ν).coeff (f * N + v) -
      ∑ i ∈ Finset.range (v + 1), ∑ ν : Fin n,
        (yvec ν * carlitzOp (Fq := Fq) K p).coeff i *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
          ((zvec ν).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)) ∈ I :=
    (hI _).mpr h3res
  have htailI : (∑ ν : Fin n, yvec ν * T0 * zvec ν).coeff (f * N + v) ∈ I := by
    have hc := congrArg (fun a : SkewSeries K p => a.coeff (f * N + v)) hS1_eq
    rw [← hc]
    exact hS1I
  have hyF : ∀ ν : Fin n, yvec ν * carlitzOp (Fq := Fq) K p =
      (L * Q * carlitzMatrix (Fq := Fq) K p n) α ν := by
    intro ν
    rw [show L * Q * carlitzMatrix (Fq := Fq) K p n =
        (L * Q) * Matrix.diagonal (fun _ : Fin n => carlitzOp (Fq := Fq) K p) from rfl,
      Matrix.mul_diagonal]
  have hmainEq : (∑ i ∈ Finset.range (v + 1), ∑ ν : Fin n,
        (yvec ν * carlitzOp (Fq := Fq) K p).coeff i *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
          ((zvec ν).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)) =
      (∑ i ∈ Finset.range (v + 1), ∑ ν : Fin n,
        ((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
          ((R ν β).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hyF ν]
  have hmainI : (∑ i ∈ Finset.range (v + 1), ∑ ν : Fin n,
        ((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i *
          (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
          ((R ν β).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)) ∈ I := by
    have hsub := I.sub_mem htailI hdiffI
    rw [← hmainEq]
    convert hsub using 1
    abel
  exact (hI _).mp hmainI

/-- **E17q-5a-1. Some `p`-power of an algebraic element is separable**
(`minpoly` is a polynomial in `X^{p^m}` with separable contraction). -/
theorem exists_pow_isSeparable [Algebra (RatFunc Fq) K] (x : K) (hx : IsAlgebraic (RatFunc Fq) x) :
    ∃ m : ℕ, IsSeparable (RatFunc Fq) (x ^ (p ^ m)) := by
  classical
  have hCharBase_ring : CharP (RatFunc Fq) (ringChar Fq) := inferInstance
  have hdiv : ringChar Fq ∣ p := by
    have hzero : ((p : ℕ) : RatFunc Fq) = 0 := by
      apply (algebraMap (RatFunc Fq) K).injective
      rw [map_natCast, map_zero]
      exact CharP.cast_eq_zero K p
    exact (CharP.cast_eq_zero_iff (RatFunc Fq) (ringChar Fq) p).mp hzero
  have hrc_ne_one : ringChar Fq ≠ 1 :=
    (CharP.char_is_prime Fq (ringChar Fq)).ne_one
  have hrc_eq : ringChar Fq = p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv with h1 | hp
    · exact absurd h1 hrc_ne_one
    · exact hp
  haveI : CharP (RatFunc Fq) p := CharP.congr (ringChar Fq) hrc_eq
  let E : IntermediateField (RatFunc Fq) K := IntermediateField.adjoin (RatFunc Fq) {x}
  haveI : FiniteDimensional (RatFunc Fq) E :=
    IntermediateField.finiteDimensional_adjoin (S := {x}) fun y hy => by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hx.isIntegral
  haveI : ExpChar E p :=
    expChar_of_injective_algebraMap (algebraMap (RatFunc Fq) E).injective p
  haveI : FiniteDimensional (separableClosure (RatFunc Fq) E) E := inferInstance
  haveI : ExpChar (separableClosure (RatFunc Fq) E) p :=
    expChar_of_injective_algebraMap
      (algebraMap (RatFunc Fq) (separableClosure (RatFunc Fq) E)).injective p
  haveI : IsPurelyInseparable (separableClosure (RatFunc Fq) E) E := inferInstance
  haveI : IsPurelyInseparable.HasExponent (separableClosure (RatFunc Fq) E) E := inferInstance
  refine ⟨IsPurelyInseparable.exponent (separableClosure (RatFunc Fq) E) E, ?_⟩
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self (RatFunc Fq) x⟩
  have hsepE : IsSeparable (RatFunc Fq)
      (y ^ (p ^ IsPurelyInseparable.exponent (separableClosure (RatFunc Fq) E) E)) := by
    obtain ⟨z, hz⟩ := IsPurelyInseparable.exponent_def'
      (separableClosure (RatFunc Fq) E) p y
    rw [← hz]
    exact mem_separableClosure_iff.mp z.2
  have hmap := hsepE.map E.val Subtype.val_injective
  simpa [y] using hmap

/-- **E17q-5a-2. Finite Galois hull inside `K`.** Finitely many separable elements of the
algebraically closed `K` lie in a finite Galois intermediate field (normal closure of
`k(x₁,…,x_s)` inside `algebraicClosure k K`, which is normal over `k`; map back to `K`). -/
theorem exists_galois_hull [Algebra (RatFunc Fq) K] [IsAlgClosed K] (S : Finset K)
    (hS : ∀ x ∈ S, IsSeparable (RatFunc Fq) x) :
    ∃ E : IntermediateField (RatFunc Fq) K, FiniteDimensional (RatFunc Fq) E ∧
      IsGalois (RatFunc Fq) E ∧ ∀ x ∈ S, x ∈ E := by
  classical
  let L : IntermediateField (RatFunc Fq) K := algebraicClosure (RatFunc Fq) K
  let S_L : Finset L := S.attach.image (fun x => (⟨x.1, mem_algebraicClosure_iff.mpr
      (hS x.1 x.2).isIntegral.isAlgebraic⟩ : L))
  let F0 : IntermediateField (RatFunc Fq) L :=
    IntermediateField.adjoin (RatFunc Fq) (S_L : Set L)
  have hF0_sep : Algebra.IsSeparable (RatFunc Fq) F0 := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact IsSeparable.of_algHom (RatFunc Fq) (L.val : L →ₐ[RatFunc Fq] K) (by simpa using hS x.1 x.2)
  haveI : Algebra.IsSeparable (RatFunc Fq) F0 := hF0_sep
  haveI : Finite (S_L : Set L) := S_L.finite_toSet
  have hF0_fin : FiniteDimensional (RatFunc Fq) F0 := by
    refine IntermediateField.finiteDimensional_adjoin (S := (S_L : Set L)) fun z hz => ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact (IsSeparable.of_algHom (RatFunc Fq) (L.val : L →ₐ[RatFunc Fq] K)
      (by simpa using hS x.1 x.2)).isIntegral
  haveI : FiniteDimensional (RatFunc Fq) F0 := hF0_fin
  let E_L : IntermediateField (RatFunc Fq) L :=
    IntermediateField.normalClosure (RatFunc Fq) F0 L
  haveI : FiniteDimensional (RatFunc Fq) E_L :=
    normalClosure.is_finiteDimensional (RatFunc Fq) F0 L
  haveI : IsGalois (RatFunc Fq) E_L :=
    IsGalois.normalClosure_of_isSeparable (RatFunc Fq) F0 L
  let E : IntermediateField (RatFunc Fq) K :=
    E_L.map (L.val : L →ₐ[RatFunc Fq] K)
  refine ⟨E, ?_, ?_, ?_⟩
  · exact LinearEquiv.finiteDimensional
      (IntermediateField.equivMap E_L (L.val : L →ₐ[RatFunc Fq] K)).toLinearEquiv
  · exact IsGalois.of_algEquiv
      (IntermediateField.equivMap E_L (L.val : L →ₐ[RatFunc Fq] K))
  · intro x hx
    let xL : L := ⟨x, mem_algebraicClosure_iff.mpr (hS x hx).isIntegral.isAlgebraic⟩
    have hxSL : xL ∈ S_L := by
      refine Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach S ⟨x, hx⟩, ?_⟩
      rfl
    have hxF0 : xL ∈ F0 :=
      IntermediateField.subset_adjoin (RatFunc Fq) (S_L : Set L) (by simpa using hxSL)
    have hxEL : xL ∈ E_L := IntermediateField.le_normalClosure F0 hxF0
    show x ∈ E_L.map (L.val : L →ₐ[RatFunc Fq] K)
    rw [IntermediateField.mem_map]
    exact ⟨xL, hxEL, rfl⟩

/-- **E17q-5a. Finite Galois model.** Finitely many algebraic elements of `K` have, from some
`p^{m₀}`-th power on, all powers in one finite Galois `E/k` inside `K` (`x^{p^{m₀}}` is separable).
*asm*: E17q-5a-1 (take `m₀` = max), E17q-5a-2 for the `x^{p^{m₀}}`, closure under powers. -/
theorem exists_galois_model [Algebra (RatFunc Fq) K] [IsAlgClosed K] (S : Finset K)
    (hS : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x) :
    ∃ (m₀ : ℕ) (E : IntermediateField (RatFunc Fq) K), FiniteDimensional (RatFunc Fq) E ∧
      IsGalois (RatFunc Fq) E ∧ ∀ x ∈ S, ∀ m ≥ m₀, x ^ (p ^ m) ∈ E := by
  classical
  have hm : ∀ x ∈ S, ∃ m : ℕ, IsSeparable (RatFunc Fq) (x ^ (p ^ m)) :=
    fun x hx => exists_pow_isSeparable x (hS x hx)
  choose m hmsep using hm
  let m₀ : ℕ := S.attach.sup fun x => m x.1 x.2
  let T : Finset K := S.attach.image fun x => x.1 ^ (p ^ m x.1 x.2)
  have hT : ∀ y ∈ T, IsSeparable (RatFunc Fq) y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact hmsep x.1 x.2
  obtain ⟨E, hEfin, hEgal, hEcont⟩ := exists_galois_hull T hT
  refine ⟨m₀, E, hEfin, hEgal, fun x hxS k hk => ?_⟩
  have hle : m x hxS ≤ m₀ :=
    Finset.le_sup (f := fun x : {x // x ∈ S} => m x.1 x.2)
      (Finset.mem_attach S ⟨x, hxS⟩)
  have hxT : x ^ (p ^ m x hxS) ∈ T := by
    refine Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_attach S ⟨x, hxS⟩, ?_⟩
    rfl
  have hxE : x ^ (p ^ m x hxS) ∈ E := hEcont _ hxT
  have hle' : m x hxS ≤ k := le_trans hle hk
  have heq : x ^ (p ^ k) = (x ^ (p ^ m x hxS)) ^ (p ^ (k - m x hxS)) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle']
  rw [heq]
  have hmemE := E.pow_mem hxE ((p ^ (k - m x hxS) : ℕ) : ℤ)
  rwa [zpow_natCast] at hmemE

/-- **E17q-5b. Integral away implies integral at every prime above `π`** in a finite model. -/
theorem integralAt_of_integralAway [Algebra (RatFunc Fq) K] (E : Type*) [Field E]
    [Algebra (RatFunc Fq) E] [Algebra Fq[X] E] [IsScalarTower Fq[X] (RatFunc Fq) E]
    [FiniteDimensional (RatFunc Fq) E] (ι : E →ₐ[RatFunc Fq] K) {π : Fq[X]} (hπ : Irreducible π)
    (x : E) (hx : IntegralAway π (ι x)) (P : Ideal (integralClosure Fq[X] E)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] E)) = Ideal.span {π}) :
    Arithmetic.IntegralAt P x := by
  obtain ⟨d, hd, hint⟩ := hx
  let f : Fq[X] →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))
  letI : Algebra Fq[X] K := f.toAlgebra
  haveI : IsScalarTower Fq[X] (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint' : IsIntegral Fq[X] (f d * ι x) := hint
  let ι' : E →ₐ[Fq[X]] K := ι.restrictScalars Fq[X]
  have hE : IsIntegral Fq[X] (algebraMap Fq[X] E d * x) := by
    rw [← isIntegral_algHom_iff ι' ι.injective]
    have : ι' (algebraMap Fq[X] E d * x) = f d * ι x := by
      show ι (algebraMap Fq[X] E d * x) = f d * ι x
      rw [map_mul, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) E d, AlgHom.commutes]
      rfl
    rw [this]; exact hint'
  refine ⟨⟨algebraMap Fq[X] E d * x, hE⟩, algebraMap Fq[X] (integralClosure Fq[X] E) d,
    fun hdP => ?_, rfl⟩
  have hmem : d ∈ P.comap (algebraMap Fq[X] (integralClosure Fq[X] E)) := hdP
  rw [hPπ, Ideal.mem_span_singleton] at hmem
  exact hd hmem

/-- **E17q-5c. Undoing the Frobenius normalization.** `x ↦ x^{1/e}` turns
`E ⊗_{kₑ} E` into `K ⊗_k K` semilinearly, so `Σ a'⊗b' = 0` with `a' = a^e`, `b' = b^e` gives
`Σ a ⊗ b = 0`. -/
theorem tensor_eq_zero_of_pow [Algebra (RatFunc Fq) K] [PerfectRing K p] (E : Type*) [Field E]
    [Algebra (RatFunc Fq) E] [Algebra Fq[X] E] [IsScalarTower Fq[X] (RatFunc Fq) E] [CharP E p]
    (ι : E →ₐ[RatFunc Fq] K) (m : ℕ) {r : ℕ} (a b : Fin r → K) (a' b' : Fin r → E)
    (ha : ∀ ν, ι (a' ν) = a ν ^ (p ^ m)) (hb : ∀ ν, ι (b' ν) = b ν ^ (p ^ m))
    (h0 : (∑ ν, a' ν ⊗ₜ[Arithmetic.kPow Fq E p m] b' ν : E ⊗[Arithmetic.kPow Fq E p m] E) = 0) :
    (∑ ν, a ν ⊗ₜ[RatFunc Fq] b ν : K ⊗[RatFunc Fq] K) = 0 := by
  classical
  let kp : Subfield E := Arithmetic.kPow Fq E p m
  let ψ : RatFunc Fq ≃+* kp := RingEquiv.ofBijective
    (((iterateFrobenius E p m).comp (algebraMap (RatFunc Fq) E)).rangeRestrict)
    ⟨fun x y h => (algebraMap (RatFunc Fq) E).injective
      ((iterateFrobenius E p m).injective (congrArg Subtype.val h)),
     ((iterateFrobenius E p m).comp (algebraMap (RatFunc Fq) E)).rangeRestrict_surjective⟩
  have hψ_apply : ∀ c : RatFunc Fq,
      ((ψ c : kp) : E) = (algebraMap (RatFunc Fq) E c) ^ (p ^ m) := by
    intro c
    change iterateFrobenius E p m (algebraMap (RatFunc Fq) E c) = _
    exact iterateFrobenius_def p m _
  let φ : E →+* K :=
    (iterateFrobeniusEquiv K p m).symm.toRingHom.comp ι.toRingHom
  have hφ_apply : ∀ x : E, φ x = (iterateFrobeniusEquiv K p m).symm (ι x) := fun x => rfl
  let τ' : kp →+* RatFunc Fq := ψ.symm.toRingHom
  let τ : kp →+* K := (algebraMap (RatFunc Fq) K).comp τ'
  have hφ_lin : ∀ x : kp, φ x.val = τ x := by
    intro x
    let c : RatFunc Fq := τ' x
    have hxc : ψ c = x := by
      dsimp only [c, τ']
      exact ψ.apply_symm_apply x
    have hxval : (x : E) = (algebraMap (RatFunc Fq) E c) ^ (p ^ m) := by
      rw [← hxc]
      exact hψ_apply c
    rw [hφ_apply, hxval, map_pow]
    have hι : ι (algebraMap (RatFunc Fq) E c) = algebraMap (RatFunc Fq) K c :=
      ι.commutes c
    rw [hι, ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
    rfl
  letI algK : Algebra kp K := τ.toAlgebra
  let φlin : E →ₗ[kp] K :=
    { toFun := φ
      map_add' := fun x y => map_add φ x y
      map_smul' := by
        intro c x
        change φ (c.val * x) = c • φ x
        rw [map_mul, hφ_lin c]
        change τ c * φ x = (algebraMap kp K c) * φ x
        rfl }
  haveI : TensorProduct.CompatibleSMul (RatFunc Fq) kp K K :=
    ⟨fun x m n => by
      have hxm : x • m = τ' x • m := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      have hxn : x • n = τ' x • n := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hxm, hxn, TensorProduct.smul_tmul]⟩
  let Bmap : TensorProduct kp K K →ₗ[kp] TensorProduct (RatFunc Fq) K K :=
    TensorProduct.mapOfCompatibleSMul (RatFunc Fq) kp kp K K
  let L : TensorProduct kp E E →ₗ[kp] TensorProduct kp K K :=
    TensorProduct.map φlin φlin
  have hcomp : Bmap (L (∑ ν, a' ν ⊗ₜ[kp] b' ν)) = 0 := by
    have h := congrArg (fun z => Bmap (L z)) h0
    simpa using h
  have hsum : (∑ ν, Bmap (L (a' ν ⊗ₜ[kp] b' ν))) = 0 := by
    simpa only [map_sum] using hcomp
  have hφa : ∀ ν, φ (a' ν) = a ν := by
    intro ν
    rw [hφ_apply, ha ν, ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
  have hφb : ∀ ν, φ (b' ν) = b ν := by
    intro ν
    rw [hφ_apply, hb ν, ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
  have hterm : ∀ ν : Fin r, Bmap (L (a' ν ⊗ₜ[kp] b' ν)) =
      a ν ⊗ₜ[RatFunc Fq] b ν := by
    intro ν
    have hL : L (a' ν ⊗ₜ[kp] b' ν) = φlin (a' ν) ⊗ₜ[kp] φlin (b' ν) :=
      TensorProduct.map_tmul φlin φlin _ _
    rw [hL]
    have hB : Bmap (φlin (a' ν) ⊗ₜ[kp] φlin (b' ν)) =
        φlin (a' ν) ⊗ₜ[RatFunc Fq] φlin (b' ν) :=
      TensorProduct.mapOfCompatibleSMul_tmul (RatFunc Fq) kp kp K K _ _
    rw [hB]
    change φ (a' ν) ⊗ₜ[RatFunc Fq] φ (b' ν) = a ν ⊗ₜ[RatFunc Fq] b ν
    rw [hφa ν, hφb ν]
  have hsum_eq : (∑ ν, Bmap (L (a' ν ⊗ₜ[kp] b' ν))) =
      ∑ ν, a ν ⊗ₜ[RatFunc Fq] b ν :=
    Finset.sum_congr rfl fun ν _ => hterm ν
  rw [← hsum_eq]
  exact hsum

/-- **E17q-5. Separation gives the pair tensors.** Fix `v`; with `e = p^m`, `m ≥ v + m₀`
(E17q-5a for the finitely many relevant coefficients), the `e`-th power of the pair sum is
`Σ_{i≤v} (d_N^e Σ_ν U_{iν}^{p^{m−i}} (z_{v−i,ν}^e)^{q^N})^{p^i}`, integral at all primes above
degree-`N` primes (E17q-5b); `separation_normalized` in `E` and E17q-5c finish. -/
theorem pairTensor_eq_zero_of_integralAway_of_cofinalCount
    (hCofinal : Arithmetic.FrobeniusCountCofinalAll Fq) [Algebra (RatFunc Fq) K]
    [IsAlgClosed K] (hp : p = ringChar Fq) {n : ℕ} (U z : Fin n → SkewSeries K p)
    (hU : ∀ ν t, IsAlgebraic (RatFunc Fq) ((U ν).coeff t))
    (hz : ∀ ν t, IsAlgebraic (RatFunc Fq) ((z ν).coeff t))
    (hint : ∀ v : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      IntegralAway π (∑ i ∈ Finset.range (v + 1), ∑ ν, (U ν).coeff i *
        (algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹) ^ (p ^ i) *
        ((z ν).coeff (v - i)) ^ (p ^ i * Fintype.card Fq ^ N)))
    (i j : ℕ) :
    (∑ ν, (iterateFrobeniusEquiv K p i).symm ((U ν).coeff i) ⊗ₜ[RatFunc Fq] (z ν).coeff j :
      K ⊗[RatFunc Fq] K) = 0 := by
  classical
  let v := i + j
  let S : Finset K :=
    ((Finset.univ : Finset (Fin n × Fin (v + 1))).image
      (fun p => (U p.1).coeff (p.2 : ℕ))) ∪
    ((Finset.univ : Finset (Fin n × Fin (v + 1))).image
      (fun p => (z p.1).coeff (p.2 : ℕ)))
  have hS : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
      exact hU p.1 p.2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
      exact hz p.1 p.2
  obtain ⟨m₀, E, hEfin, hEgal, hEpow⟩ :=
    exists_galois_model (Fq := Fq) (K := K) S hS
  let m := m₀ + v
  have hmemS_U : ∀ ν r, r ≤ v → (U ν).coeff r ∈ S := by
    intro ν r hr
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
    exact ⟨(ν, (⟨r, by omega⟩ : Fin (v + 1))), Finset.mem_univ _, rfl⟩
  have hmemS_z : ∀ ν r, r ≤ v → (z ν).coeff r ∈ S := by
    intro ν r hr
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
    exact ⟨(ν, (⟨r, by omega⟩ : Fin (v + 1))), Finset.mem_univ _, rfl⟩
  let aE : ℕ → Fin n → E := fun r ν =>
    if hr : r ≤ v then
      ⟨((U ν).coeff r) ^ (p ^ (m - r)),
        hEpow ((U ν).coeff r) (hmemS_U ν r hr) (m - r) (by omega)⟩
    else 0
  let bE : ℕ → Fin n → E := fun r ν =>
    if hr : r ≤ v then
      ⟨((z ν).coeff (v - r)) ^ (p ^ m),
        hEpow ((z ν).coeff (v - r)) (hmemS_z ν (v - r) (by omega)) m (by omega)⟩
    else 0
  have haE_val : ∀ r ν (hr : r ≤ v),
      (E.val : E →ₐ[RatFunc Fq] K) (aE r ν) = ((U ν).coeff r) ^ (p ^ (m - r)) := by
    intro r ν hr
    simp [aE, hr]
  have hbE_val : ∀ r ν (hr : r ≤ v),
      (E.val : E →ₐ[RatFunc Fq] K) (bE r ν) = ((z ν).coeff (v - r)) ^ (p ^ m) := by
    intro r ν hr
    simp [bE, hr]
  letI : Algebra Fq[X] E :=
    ((algebraMap (RatFunc Fq) E).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  have hST : IsScalarTower Fq[X] (RatFunc Fq) E :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  have hi_le_v : i ≤ v := by omega
  have hi_le_m : i ≤ m := by omega
  have hsep_hint : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ P : Ideal (integralClosure Fq[X] E), P.IsPrime →
        P.comap (algebraMap Fq[X] (integralClosure Fq[X] E)) = Ideal.span {π} →
        Arithmetic.IntegralAt P
          (∑ r ∈ Finset.range (v + 1),
            ((algebraMap (RatFunc Fq) E (Dk Fq N)⁻¹) ^ (p ^ m) *
              ∑ ν : Fin n, aE r ν * (bE r ν) ^ (Fintype.card Fq ^ N)) ^ (p ^ r)) := by
    obtain ⟨N₀, hN₀⟩ := hint v
    refine ⟨N₀, fun N hN π hm hiπ hd P hP hPπ => ?_⟩
    let qN := Fintype.card Fq ^ N
    let dK := algebraMap (RatFunc Fq) K (Dk Fq N)⁻¹
    let dE := algebraMap (RatFunc Fq) E (Dk Fq N)⁻¹
    let SE : E := ∑ r ∈ Finset.range (v + 1),
      (dE ^ (p ^ m) * ∑ ν : Fin n, aE r ν * (bE r ν) ^ qN) ^ (p ^ r)
    let TK : K := ∑ r ∈ Finset.range (v + 1), ∑ ν : Fin n,
      (U ν).coeff r * dK ^ (p ^ r) * ((z ν).coeff (v - r)) ^ (p ^ r * qN)
    have hEq : (E.val : E →ₐ[RatFunc Fq] K) SE = TK ^ (p ^ m) := by
      dsimp only [SE, TK]
      rw [map_sum, sum_pow_char_pow p m]
      refine Finset.sum_congr rfl fun r hr_mem => ?_
      have hr : r ≤ v := by have := Finset.mem_range.mp hr_mem; omega
      have hrm : r ≤ m := by omega
      have hdm : (E.val : E →ₐ[RatFunc Fq] K) dE = dK := by
        dsimp only [dE, dK]
        exact (E.val : E →ₐ[RatFunc Fq] K).commutes _
      have hAν : ∀ ν : Fin n,
          (E.val : E →ₐ[RatFunc Fq] K) (aE r ν) = ((U ν).coeff r) ^ (p ^ (m - r)) :=
        fun ν => haE_val r ν hr
      have hBν : ∀ ν : Fin n,
          (E.val : E →ₐ[RatFunc Fq] K) (bE r ν) = ((z ν).coeff (v - r)) ^ (p ^ m) :=
        fun ν => hbE_val r ν hr
      rw [map_pow, map_mul, map_pow, map_sum]
      simp only [map_mul, map_pow, hdm, hAν, hBν]
      rw [mul_pow, sum_pow_char_pow p r]
      rw [sum_pow_char_pow p m]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [mul_pow]
      -- compare exponents
      have hvp : (p ^ (m - r)) * (p ^ r) = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hrm]
      have hdp : (p ^ m) * (p ^ r) = p ^ (m + r) := by rw [← pow_add]
      have hdp' : (p ^ r) * (p ^ m) = p ^ (m + r) := by
        rw [← pow_add]; congr 1; omega
      have hzp : (p ^ m) * qN * (p ^ r) = (p ^ (m + r)) * qN := by
        rw [mul_assoc, mul_comm qN (p ^ r), ← mul_assoc, hdp]
      have hzp' : (p ^ r) * qN * (p ^ m) = (p ^ (m + r)) * qN := by
        rw [mul_assoc, mul_comm qN (p ^ m), ← mul_assoc, hdp']
      -- compare exponents
      rw [show (dK ^ (p ^ m)) ^ (p ^ r) = dK ^ (p ^ (m + r)) by
        rw [← pow_mul, hdp]]
      rw [show ((((U ν).coeff r) ^ (p ^ (m - r))) ^ (p ^ r)) =
        ((U ν).coeff r) ^ (p ^ m) by rw [← pow_mul, hvp]]
      rw [show (((((z ν).coeff (v - r)) ^ (p ^ m)) ^ qN) ^ (p ^ r)) =
        ((z ν).coeff (v - r)) ^ ((p ^ (m + r)) * qN) by
          simp only [← pow_mul]
          rw [hzp]]
      rw [show (dK ^ (p ^ r)) ^ (p ^ m) = dK ^ (p ^ (m + r)) by
        rw [← pow_mul, hdp']]
      rw [show ((((z ν).coeff (v - r)) ^ (p ^ r * qN)) ^ (p ^ m)) =
        ((z ν).coeff (v - r)) ^ ((p ^ (m + r)) * qN) by
          rw [← pow_mul, hzp']]
      ring
    have hIA : IntegralAway π (TK ^ (p ^ m)) := by
      have hT : IntegralAway π TK := hN₀ N hN π hm hiπ hd
      obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hiπ
      exact (hI _).mp (I.pow_mem ((hI _).mpr hT) _)
    have hIAE : IntegralAway π ((E.val : E →ₐ[RatFunc Fq] K) SE) := by
      rw [hEq]
      exact hIA
    haveI : P.IsPrime := hP
    exact integralAt_of_integralAway (Fq := Fq) (K := K) (E := E)
      (E.val : E →ₐ[RatFunc Fq] K) hiπ SE hIAE P hPπ
  have hi_mem : i ∈ Finset.range (v + 1) := Finset.mem_range.mpr (by omega)
  have hsep := Arithmetic.separation_normalized_of_cofinalCount (Fq := Fq) (K := E)
    (fun σ => Arithmetic.FrobeniusCountCofinalAll.univ (Fq := Fq) hCofinal E σ) p m hp
    (Finset.range (v + 1)) aE bE hsep_hint
  have hZ : (∑ ν, aE i ν ⊗ₜ[Arithmetic.kPow Fq E p m] bE i ν :
      E ⊗[Arithmetic.kPow Fq E p m] E) = 0 := hsep i hi_mem
  let aK : Fin n → K := fun ν => (iterateFrobeniusEquiv K p i).symm ((U ν).coeff i)
  let bK : Fin n → K := fun ν => (z ν).coeff j
  have hPa : ∀ ν, (E.val : E →ₐ[RatFunc Fq] K) (aE i ν) = aK ν ^ (p ^ m) := by
    intro ν
    rw [haE_val i ν hi_le_v]
    have hu : aK ν ^ (p ^ i) = (U ν).coeff i := by
      have h := (iterateFrobeniusEquiv K p i).apply_symm_apply ((U ν).coeff i)
      rw [iterateFrobeniusEquiv_def] at h
      simpa [aK] using h
    have hp' : p ^ m = p ^ i * p ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le_m]
    rw [hp', pow_mul, hu]
  have hPb : ∀ ν, (E.val : E →ₐ[RatFunc Fq] K) (bE i ν) = bK ν ^ (p ^ m) := by
    intro ν
    rw [hbE_val i ν hi_le_v]
    have hvij : v - i = j := by omega
    rw [hvij]
  have hfinal := tensor_eq_zero_of_pow (Fq := Fq) (K := K) E
    (E.val : E →ₐ[RatFunc Fq] K) m aK bK (fun ν => aE i ν) (fun ν => bE i ν) hPa hPb hZ
  simpa [aK, bK] using hfinal

/-- Helper (E17q-A): for every `N > 0` there is a monic irreducible polynomial of degree `N` over
the finite field `𝔽_q` (minimal polynomial of a primitive element of the degree-`N` extension). -/
theorem exists_monic_irreducible_natDegree (N : ℕ) (hN : 0 < N) :
    ∃ π : Fq[X], π.Monic ∧ Irreducible π ∧ π.natDegree = N := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI : Finite Fq := Finite.of_fintype Fq
  let E := FiniteField.Extension Fq (ringChar Fq) N
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Fq E
  have hint : IsIntegral Fq α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly Fq α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  have h1 := IntermediateField.adjoin.finrank hint
  rw [hα, IntermediateField.finrank_top', FiniteField.finrank_extension] at h1
  exact h1.symm

/-- Helper (E17q-A): `TruncIntegral` implies that all coefficients are algebraic (integral away
from some prime of every large degree, E17q-0d; primes of every degree exist). -/
theorem isAlgebraic_coeff_of_truncIntegral [Algebra (RatFunc Fq) K] (f : ℕ)
    (hf : Fintype.card Fq = p ^ f) {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (hX : TruncIntegral (Fq := Fq) f X) (α : Fin a) (β : Fin b) (t : ℕ) :
    IsAlgebraic (RatFunc Fq) ((X α β).coeff t) := by
  obtain ⟨c, N₀, h⟩ := hX
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0] at hf; simp at hf
      exact absurd hf (Nat.ne_of_gt (Fintype.one_lt_card))
    · exact h0
  set N := max N₀ (t + c + 1) with hN
  obtain ⟨π, hm, hi, hdeg⟩ := exists_monic_irreducible_natDegree (Fq := Fq) N (by omega)
  have hlt : t + c < f * N := by
    have : N ≤ f * N := Nat.le_mul_of_pos_left N hf0
    omega
  exact (h N (le_max_left _ _) π hm hi hdeg α β t hlt).isAlgebraic hi

/-- Helper (E17q-A): the coefficients of the diagonal matrix `𝓔` are algebraic. -/
theorem isAlgebraic_coeff_carlitzMatrix [Algebra (RatFunc Fq) K] (n : ℕ) (ν j : Fin n) (u : ℕ) :
    IsAlgebraic (RatFunc Fq) (((carlitzMatrix (Fq := Fq) K p n) ν j).coeff u) := by
  by_cases h : ν = j
  · subst h
    have : (carlitzMatrix (Fq := Fq) K p n) ν ν = carlitzOp (Fq := Fq) K p :=
      Matrix.diagonal_apply_eq _ _
    rw [this]; exact isAlgebraic_coeff_carlitzOp u
  · have : (carlitzMatrix (Fq := Fq) K p n) ν j = 0 := Matrix.diagonal_apply_ne _ h
    rw [this]; simpa using isAlgebraic_zero

/-- Helper (E17q-A): matrix products of series with algebraic coefficients have algebraic
coefficients. -/
theorem isAlgebraic_coeff_matrix_mul [Algebra (RatFunc Fq) K] {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) (SkewSeries K p)) (B : Matrix (Fin b) (Fin c) (SkewSeries K p))
    (hA : ∀ i j t, IsAlgebraic (RatFunc Fq) ((A i j).coeff t))
    (hB : ∀ i j t, IsAlgebraic (RatFunc Fq) ((B i j).coeff t)) (i : Fin a) (j : Fin c) (t : ℕ) :
    IsAlgebraic (RatFunc Fq) (((A * B) i j).coeff t) := by
  rw [← mem_algebraicClosure_iff, Matrix.mul_apply]
  let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
  have := map_sum cH (fun k => A i k * B k j) Finset.univ
  simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [this]
  exact sum_mem fun k _ => (mem_algebraicClosure_iff).mpr (isAlgebraic_coeff_mul _ _ (hA i k) (hB k j) t)

/-- **E17q-A. Algebraic case.** `P, Q` with algebraic coefficients, kernel matrices with truncated
integrality: pair tensors vanish. E17q-4 per `(α, β)`, then E17q-5 (coefficients are algebraic by
E17q-0d). The contraction inputs are the cofinal Chebotarev counts. -/
theorem pairVanishes_of_truncIntegral_of_cofinalCount
    (hCofinal : Arithmetic.FrobeniusCountCofinalAll Fq) [Algebra (RatFunc Fq) K]
    [IsAlgClosed K] (hp : p = ringChar Fq) (f : ℕ) (hf : Fintype.card Fq = p ^ f) {s n : ℕ}
    (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (hPa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((P i j).coeff t))
    (hQa : ∀ i j t, IsAlgebraic (RatFunc Fq) ((Q i j).coeff t))
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (hL : L * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0)
    (hR : (P + Q * carlitzMatrix (Fq := Fq) K p n) * R = 0)
    (hLI : TruncIntegral (Fq := Fq) f L) (hRI : TruncIntegral (Fq := Fq) f R) :
    PairVanishes (Fq := Fq) (L * Q * carlitzMatrix (Fq := Fq) K p n) R := by
  intro i j α β
  have hLa := isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf L hLI
  have hRa := isAlgebraic_coeff_of_truncIntegral (Fq := Fq) f hf R hRI
  have hLQ : ∀ i j t, IsAlgebraic (RatFunc Fq) (((L * Q) i j).coeff t) :=
    isAlgebraic_coeff_matrix_mul L Q hLa hQa
  have hU : ∀ ν t, IsAlgebraic (RatFunc Fq)
      (((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff t) :=
    fun ν t => isAlgebraic_coeff_matrix_mul (L * Q) (carlitzMatrix (Fq := Fq) K p n) hLQ
      (fun a b u => isAlgebraic_coeff_carlitzMatrix n a b u) α ν t
  exact pairTensor_eq_zero_of_integralAway_of_cofinalCount hCofinal hp
    (fun ν => (L * Q * carlitzMatrix (Fq := Fq) K p n) α ν) (fun ν => R ν β) hU
    (fun ν t => hRa ν β t)
    (fun v => integralAway_pairSum hp f hf P Q hP hQ hPa hQa L R hL hR hLI hRI α β v) i j

/-- **E17q-6a. Coefficientwise maps of skew series.** -/
def SkewSeries.mapCoeff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : SkewSeries A p) :
    SkewSeries B p :=
  ⟨fun t => φ (a.coeff t)⟩

/-- **E17q-6a.** A ring hom between rings of characteristic `p` commutes with Frobenius, so
`mapCoeff` is multiplicative (and additive). -/
theorem SkewSeries.mapCoeff_mul {A B : Type*} [CommRing A] [CommRing B] [CharP A p] [CharP B p]
    (φ : A →+* B) (a b : SkewSeries A p) :
    SkewSeries.mapCoeff φ (a * b) = SkewSeries.mapCoeff φ a * SkewSeries.mapCoeff φ b := by
  apply SkewSeries.coeff_injective
  funext n
  show φ ((a * b).coeff n) = ((mapCoeff φ a) * (mapCoeff φ b)).coeff n
  rw [SkewSeries.coeff_mul, SkewSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show φ (a.coeff x.1 * b.coeff x.2 ^ p ^ x.1) = φ (a.coeff x.1) * φ (b.coeff x.2) ^ p ^ x.1
  rw [map_mul, map_pow]

/-- **E17q-6b. Injective maps keep a tensor nonzero** (flatness over the field `k`). -/
theorem tensor_ne_zero_of_injective [Algebra (RatFunc Fq) K] {r : ℕ} (a b : Fin r → K)
    (φ₁ : Submodule.span (RatFunc Fq) (Set.range a) →ₗ[RatFunc Fq] K)
    (φ₂ : Submodule.span (RatFunc Fq) (Set.range b) →ₗ[RatFunc Fq] K)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂)
    (hne : (∑ ν, a ν ⊗ₜ[RatFunc Fq] b ν : K ⊗[RatFunc Fq] K) ≠ 0) :
    (∑ ν, φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[RatFunc Fq]
      φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : K ⊗[RatFunc Fq] K) ≠ 0 := by
  let V₁ := Submodule.span (RatFunc Fq) (Set.range a)
  let V₂ := Submodule.span (RatFunc Fq) (Set.range b)
  let w : V₁ ⊗[RatFunc Fq] V₂ := ∑ ν, (⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : V₁) ⊗ₜ[RatFunc Fq]
    (⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : V₂)
  have hw : TensorProduct.map V₁.subtype V₂.subtype w = ∑ ν, a ν ⊗ₜ[RatFunc Fq] b ν := by
    simp [w, map_sum]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hne
    rw [← hw, h0, map_zero]
  have hinj := TensorProduct.map_injective_of_flat_flat φ₁ φ₂ h₁ h₂
  have hmap : TensorProduct.map φ₁ φ₂ w = ∑ ν, φ₁ ⟨a ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[RatFunc Fq]
      φ₂ ⟨b ν, Submodule.subset_span ⟨ν, rfl⟩⟩ := by
    simp [w, map_sum]
  rw [← hmap]
  intro h0
  exact hw0 (hinj (h0.trans (map_zero _).symm))

/-- **E17q-6c. Extension to the perfect closure.** A ring hom `ψ : B → K` from a subring extends
uniquely to `{x | x^{p^k} ∈ B for some k}` by `x ↦ ψ(x^{p^k})^{1/p^k}`. -/
theorem exists_perfect_extension [PerfectRing K p] (B : Subring K) (ψ : B →+* K) :
    ∃ (R : Subring K) (hBR : B ≤ R) (ψ' : R →+* K),
      (∀ x : K, x ∈ R ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ B) ∧ ∀ x : B, ψ' (Subring.inclusion hBR x) = ψ x := by
  classical
  have hpow : ∀ (x : K) (k m : ℕ), x ^ (p ^ k) ∈ B → k ≤ m → x ^ (p ^ m) ∈ B := by
    intro x k m hx hkm
    have : x ^ (p ^ m) = (x ^ (p ^ k)) ^ (p ^ (m - k)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hkm]
    rw [this]; exact B.pow_mem hx _
  have hfrob : ∀ (m : ℕ) (x y : K), (x + y) ^ (p ^ m) = x ^ (p ^ m) + y ^ (p ^ m) := by
    intro m x y
    simpa only [iterateFrobenius_def] using map_add (iterateFrobenius K p m) x y
  let R : Subring K :=
    { carrier := {x | ∃ k : ℕ, x ^ (p ^ k) ∈ B}
      one_mem' := ⟨0, by simpa using B.one_mem⟩
      zero_mem' := ⟨0, by simpa using B.zero_mem⟩
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨max k l, ?_⟩
        rw [mul_pow]
        exact B.mul_mem (hpow x k _ hk (le_max_left _ _)) (hpow y l _ hl (le_max_right _ _))
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨max k l, ?_⟩
        rw [hfrob]
        exact B.add_mem (hpow x k _ hk (le_max_left _ _)) (hpow y l _ hl (le_max_right _ _))
      neg_mem' := by
        rintro x ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : (-x) ^ (p ^ k) = -(x ^ (p ^ k)) := by
          simpa only [iterateFrobenius_def] using map_neg (iterateFrobenius K p k) x
        rw [this]; exact B.neg_mem hk }
  have hmemR : ∀ x : K, x ∈ R ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ B := fun x => Iff.rfl
  -- independence of the exponent
  have key : ∀ (x : K) (k m : ℕ) (hk : x ^ (p ^ k) ∈ B) (hkm : k ≤ m) (hm : x ^ (p ^ m) ∈ B),
      (iterateFrobeniusEquiv K p k).symm (ψ ⟨x ^ (p ^ k), hk⟩) =
        (iterateFrobeniusEquiv K p m).symm (ψ ⟨x ^ (p ^ m), hm⟩) := by
    intro x k m hk hkm hm
    apply (iterateFrobeniusEquiv K p m).injective
    rw [(iterateFrobeniusEquiv K p m).apply_symm_apply]
    have e1 : (iterateFrobeniusEquiv K p m) ((iterateFrobeniusEquiv K p k).symm (ψ ⟨x ^ (p ^ k), hk⟩)) =
        (ψ ⟨x ^ (p ^ k), hk⟩) ^ (p ^ (m - k)) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have h1 : (iterateFrobeniusEquiv K p (k + d)) ((iterateFrobeniusEquiv K p k).symm (ψ ⟨x ^ (p ^ k), hk⟩)) =
          ((iterateFrobeniusEquiv K p k) ((iterateFrobeniusEquiv K p k).symm (ψ ⟨x ^ (p ^ k), hk⟩))) ^ (p ^ d) := by
        simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_add, pow_mul]
      rw [h1, (iterateFrobeniusEquiv K p k).apply_symm_apply, Nat.add_sub_cancel_left]
    rw [e1]
    have : (⟨x ^ (p ^ m), hm⟩ : B) = ⟨x ^ (p ^ k), hk⟩ ^ (p ^ (m - k)) := by
      apply Subtype.ext
      show x ^ (p ^ m) = (x ^ (p ^ k)) ^ (p ^ (m - k))
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hkm]
    rw [this, map_pow]
  have key' : ∀ (x : K) (k m : ℕ) (hk : x ^ (p ^ k) ∈ B) (hm : x ^ (p ^ m) ∈ B),
      (iterateFrobeniusEquiv K p k).symm (ψ ⟨x ^ (p ^ k), hk⟩) =
        (iterateFrobeniusEquiv K p m).symm (ψ ⟨x ^ (p ^ m), hm⟩) := by
    intro x k m hk hm
    rcases le_total k m with h | h
    · exact key x k m hk h hm
    · exact (key x m k hm h hk).symm
  let g : R → K := fun x =>
    (iterateFrobeniusEquiv K p (Classical.choose x.2)).symm
      (ψ ⟨x.1 ^ (p ^ Classical.choose x.2), Classical.choose_spec x.2⟩)
  have hg : ∀ (x : R) (m : ℕ) (hm : x.1 ^ (p ^ m) ∈ B),
      g x = (iterateFrobeniusEquiv K p m).symm (ψ ⟨x.1 ^ (p ^ m), hm⟩) := fun x m hm =>
    key' x.1 _ _ _ hm
  have hBR : B ≤ R := fun b hb => ⟨0, by simpa using hb⟩
  refine ⟨R, hBR,
    { toFun := g
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }, hmemR, ?_⟩
  · have h1 : (1 : R).1 ^ (p ^ 0) ∈ B := by simpa using B.one_mem
    rw [hg 1 0 h1]
    have : (⟨(1 : R).1 ^ (p ^ 0), h1⟩ : B) = 1 := Subtype.ext (by simp)
    rw [this, map_one]
    simp
  · intro x y
    obtain ⟨k, hk⟩ := x.2
    obtain ⟨l, hl⟩ := y.2
    have hx := hpow x.1 k (max k l) hk (le_max_left _ _)
    have hy := hpow y.1 l (max k l) hl (le_max_right _ _)
    have hxy : (x * y).1 ^ (p ^ max k l) ∈ B := by
      show (x.1 * y.1) ^ (p ^ max k l) ∈ B
      rw [mul_pow]; exact B.mul_mem hx hy
    rw [hg (x * y) _ hxy, hg x _ hx, hg y _ hy, ← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    show (x.1 * y.1) ^ (p ^ max k l) = x.1 ^ (p ^ max k l) * y.1 ^ (p ^ max k l)
    rw [mul_pow]
  · have h0 : (0 : R).1 ^ (p ^ 0) ∈ B := by simpa using B.zero_mem
    rw [hg 0 0 h0]
    have : (⟨(0 : R).1 ^ (p ^ 0), h0⟩ : B) = 0 := Subtype.ext (by simp)
    rw [this, map_zero, map_zero]
  · intro x y
    obtain ⟨k, hk⟩ := x.2
    obtain ⟨l, hl⟩ := y.2
    have hx := hpow x.1 k (max k l) hk (le_max_left _ _)
    have hy := hpow y.1 l (max k l) hl (le_max_right _ _)
    have hxy : (x + y).1 ^ (p ^ max k l) ∈ B := by
      show (x.1 + y.1) ^ (p ^ max k l) ∈ B
      rw [hfrob]; exact B.add_mem hx hy
    rw [hg (x + y) _ hxy, hg x _ hx, hg y _ hy, ← map_add, ← map_add]
    congr 2
    apply Subtype.ext
    show (x.1 + y.1) ^ (p ^ max k l) = x.1 ^ (p ^ max k l) + y.1 ^ (p ^ max k l)
    rw [hfrob]
  · intro b
    have hb : (Subring.inclusion hBR b).1 ^ (p ^ 0) ∈ B := by simpa using b.2
    show g _ = ψ b
    rw [hg _ 0 hb]
    have : (⟨(Subring.inclusion _ b).1 ^ (p ^ 0), hb⟩ : B) = b := Subtype.ext (by simp)
    rw [this]
    apply (iterateFrobeniusEquiv K p 0).injective
    rw [(iterateFrobeniusEquiv K p 0).apply_symm_apply]
    simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]

/-- **E17q-spec-1. Specialization into `K`.** For a finite set `T ⊆ K` and `k`-independent
elements of `k[T]`, there is a `k`-algebra map `k[T] → K` with algebraic values keeping them
independent (E16 `exists_specialization` into `AlgebraicClosure k`, then `IsAlgClosed.lift`). -/
theorem exists_specialization_alg [Algebra (RatFunc Fq) K] [IsAlgClosed K] (T : Finset K) {r : ℕ}
    (w : Fin r → Algebra.adjoin (RatFunc Fq) (T : Set K))
    (hw : LinearIndependent (RatFunc Fq) w) :
    ∃ ψ : Algebra.adjoin (RatFunc Fq) (T : Set K) →ₐ[RatFunc Fq] K,
      (∀ x, IsAlgebraic (RatFunc Fq) (ψ x)) ∧ LinearIndependent (RatFunc Fq) (ψ ∘ w) := by
  classical
  let B := Algebra.adjoin (RatFunc Fq) (T : Set K)
  haveI : Algebra.FiniteType (RatFunc Fq) B :=
    Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  obtain ⟨ψ₀, hψ₀⟩ :=
    CarlitzAxSchanuel.Specialization.exists_specialization (Fq := Fq) w hw
  let ι : AlgebraicClosure (RatFunc Fq) →ₐ[RatFunc Fq] K :=
    IsAlgClosed.lift (R := RatFunc Fq) (S := AlgebraicClosure (RatFunc Fq)) (M := K)
  refine ⟨ι.comp ψ₀, ?_, ?_⟩
  · intro x
    have hx : IsAlgebraic (RatFunc Fq) (ψ₀ x) :=
      Algebra.IsAlgebraic.isAlgebraic (ψ₀ x)
    exact IsAlgebraic.algHom ι hx
  · have h := hψ₀.map' ι.toLinearMap (by rw [LinearMap.ker_eq_bot]; exact ι.injective)
    convert h using 1
    funext i
    rfl

/-- Helper (E17q-spec-2): the `p`-root closure `{x | ∃ k, x ^ p^k ∈ R₀}` of a subring `R₀`
of a field of characteristic `p` is a subring containing `R₀` and closed under `p`-th roots. -/
theorem exists_rootClosureSubring (R₀ : Subring K) :
    ∃ R : Subring K, R₀ ≤ R ∧ (∀ x : K, x ^ p ∈ R → x ∈ R) ∧
      (∀ x : K, x ∈ R ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ R₀) := by
  classical
  have hpow : ∀ (x : K) (k m : ℕ), x ^ (p ^ k) ∈ R₀ → k ≤ m → x ^ (p ^ m) ∈ R₀ := by
    intro x k m hx hkm
    have : x ^ (p ^ m) = (x ^ (p ^ k)) ^ (p ^ (m - k)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hkm]
    rw [this]; exact R₀.pow_mem hx _
  have hfrob_add : ∀ (m : ℕ) (x y : K), (x + y) ^ (p ^ m) = x ^ (p ^ m) + y ^ (p ^ m) := by
    intro m x y
    simpa only [iterateFrobenius_def] using map_add (iterateFrobenius K p m) x y
  have hfrob_mul : ∀ (m : ℕ) (x y : K), (x * y) ^ (p ^ m) = x ^ (p ^ m) * y ^ (p ^ m) := by
    intro m x y
    simpa only [iterateFrobenius_def] using map_mul (iterateFrobenius K p m) x y
  have hfrob_neg : ∀ (m : ℕ) (x : K), (-x) ^ (p ^ m) = -(x ^ (p ^ m)) := by
    intro m x
    simpa only [iterateFrobenius_def] using map_neg (iterateFrobenius K p m) x
  let R : Subring K :=
    { carrier := {x | ∃ k : ℕ, x ^ (p ^ k) ∈ R₀}
      one_mem' := ⟨0, by simpa using R₀.one_mem⟩
      zero_mem' := ⟨0, by simpa using R₀.zero_mem⟩
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨max k l, ?_⟩
        rw [hfrob_mul]
        exact R₀.mul_mem (hpow x k _ hk (le_max_left _ _)) (hpow y l _ hl (le_max_right _ _))
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨max k l, ?_⟩
        rw [hfrob_add]
        exact R₀.add_mem (hpow x k _ hk (le_max_left _ _)) (hpow y l _ hl (le_max_right _ _))
      neg_mem' := by
        rintro x ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hfrob_neg]; exact R₀.neg_mem hk }
  have hmemR : ∀ x : K, x ∈ R ↔ ∃ k : ℕ, x ^ (p ^ k) ∈ R₀ := fun x => Iff.rfl
  have hR₀R : R₀ ≤ R := fun b hb => ⟨0, by simpa using hb⟩
  have hroot : ∀ x : K, x ^ p ∈ R → x ∈ R := by
    intro x hx
    obtain ⟨k, hk⟩ := (hmemR _).mp hx
    refine (hmemR x).mpr ⟨k + 1, ?_⟩
    have e : (x ^ p) ^ (p ^ k) = x ^ (p ^ (k + 1)) := by
      rw [← pow_mul, pow_succ']
    rw [← e]; exact hk
  exact ⟨R, hR₀R, hroot, hmemR⟩

/-- **E17q-spec-2. Controlled coefficients lie in a perfect closure.** Every coefficient of a
matrix controlled by `M` has a `p^k`-th power in the subring generated by `S` and the
coefficients of `M` (apply control to that root-closure, a root-closed subring). -/
theorem coeff_mem_perfClosure_of_controlled [Algebra (RatFunc Fq) K] {s n a b : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (hX : CoeffControlled (Fq := Fq) M X) :
    ∃ S : Finset K, (∀ x ∈ S, ∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t}) ∧
      ∀ α β t, ∃ k : ℕ, ((X α β).coeff t) ^ (p ^ k) ∈
        Subring.closure ((S : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t}) := by
  classical
  obtain ⟨c, S, hS, hctrl⟩ := hX
  let R₀ : Subring K :=
    Subring.closure ((S : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t})
  obtain ⟨R, hR₀R, hroot, hmem⟩ := exists_rootClosureSubring (K := K) (p := p) R₀
  refine ⟨S, hS, fun α β t => ?_⟩
  have hSR : ∀ x ∈ S, x ∈ R := fun x hx =>
    hR₀R (Subring.subset_closure (Or.inl hx))
  have hMR : ∀ i j t', (M i j).coeff t' ∈ R := fun i j t' =>
    hR₀R (Subring.subset_closure (Or.inr ⟨i, j, t', rfl⟩))
  have hXR : (X α β).coeff t ∈ R :=
    hctrl R hroot hSR (t + 1) (fun i j t' _ => hMR i j t') α β t (Nat.lt_succ_self t)
  simpa [R₀] using (hmem _).mp hXR

/-- **E17q-spec-3a. Coefficientwise ring-hom images multiply.** If all coefficients of `A` and `B`
lie in a subring `R` and `φ` agrees with a ring hom `ψ : R →+* K` on `R`, the coefficientwise
image of `A * B` is the product of the images (E17q-6a on `SkewSeries R p`). -/
theorem map_mul_of_subring {a b c : ℕ} (R : Subring K) (ψ : R →+* K) (φ : K → K)
    (hφ : ∀ x : R, φ x = ψ x) (A : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (B : Matrix (Fin b) (Fin c) (SkewSeries K p)) (hA : ∀ i j t, (A i j).coeff t ∈ R)
    (hB : ∀ i j t, (B i j).coeff t ∈ R) :
    (Matrix.of fun i j => (⟨fun t => φ (((A * B) i j).coeff t)⟩ : SkewSeries K p)) =
      (Matrix.of fun i j => (⟨fun t => φ ((A i j).coeff t)⟩ : SkewSeries K p)) *
        (Matrix.of fun i j => (⟨fun t => φ ((B i j).coeff t)⟩ : SkewSeries K p)) := by
  classical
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
  apply Matrix.ext
  intro i j
  apply SkewSeries.coeff_injective
  funext t
  let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
  have hcoeff_mul : ∀ (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
      (Y : Matrix (Fin b) (Fin c) (SkewSeries K p)),
      ((X * Y) i j).coeff t =
        ∑ k : Fin b, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (X i k).coeff x.1 * ((Y k j).coeff x.2) ^ (p ^ x.1) := by
    intro X Y
    rw [Matrix.mul_apply]
    have hsum : (∑ k : Fin b, X i k * Y k j).coeff t =
        ∑ k : Fin b, (X i k * Y k j).coeff t := map_sum cH _ _
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ => SkewSeries.coeff_mul _ _ _
  let A' : Matrix (Fin a) (Fin b) (SkewSeries K p) :=
    Matrix.of fun i j => (⟨fun t => φ ((A i j).coeff t)⟩ : SkewSeries K p)
  let B' : Matrix (Fin b) (Fin c) (SkewSeries K p) :=
    Matrix.of fun i j => (⟨fun t => φ ((B i j).coeff t)⟩ : SkewSeries K p)
  change φ (((A * B) i j).coeff t) = ((A' * B') i j).coeff t
  rw [hcoeff_mul A B, hcoeff_mul A' B']
  have hinner : ∀ k : Fin b, (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
      (A i k).coeff x.1 * ((B k j).coeff x.2) ^ (p ^ x.1)) ∈ R :=
    fun k => Subring.sum_mem R fun x _ => R.mul_mem (hA i k x.1) (R.pow_mem (hB k j x.2) _)
  rw [hφ_sum (α := Fin b) Finset.univ
    (fun k => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
      (A i k).coeff x.1 * ((B k j).coeff x.2) ^ (p ^ x.1)) (fun k _ => hinner k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hφ_sum (α := ℕ × ℕ) (Finset.HasAntidiagonal.antidiagonal t)
    (fun x => (A i k).coeff x.1 * ((B k j).coeff x.2) ^ (p ^ x.1))
    (fun x _ => R.mul_mem (hA i k x.1) (R.pow_mem (hB k j x.2) _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hφ_mul (hA i k x.1) (R.pow_mem (hB k j x.2) _),
    hφ_pow (hB k j x.2) _]
  simp only [A', B', Matrix.of_apply]

/-- **E17q-spec-3b. Truncated integrality of images of controlled matrices.** If `X` is controlled
by `M`, all coefficients of `M`, `X` and the pivot set lie in the root-closed subring `R`, and
`ψ : R →+* K` has algebraic values, then the image of `X` has truncated integrality provided the
images of the coefficients of `M` below `fN` are integral away from degree-`N` primes for large
`N` (apply control to `{x ∈ R | IntegralAway π (ψ x)}`, root-closed by E17q-0b). -/
theorem truncIntegral_map_of_controlled [Algebra (RatFunc Fq) K] (f : ℕ) {s n a b : ℕ}
    (M : Matrix (Fin s) (Fin n) (SkewSeries K p)) (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
    (hX : CoeffControlled (Fq := Fq) M X) (R : Subring K) (hRroot : ∀ x : K, x ^ p ∈ R → x ∈ R)
    (ψ : R →+* K) (halg : ∀ x : R, IsAlgebraic (RatFunc Fq) (ψ x))
    (hS : ∀ x : K, (∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = (M i j).coeff t}) → x ∈ R)
    (hM : ∀ i j t, (M i j).coeff t ∈ R) (hXR : ∀ i j t, (X i j).coeff t ∈ R)
    (hMint : ∃ c N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t (h : (M i j).coeff t ∈ R), t + c < f * N → IntegralAway π (ψ ⟨_, h⟩))
    (φ : K → K) (hφ : ∀ x : R, φ x = ψ x) :
    TruncIntegral (Fq := Fq) f
      (Matrix.of fun i j => (⟨fun t => φ ((X i j).coeff t)⟩ : SkewSeries K p)) := by
  classical
  obtain ⟨c, S, hSctrl, hctrl⟩ := hX
  obtain ⟨cM, NM, hMint'⟩ := hMint
  have hmemS : ∀ x ∈ S, x ∈ R := fun x hx => hS x (hSctrl x hx)
  have hSb : ∀ y : {x : K // x ∈ S}, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π → N ≤ π.natDegree →
      IntegralAway π (ψ ⟨y.1, hmemS y.1 y.2⟩) := fun y =>
    eventually_integralAway (Fq := Fq) (ψ ⟨y.1, hmemS y.1 y.2⟩) (halg ⟨y.1, hmemS y.1 y.2⟩)
  choose NS hNS using hSb
  refine ⟨c + cM + 1, max NM (S.attach.sup NS), ?_⟩
  intro N hN π hm hi hdeg α β t ht
  have hN_M : NM ≤ N := le_trans (le_max_left _ _) hN
  have hN_S : ∀ y : {x : K // x ∈ S}, NS y ≤ N := fun y =>
    le_trans (Finset.le_sup (f := NS) (Finset.mem_attach S y))
      (le_trans (le_max_right _ _) hN)
  obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
  let T : Subring K :=
    { carrier := {x : K | ∃ hx : x ∈ R, ψ ⟨x, hx⟩ ∈ I}
      one_mem' := by
        refine ⟨R.one_mem, ?_⟩
        have e : (⟨1, R.one_mem⟩ : R) = 1 := Subtype.ext rfl
        rw [e, map_one]; exact I.one_mem
      zero_mem' := by
        refine ⟨R.zero_mem, ?_⟩
        have e : (⟨0, R.zero_mem⟩ : R) = 0 := Subtype.ext rfl
        rw [e, map_zero]; exact I.zero_mem
      mul_mem' := by
        rintro x y ⟨hx, hxI⟩ ⟨hy, hyI⟩
        refine ⟨R.mul_mem hx hy, ?_⟩
        have e : (⟨x * y, R.mul_mem hx hy⟩ : R) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
        rw [e, map_mul]; exact I.mul_mem hxI hyI
      add_mem' := by
        rintro x y ⟨hx, hxI⟩ ⟨hy, hyI⟩
        refine ⟨R.add_mem hx hy, ?_⟩
        have e : (⟨x + y, R.add_mem hx hy⟩ : R) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
        rw [e, map_add]; exact I.add_mem hxI hyI
      neg_mem' := by
        rintro x ⟨hx, hxI⟩
        refine ⟨R.neg_mem hx, ?_⟩
        have e : (⟨-x, R.neg_mem hx⟩ : R) = -⟨x, hx⟩ := Subtype.ext rfl
        rw [e, map_neg]; exact I.neg_mem hxI }
  have hTroot : ∀ x : K, x ^ p ∈ T → x ∈ T := by
    rintro x ⟨hxpR, hxpI⟩
    have hxR : x ∈ R := hRroot x hxpR
    refine ⟨hxR, (hI _).mpr ?_⟩
    have h1 : IntegralAway π (ψ ⟨x ^ p, hxpR⟩) := (hI _).mp hxpI
    have e : (⟨x ^ p, hxpR⟩ : R) = (⟨x, hxR⟩ : R) ^ p := Subtype.ext rfl
    rw [e, map_pow] at h1
    exact IntegralAway.of_pow (Fq := Fq) (π := π) h1
  have hST : ∀ x ∈ S, x ∈ T := by
    intro x hx
    refine ⟨hmemS x hx, (hI _).mpr ?_⟩
    exact hNS ⟨x, hx⟩ π hi (by rw [hdeg]; exact hN_S ⟨x, hx⟩)
  have hMT : ∀ i j t' (ht' : t' + cM < f * N), (M i j).coeff t' ∈ T := by
    intro i j t' ht'
    refine ⟨hM i j t', (hI _).mpr ?_⟩
    exact hMint' N hN_M π hm hi hdeg i j t' (hM i j t') ht'
  have hXT : (X α β).coeff t ∈ T := by
    refine hctrl T hTroot hST (t + 1) (fun i j t' ht' => ?_) α β t (Nat.lt_succ_self t)
    exact hMT i j t' (by omega)
  obtain ⟨hxR, hxI⟩ := hXT
  have hint : IntegralAway π (ψ ⟨(X α β).coeff t, hxR⟩) := (hI _).mp hxI
  change IntegralAway π (φ ((X α β).coeff t))
  rw [hφ ⟨(X α β).coeff t, hXR α β t⟩]
  have e1 : ψ ⟨(X α β).coeff t, hxR⟩ = ψ ⟨(X α β).coeff t, hXR α β t⟩ :=
    congrArg ψ (Subtype.ext rfl)
  rw [e1] at hint
  exact hint

/-- **E17q-spec-3. Mapping along a specialization preserves kernels and gives truncated
integrality.** Let `R` be a root-closed subring containing `S`, all coefficients of `P, Q, L, R'`
and of `𝓔`, and `ψ : R →+* K` fixing `k` with algebraic values. Then the coefficientwise images
satisfy the kernel equations for `ψ(P) + ψ(Q)𝓔` (E17q-6a) and have `TruncIntegral` (control with
the subring `ψ⁻¹(integral-away)`; E17q-0a/0b/0c/0f). Stated with total maps `φ` agreeing with `ψ`
on `R`. *asm*: E17q-spec-3a (kernels; `𝓔` is fixed as its coefficients lie in `k`) and
E17q-spec-3b (with `M` = `P + Q𝓔`; its coefficients below `fN` map to integral-away elements by
E17q-0c/0f, `P, Q` having finitely many algebraic coefficient images). -/
theorem mapped_kernel_truncIntegral [Algebra (RatFunc Fq) K] (hp : p = ringChar Fq) (f : ℕ)
    (hf : Fintype.card Fq = p ^ f) {s n : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R' : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (hL : L * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0)
    (hR : (P + Q * carlitzMatrix (Fq := Fq) K p n) * R' = 0)
    (hLc : CoeffControlled (Fq := Fq) (P + Q * carlitzMatrix (Fq := Fq) K p n) L)
    (hRc : CoeffControlled (Fq := Fq) (P + Q * carlitzMatrix (Fq := Fq) K p n) R')
    (R : Subring K) (hRroot : ∀ x : K, x ^ p ∈ R → x ∈ R) (ψ : R →+* K)
    (hk : ∀ c : RatFunc Fq, ∃ h : algebraMap (RatFunc Fq) K c ∈ R, ψ ⟨_, h⟩ = algebraMap (RatFunc Fq) K c)
    (halg : ∀ x : R, IsAlgebraic (RatFunc Fq) (ψ x))
    (hcoef : ∀ (X : Matrix (Fin s) (Fin n) (SkewSeries K p)) i j t, (X = P ∨ X = Q) → (X i j).coeff t ∈ R)
    (hcoefL : ∀ i j t, (L i j).coeff t ∈ R) (hcoefR : ∀ i j t, (R' i j).coeff t ∈ R)
    (hS : ∀ x : K, (∃ k : ℕ, x ^ (p ^ k) ∈
        IntermediateField.adjoin (RatFunc Fq) {y : K | ∃ i j t, y = ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t}) → x ∈ R)
    (φ : K → K) (hφ : ∀ x : R, φ x = ψ x) :
    let mp := fun {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) =>
      Matrix.of fun i j => (⟨fun t => φ ((X i j).coeff t)⟩ : SkewSeries K p)
    mp L * (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) = 0 ∧
      (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) * mp R' = 0 ∧
      TruncIntegral (Fq := Fq) f (mp L) ∧ TruncIntegral (Fq := Fq) f (mp R') := by
  classical
  dsimp only
  let mp := fun {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) =>
    Matrix.of fun i j => (⟨fun t => φ ((X i j).coeff t)⟩ : SkewSeries K p)
  change mp L * (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) = 0 ∧
      (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) * mp R' = 0 ∧
      TruncIntegral (Fq := Fq) f (mp L) ∧ TruncIntegral (Fq := Fq) f (mp R')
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
  have hPcoef : ∀ i j t, (P i j).coeff t ∈ R := fun i j t => hcoef P i j t (Or.inl rfl)
  have hQcoef : ∀ i j t, (Q i j).coeff t ∈ R := fun i j t => hcoef Q i j t (Or.inr rfl)
  have hFk : ∀ t : ℕ, ∃ h : (carlitzOp (Fq := Fq) K p).coeff t ∈ R,
      ψ ⟨(carlitzOp (Fq := Fq) K p).coeff t, h⟩ = (carlitzOp (Fq := Fq) K p).coeff t := by
    intro t
    simpa [carlitzOp] using hk (expCoeff Fq (p ^ t))
  choose hFmem hFpsi using hFk
  have hFcoef : ∀ ν j t, (carlitzMatrix (Fq := Fq) K p n ν j).coeff t ∈ R := by
    intro ν j t
    by_cases hν : ν = j
    · subst hν
      have hd : (carlitzMatrix (Fq := Fq) K p n ν ν) = carlitzOp (Fq := Fq) K p :=
        Matrix.diagonal_apply_eq _ _
      rw [hd]
      exact hFmem t
    · have hd : (carlitzMatrix (Fq := Fq) K p n ν j) = 0 :=
        Matrix.diagonal_apply_ne _ hν
      rw [hd]
      exact R.zero_mem
  have hFval : ∀ ν j t (h : (carlitzMatrix (Fq := Fq) K p n ν j).coeff t ∈ R),
      ψ ⟨(carlitzMatrix (Fq := Fq) K p n ν j).coeff t, h⟩ =
        (carlitzMatrix (Fq := Fq) K p n ν j).coeff t := by
    intro ν j t h
    by_cases hν : ν = j
    · subst hν
      have hd : (carlitzMatrix (Fq := Fq) K p n ν ν) = carlitzOp (Fq := Fq) K p :=
        Matrix.diagonal_apply_eq _ _
      have hcoeff : (carlitzMatrix (Fq := Fq) K p n ν ν).coeff t =
          (carlitzOp (Fq := Fq) K p).coeff t :=
        congrArg (fun a : SkewSeries K p => a.coeff t) hd
      have e : (⟨(carlitzMatrix (Fq := Fq) K p n ν ν).coeff t, h⟩ : R) =
          ⟨(carlitzOp (Fq := Fq) K p).coeff t, hFmem t⟩ :=
        Subtype.ext hcoeff
      calc ψ ⟨(carlitzMatrix (Fq := Fq) K p n ν ν).coeff t, h⟩
          = ψ ⟨(carlitzOp (Fq := Fq) K p).coeff t, hFmem t⟩ := congrArg ψ e
        _ = (carlitzOp (Fq := Fq) K p).coeff t := hFpsi t
        _ = (carlitzMatrix (Fq := Fq) K p n ν ν).coeff t := hcoeff.symm
    · have hd : (carlitzMatrix (Fq := Fq) K p n ν j) = 0 :=
        Matrix.diagonal_apply_ne _ hν
      have hdcoeff : (carlitzMatrix (Fq := Fq) K p n ν j).coeff t = 0 := by
        rw [hd]; rfl
      have e : (⟨(carlitzMatrix (Fq := Fq) K p n ν j).coeff t, h⟩ : R) = 0 :=
        Subtype.ext (by simpa using hdcoeff)
      calc ψ ⟨(carlitzMatrix (Fq := Fq) K p n ν j).coeff t, h⟩
          = ψ (0 : R) := congrArg ψ e
        _ = 0 := map_zero ψ
        _ = (carlitzMatrix (Fq := Fq) K p n ν j).coeff t := hdcoeff.symm
  have hmpF : mp (carlitzMatrix (Fq := Fq) K p n) = carlitzMatrix (Fq := Fq) K p n := by
    apply Matrix.ext
    intro ν j
    apply SkewSeries.coeff_injective
    funext t
    change φ ((carlitzMatrix (Fq := Fq) K p n ν j).coeff t) =
      (carlitzMatrix (Fq := Fq) K p n ν j).coeff t
    rw [hφ ⟨_, hFcoef ν j t⟩]
    exact hFval ν j t (hFcoef ν j t)
  have hQFcoef : ∀ i j t,
      ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t ∈ R := by
    intro i j t
    have hsum : ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        ∑ ν : Fin n, (Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem R fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem R fun x _ => ?_
    exact R.mul_mem (hQcoef i ν x.1) (R.pow_mem (hFcoef ν j x.2) _)
  have hMcoef : ∀ i j t,
      ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t ∈ R := by
    intro i j t
    have h : ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        (P i j).coeff t + ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t := rfl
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
  have hmpM : mp (P + Q * carlitzMatrix (Fq := Fq) K p n) =
      mp P + mp Q * carlitzMatrix (Fq := Fq) K p n := by
    rw [hmp_add P (Q * carlitzMatrix (Fq := Fq) K p n) hPcoef hQFcoef]
    rw [hmp_mul Q (carlitzMatrix (Fq := Fq) K p n) hQcoef hFcoef]
    rw [hmpF]
  have hkerL : mp L * (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) = 0 := by
    rw [← hmpM, ← hmp_mul L (P + Q * carlitzMatrix (Fq := Fq) K p n) hcoefL hMcoef]
    rw [hL]
    exact hmp0
  have hkerR : (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) * mp R' = 0 := by
    rw [← hmpM, ← hmp_mul (P + Q * carlitzMatrix (Fq := Fq) K p n) R' hMcoef hcoefR]
    rw [hR]
    exact hmp0
  have hMformula : ∀ i j t,
      ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        (P i j).coeff t + ∑ ν : Fin n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^ (p ^ x.1) := by
    intro i j t
    have h1 : ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        (P i j).coeff t + ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t := rfl
    rw [h1]
    congr 1
    have hsum : ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        ∑ ν : Fin n, (Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
    rw [hsum]
    refine Finset.sum_congr rfl fun ν _ => SkewSeries.coeff_mul _ _ _
  have hMint : ∃ c N₀ : ℕ, ∀ N ≥ N₀, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t (h : ((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t ∈ R),
        t + c < f * N → IntegralAway π (ψ ⟨_, h⟩) := by
    classical
    choose dP hdP using fun ij : Fin s × Fin n => hP ij.1 ij.2
    choose dQ hdQ using fun ij : Fin s × Fin n => hQ ij.1 ij.2
    let DP := (Finset.univ : Finset (Fin s × Fin n)).sup dP
    let DQ := (Finset.univ : Finset (Fin s × Fin n)).sup dQ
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
    have hQ_ev : ∀ idx : (Fin s × Fin n) × Fin DQ, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_phi (hQcoef idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NQ hNQ using hQ_ev
    let NPmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DP)).sup NP
    let NQmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DQ)).sup NQ
    refine ⟨1, max NPmax NQmax, ?_⟩
    intro N hN π hm hi hdeg i j t h ht
    have hN_P : NPmax ≤ N := le_trans (le_max_left _ _) hN
    have hN_Q : NQmax ≤ N := le_trans (le_max_right _ _) hN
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
    have hQint : ∀ (i : Fin s) (ν : Fin n) (a : ℕ), a ≤ t →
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
    have hFint : ∀ (ν : Fin n) (j : Fin n) (a : ℕ), a < f * N →
        IntegralAway π (φ ((carlitzMatrix (Fq := Fq) K p n ν j).coeff a)) := by
      intro ν j a ha
      rw [hφ ⟨_, hFcoef ν j a⟩, hFval ν j a (hFcoef ν j a)]
      by_cases hνj : ν = j
      · subst hνj
        rw [show (carlitzMatrix (Fq := Fq) K p n) ν ν = carlitzOp (Fq := Fq) K p from
          Matrix.diagonal_apply_eq _ _]
        exact integralAway_coeff_carlitzOp hp f hf hm hi a (by rw [hdeg]; exact ha)
      · rw [show (carlitzMatrix (Fq := Fq) K p n) ν j = 0 from
          Matrix.diagonal_apply_ne _ hνj]
        exact integralAway_zero hi
    rw [show ψ ⟨((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t, h⟩ =
        φ (((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t) from
      (hφ ⟨((P + Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t, h⟩).symm]
    rw [hMformula i j t]
    have htermR : ∀ (ν : Fin n) (x : ℕ × ℕ),
        (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^ (p ^ x.1) ∈ R :=
      fun ν x => R.mul_mem (hQcoef i ν x.1) (R.pow_mem (hFcoef ν j x.2) _)
    have hinnerR : ∀ ν : Fin n,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^
            (p ^ x.1)) ∈ R :=
      fun ν => Subring.sum_mem R fun x _ => htermR ν x
    have hsumR : (∑ ν : Fin n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^
          (p ^ x.1)) ∈ R :=
      Subring.sum_mem R fun ν _ => hinnerR ν
    rw [hφ_add (hPcoef i j t) hsumR]
    rw [hφ_sum (α := Fin n) Finset.univ
      (fun ν : Fin n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^
          (p ^ x.1)) (fun ν _ => hinnerR ν)]
    refine (hI _).mp (I.add_mem ((hI _).mpr hPint) ?_)
    refine Subring.sum_mem I fun ν _ => ?_
    rw [hφ_sum (α := ℕ × ℕ) (Finset.HasAntidiagonal.antidiagonal t)
      (fun x => (Q i ν).coeff x.1 *
        ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^ (p ^ x.1))
      (fun x _ => htermR ν x)]
    refine Subring.sum_mem I fun x hx => ?_
    have hxy : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hφ_mul (hQcoef i ν x.1) (R.pow_mem (hFcoef ν j x.2) _),
      hφ_pow (hFcoef ν j x.2) _]
    refine I.mul_mem ((hI _).mpr (hQint i ν x.1 (by omega))) ?_
    exact I.pow_mem ((hI _).mpr (hFint ν j x.2 (by omega))) _
  refine ⟨hkerL, hkerR, ?_, ?_⟩
  · exact truncIntegral_map_of_controlled (Fq := Fq) f
      (P + Q * carlitzMatrix (Fq := Fq) K p n) L hLc R hRroot ψ halg hS hMcoef hcoefL hMint φ hφ
  · exact truncIntegral_map_of_controlled (Fq := Fq) f
      (P + Q * carlitzMatrix (Fq := Fq) K p n) R' hRc R hRroot ψ halg hS hMcoef hcoefR hMint φ hφ

/-- **E17q-spec. General case by specialization** (specialization and row extraction).
For controlled kernel matrices of `M = P + Q𝓔`: if a pair tensor were nonzero, let `B` be the
`k`-algebra generated by the coefficients of `P, Q`, the `p^k`-th powers of `S` and their inverses
(f.g. domain); E16 `exists_specialization` (composed with an embedding of `k̄` into `K`) gives
`ψ : B → K` with algebraic values, injective on the `k`-span of the `e`-th powers of the relevant
entries; extend to the perfect closure (E17q-6c), map `P, Q, L, R` coefficientwise (E17q-6a):
the images are kernel matrices for `ψ(M)` with truncated integrality (control, with `R` = preimage
of the integral-away subring), so E17q-A applies, while E17q-6b keeps the tensor nonzero.
*asm*: E17q-spec-2 (choose `T`), E17q-spec-1, E17q-6c (perfect extension), E17q-spec-3, E17q-A,
E17q-6b. -/
theorem pairVanishes_of_controlled_of_cofinalCount
    (hCofinal : Arithmetic.FrobeniusCountCofinalAll Fq) [Algebra (RatFunc Fq) K]
    [IsAlgClosed K] (hp : p = ringChar Fq) {s n : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (hL : L * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0)
    (hR : (P + Q * carlitzMatrix (Fq := Fq) K p n) * R = 0)
    (hLc : CoeffControlled (Fq := Fq) (P + Q * carlitzMatrix (Fq := Fq) K p n) L)
    (hRc : CoeffControlled (Fq := Fq) (P + Q * carlitzMatrix (Fq := Fq) K p n) R) :
    PairVanishes (Fq := Fq) (L * Q * carlitzMatrix (Fq := Fq) K p n) R := by
  classical
  intro i j α β
  by_contra hne
  haveI : CharP Fq p := by rw [hp]; exact ringChar.charP Fq
  letI : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  haveI : Finite Fq := Finite.of_fintype Fq
  let f : ℕ := Module.finrank (ZMod p) Fq
  have hf : Fintype.card Fq = p ^ f := (FiniteField.pow_finrank_eq_card p Fq).symm
  haveI : PerfectRing K p := IsAlgClosed.perfectRing K p
  let M : Matrix (Fin s) (Fin n) (SkewSeries K p) :=
    P + Q * carlitzMatrix (Fq := Fq) K p n
  obtain ⟨cL, SL, hSL_ctrl, hctrlL⟩ := hLc
  obtain ⟨cR, SR, hSR_ctrl, hctrlR⟩ := hRc
  choose dP hdP using fun ij : Fin s × Fin n => hP ij.1 ij.2
  choose dQ hdQ using fun ij : Fin s × Fin n => hQ ij.1 ij.2
  let DP := (Finset.univ : Finset (Fin s × Fin n)).sup dP
  let DQ := (Finset.univ : Finset (Fin s × Fin n)).sup dQ
  have hPzero : ∀ i j t, DP ≤ t → (P i j).coeff t = 0 := by
    intro i j t ht
    exact hdP (i, j) t (le_trans (Finset.le_sup (f := dP) (Finset.mem_univ (i, j))) ht)
  have hQzero : ∀ i j t, DQ ≤ t → (Q i j).coeff t = 0 := by
    intro i j t ht
    exact hdQ (i, j) t (le_trans (Finset.le_sup (f := dQ) (Finset.mem_univ (i, j))) ht)
  let aν : Fin n → K := fun ν =>
    (iterateFrobeniusEquiv K p i).symm (((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i)
  let bν : Fin n → K := fun ν => (R ν β).coeff j
  let G1 : Finset K := (Finset.univ : Finset ((Fin s × Fin n) × Fin DP)).image
    (fun idx => (P idx.1.1 idx.1.2).coeff (idx.2 : ℕ))
  let G2 : Finset K := (Finset.univ : Finset ((Fin s × Fin n) × Fin DQ)).image
    (fun idx => (Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ))
  let G3 : Finset K := (Finset.univ : Finset (Fin n)).image aν
  let G4 : Finset K := (Finset.univ : Finset (Fin n)).image bν
  let Gtot : Finset K := G1 ∪ G2 ∪ SL ∪ SR ∪ G3 ∪ G4
  have memG1 : ∀ x ∈ G1, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memG2 : ∀ x ∈ G2, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memSL : ∀ x ∈ SL, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memSR : ∀ x ∈ SR, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memG3 : ∀ x ∈ G3, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  have memG4 : ∀ x ∈ G4, x ∈ Gtot := fun x hx => by simp [Gtot, hx]
  let B : Subalgebra (RatFunc Fq) K := Algebra.adjoin (RatFunc Fq) (Gtot : Set K)
  have hG_B : ∀ x ∈ Gtot, x ∈ B := fun x hx =>
    Algebra.subset_adjoin (by simpa using hx)
  have hG1_B : ∀ x ∈ G1, x ∈ B := fun x hx => hG_B x (memG1 x hx)
  have hG2_B : ∀ x ∈ G2, x ∈ B := fun x hx => hG_B x (memG2 x hx)
  have hSL_B : ∀ x ∈ SL, x ∈ B := fun x hx => hG_B x (memSL x hx)
  have hSR_B : ∀ x ∈ SR, x ∈ B := fun x hx => hG_B x (memSR x hx)
  have hG3_B : ∀ x ∈ G3, x ∈ B := fun x hx => hG_B x (memG3 x hx)
  have hG4_B : ∀ x ∈ G4, x ∈ B := fun x hx => hG_B x (memG4 x hx)
  have haν_B : ∀ ν : Fin n, aν ν ∈ B := fun ν =>
    hG3_B _ (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)
  have hbν_B : ∀ ν : Fin n, bν ν ∈ B := fun ν =>
    hG4_B _ (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)
  have hP_B : ∀ i j t, (P i j).coeff t ∈ B := by
    intro i j t
    by_cases ht : t < DP
    · refine hG1_B _ (Finset.mem_image.mpr ⟨((i, j), (⟨t, ht⟩ : Fin DP)), Finset.mem_univ _, rfl⟩)
    · have hz : (P i j).coeff t = 0 := hPzero i j t (le_of_not_gt ht)
      rw [hz]; exact B.zero_mem
  have hQ_B : ∀ i j t, (Q i j).coeff t ∈ B := by
    intro i j t
    by_cases ht : t < DQ
    · refine hG2_B _ (Finset.mem_image.mpr ⟨((i, j), (⟨t, ht⟩ : Fin DQ)), Finset.mem_univ _, rfl⟩)
    · have hz : (Q i j).coeff t = 0 := hQzero i j t (le_of_not_gt ht)
      rw [hz]; exact B.zero_mem
  have hF_B : ∀ ν j t, (carlitzMatrix (Fq := Fq) K p n ν j).coeff t ∈ B := by
    intro ν j t
    by_cases hν : ν = j
    · subst hν
      rw [show carlitzMatrix (Fq := Fq) K p n ν ν = carlitzOp (Fq := Fq) K p from
        Matrix.diagonal_apply_eq _ _]
      change algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t)) ∈ B
      exact B.algebraMap_mem _
    · rw [show carlitzMatrix (Fq := Fq) K p n ν j = 0 from
        Matrix.diagonal_apply_ne _ hν]
      exact B.zero_mem
  have hQF_B : ∀ i j t, ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t ∈ B := by
    intro i j t
    have hsum : ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        ∑ ν : Fin n, (Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
    rw [hsum]
    refine Subalgebra.sum_mem B fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subalgebra.sum_mem B fun x _ => ?_
    exact B.mul_mem (hQ_B i ν x.1) (B.pow_mem (hF_B ν j x.2) _)
  have hM_B : ∀ i j t, (M i j).coeff t ∈ B := by
    intro i j t
    have h : (M i j).coeff t =
        (P i j).coeff t + ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t := rfl
    rw [h]
    exact B.add_mem (hP_B i j t) (hQF_B i j t)
  let Wfin : Finset K :=
    ((Finset.univ : Finset (Fin n)).image aν) ∪ ((Finset.univ : Finset (Fin n)).image bν)
  let V : Submodule (RatFunc Fq) K := Submodule.span (RatFunc Fq) (Wfin : Set K)
  haveI : FiniteDimensional (RatFunc Fq) V := inferInstance
  have hW_B : ∀ y ∈ Wfin, y ∈ B := by
    intro y hy
    have hy' : y ∈ (Finset.univ : Finset (Fin n)).image aν ∪
        (Finset.univ : Finset (Fin n)).image bν := by simpa [Wfin] using hy
    rcases Finset.mem_union.mp hy' with h | h
    · obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp h
      exact haν_B ν
    · obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp h
      exact hbν_B ν
  have hV_B : ∀ x ∈ V, x ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hW_B y hy
    | zero => exact B.zero_mem
    | add y z _ _ ihy ihz => exact B.add_mem ihy ihz
    | smul c y _ ihy =>
      have e : c • y = algebraMap (RatFunc Fq) K c * y := Algebra.smul_def c y
      rw [e]
      exact B.mul_mem (B.algebraMap_mem c) ihy
  let r := Module.finrank (RatFunc Fq) V
  let b : Module.Basis (Fin r) (RatFunc Fq) V := Module.finBasis (RatFunc Fq) V
  let wK : Fin r → K := fun t => (b t : K)
  have hwK_B : ∀ t, wK t ∈ B := fun t => hV_B (wK t) (b t).2
  let wB : Fin r → B := fun t => ⟨wK t, hwK_B t⟩
  have hwK_li : LinearIndependent (RatFunc Fq) wK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hb := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hb
    apply hb c
    apply Subtype.ext
    simpa [wK] using hc
  have hwB_li : LinearIndependent (RatFunc Fq) wB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hK : (∑ t, c t • wK t) = 0 := by
      have hval := congrArg (fun x : B => (x : K)) hc
      simpa [wB, wK] using hval
    exact (Fintype.linearIndependent_iff.mp hwK_li) c hK
  obtain ⟨ψB, hψB_alg, hψB_li⟩ :=
    exists_specialization_alg (Fq := Fq) (K := K) Gtot wB hwB_li
  let Bsub : Subring K := B.toSubring
  obtain ⟨Rsub, hBR, ψ', hRmem, hRagree⟩ :=
    exists_perfect_extension (K := K) (p := p) Bsub ψB.toRingHom
  let φ : K → K := fun x => if h : x ∈ Rsub then ψ' ⟨x, h⟩ else 0
  have hφ_mem : ∀ x (hx : x ∈ Rsub), φ x = ψ' ⟨x, hx⟩ := by
    intro x hx
    simp [φ, hx]
  have hφ : ∀ x : Rsub, φ x = ψ' x := by
    intro x
    exact hφ_mem x x.2
  have hRroot : ∀ x : K, x ^ p ∈ Rsub → x ∈ Rsub := by
    intro x hx
    obtain ⟨k, hk⟩ := (hRmem (x ^ p)).mp hx
    apply (hRmem x).mpr
    refine ⟨k + 1, ?_⟩
    have e : (x ^ p) ^ (p ^ k) = x ^ (p ^ (k + 1)) := by
      rw [← pow_mul, pow_succ']
    rw [← e]; exact hk
  have hRroot_iter : ∀ (k : ℕ) (x : K), x ^ (p ^ k) ∈ Rsub → x ∈ Rsub := by
    intro k
    induction k with
    | zero =>
      intro x h
      simpa using h
    | succ k ih =>
      intro x h
      have hy : (x ^ p) ^ (p ^ k) = x ^ (p ^ (k + 1)) := by
        rw [← pow_mul, pow_succ']
      exact hRroot x (ih (x ^ p) (by rw [hy]; exact h))
  have hB_R : ∀ x : K, x ∈ B → x ∈ Rsub := fun x hx => hBR hx
  have hkR : ∀ c : RatFunc Fq, ∃ h : algebraMap (RatFunc Fq) K c ∈ Rsub,
      ψ' ⟨algebraMap (RatFunc Fq) K c, h⟩ = algebraMap (RatFunc Fq) K c := by
    intro c
    have hBmem : algebraMap (RatFunc Fq) K c ∈ B := B.algebraMap_mem c
    refine ⟨hBR hBmem, ?_⟩
    have hBeq : (⟨algebraMap (RatFunc Fq) K c, hBmem⟩ : B) =
        algebraMap (RatFunc Fq) B c := by
      apply Subtype.ext
      simp [Subalgebra.algebraMap_apply]
    have hagree := hRagree ⟨algebraMap (RatFunc Fq) K c, hBmem⟩
    have e2 : Subring.inclusion hBR ⟨algebraMap (RatFunc Fq) K c, hBmem⟩ =
        ⟨algebraMap (RatFunc Fq) K c, hBR hBmem⟩ := rfl
    rw [← e2, hagree]
    show ψB ⟨algebraMap (RatFunc Fq) K c, hBmem⟩ = algebraMap (RatFunc Fq) K c
    rw [hBeq]
    exact AlgHom.commutes ψB c
  have hP_R : ∀ i j t, (P i j).coeff t ∈ Rsub := fun i j t => hB_R _ (hP_B i j t)
  have hQ_R : ∀ i j t, (Q i j).coeff t ∈ Rsub := fun i j t => hB_R _ (hQ_B i j t)
  have hM_R : ∀ i j t, (M i j).coeff t ∈ Rsub := fun i j t => hB_R _ (hM_B i j t)
  have hF_R : ∀ ν j t, (carlitzMatrix (Fq := Fq) K p n ν j).coeff t ∈ Rsub := by
    intro ν j t
    by_cases hν : ν = j
    · subst hν
      rw [show carlitzMatrix (Fq := Fq) K p n ν ν = carlitzOp (Fq := Fq) K p from
        Matrix.diagonal_apply_eq _ _]
      exact (hkR (expCoeff Fq (p ^ t))).choose
    · rw [show carlitzMatrix (Fq := Fq) K p n ν j = 0 from
        Matrix.diagonal_apply_ne _ hν]
      exact Rsub.zero_mem
  have hLperf : ∀ α β t, ∃ k : ℕ, ((L α β).coeff t) ^ (p ^ k) ∈
      Subring.closure ((SL : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t}) := by
    intro α β t
    let R0 : Subring K :=
      Subring.closure ((SL : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t})
    obtain ⟨Rcl, hR0R, hrootcl, hmemcl⟩ :=
      exists_rootClosureSubring (K := K) (p := p) R0
    have hSR : ∀ x ∈ SL, x ∈ Rcl := fun x hx =>
      hR0R (Subring.subset_closure (Or.inl hx))
    have hMR : ∀ i j t', (M i j).coeff t' ∈ Rcl := fun i j t' =>
      hR0R (Subring.subset_closure (Or.inr ⟨i, j, t', rfl⟩))
    have hXR : (L α β).coeff t ∈ Rcl :=
      hctrlL Rcl hrootcl hSR (t + 1) (fun i j t' _ => hMR i j t') α β t (Nat.lt_succ_self t)
    simpa [R0] using (hmemcl _).mp hXR
  have hRperf : ∀ α β t, ∃ k : ℕ, ((R α β).coeff t) ^ (p ^ k) ∈
      Subring.closure ((SR : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t}) := by
    intro α β t
    let R0 : Subring K :=
      Subring.closure ((SR : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t})
    obtain ⟨Rcl, hR0R, hrootcl, hmemcl⟩ :=
      exists_rootClosureSubring (K := K) (p := p) R0
    have hSR : ∀ x ∈ SR, x ∈ Rcl := fun x hx =>
      hR0R (Subring.subset_closure (Or.inl hx))
    have hMR : ∀ i j t', (M i j).coeff t' ∈ Rcl := fun i j t' =>
      hR0R (Subring.subset_closure (Or.inr ⟨i, j, t', rfl⟩))
    have hXR : (R α β).coeff t ∈ Rcl :=
      hctrlR Rcl hrootcl hSR (t + 1) (fun i j t' _ => hMR i j t') α β t (Nat.lt_succ_self t)
    simpa [R0] using (hmemcl _).mp hXR
  have hclL_B : ∀ x ∈ Subring.closure ((SL : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t}),
      x ∈ B := by
    intro x hx
    have hle : Subring.closure ((SL : Set K) ∪
        {y : K | ∃ i j t, y = (M i j).coeff t}) ≤ B.toSubring := by
      rw [Subring.closure_le]
      rintro y (hy | ⟨i, j, t, rfl⟩)
      · exact hSL_B y hy
      · exact hM_B i j t
    exact hle hx
  have hclR_B : ∀ x ∈ Subring.closure ((SR : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t}),
      x ∈ B := by
    intro x hx
    have hle : Subring.closure ((SR : Set K) ∪
        {y : K | ∃ i j t, y = (M i j).coeff t}) ≤ B.toSubring := by
      rw [Subring.closure_le]
      rintro y (hy | ⟨i, j, t, rfl⟩)
      · exact hSR_B y hy
      · exact hM_B i j t
    exact hle hx
  have hL_R : ∀ α β t, (L α β).coeff t ∈ Rsub := by
    intro α β t
    obtain ⟨k, hk⟩ := hLperf α β t
    exact hRroot_iter k _ (hB_R _ (hclL_B _ hk))
  have hR_R : ∀ α β t, (R α β).coeff t ∈ Rsub := by
    intro α β t
    obtain ⟨k, hk⟩ := hRperf α β t
    exact hRroot_iter k _ (hB_R _ (hclR_B _ hk))
  have hφ_zero : φ 0 = 0 := by
    have h : φ ((0 : Rsub) : K) = ψ' (0 : Rsub) := hφ 0
    rw [map_zero] at h
    simpa using h
  have hφ_add : ∀ {x y : K}, x ∈ Rsub → y ∈ Rsub → φ (x + y) = φ x + φ y := by
    intro x y hx hy
    have e : (⟨x + y, Rsub.add_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
    rw [hφ ⟨x + y, Rsub.add_mem hx hy⟩, e, map_add, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
  have hφ_mul : ∀ {x y : K}, x ∈ Rsub → y ∈ Rsub → φ (x * y) = φ x * φ y := by
    intro x y hx hy
    have e : (⟨x * y, Rsub.mul_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
    rw [hφ ⟨x * y, Rsub.mul_mem hx hy⟩, e, map_mul, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩]
  have hφ_pow : ∀ {x : K} (hx : x ∈ Rsub) (n : ℕ), φ (x ^ n) = φ x ^ n := by
    intro x hx n
    have e : (⟨x ^ n, Rsub.pow_mem hx n⟩ : Rsub) = ⟨x, hx⟩ ^ n := Subtype.ext rfl
    rw [hφ ⟨x ^ n, Rsub.pow_mem hx n⟩, e, map_pow, ← hφ ⟨x, hx⟩]
  have hφ_sum : ∀ {α : Type} (G : Finset α) (g : α → K), (∀ a ∈ G, g a ∈ Rsub) →
      φ (∑ a ∈ G, g a) = ∑ a ∈ G, φ (g a) := by
    intro α G g hg
    induction G using Finset.induction_on with
    | empty => simp [hφ_zero]
    | insert a s ha ih =>
      have hsum : (∑ b ∈ s, g b) ∈ Rsub :=
        Subring.sum_mem Rsub fun b hb => hg b (Finset.mem_insert_of_mem hb)
      rw [Finset.sum_insert ha, hφ_add (hg a (Finset.mem_insert_self a s)) hsum,
        Finset.sum_insert ha, ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
  have hψ'_B : ∀ (x : K) (hxB : x ∈ B),
      ψ' ⟨x, hB_R x hxB⟩ = ψB ⟨x, hxB⟩ := by
    intro x hxB
    have h := hRagree (⟨x, hxB⟩ : Bsub)
    have e : (Subring.inclusion hBR ⟨x, hxB⟩ : Rsub) = ⟨x, hB_R x hxB⟩ := Subtype.ext rfl
    rw [e] at h
    exact h
  have halg_φ_B : ∀ (x : K) (hx : x ∈ B), IsAlgebraic (RatFunc Fq) (φ x) := by
    intro x hx
    rw [hφ_mem x (hB_R x hx), hψ'_B x hx]
    exact hψB_alg ⟨x, hx⟩
  have hFvalR : ∀ ν j t (h : (carlitzMatrix (Fq := Fq) K p n ν j).coeff t ∈ Rsub),
      ψ' ⟨(carlitzMatrix (Fq := Fq) K p n ν j).coeff t, h⟩ =
        (carlitzMatrix (Fq := Fq) K p n ν j).coeff t := by
    intro ν j t h
    by_cases hν : ν = j
    · subst hν
      have hd : (carlitzMatrix (Fq := Fq) K p n ν ν) = carlitzOp (Fq := Fq) K p :=
        Matrix.diagonal_apply_eq _ _
      have hcoeff : (carlitzMatrix (Fq := Fq) K p n ν ν).coeff t =
          (carlitzOp (Fq := Fq) K p).coeff t :=
        congrArg (fun a : SkewSeries K p => a.coeff t) hd
      have hkE := hkR (expCoeff Fq (p ^ t))
      have e : (⟨(carlitzMatrix (Fq := Fq) K p n ν ν).coeff t, h⟩ : Rsub) =
          ⟨(carlitzOp (Fq := Fq) K p).coeff t, hkE.choose⟩ := Subtype.ext hcoeff
      calc ψ' ⟨(carlitzMatrix (Fq := Fq) K p n ν ν).coeff t, h⟩
          = ψ' ⟨(carlitzOp (Fq := Fq) K p).coeff t, hkE.choose⟩ := congrArg ψ' e
        _ = (carlitzOp (Fq := Fq) K p).coeff t := hkE.choose_spec
        _ = (carlitzMatrix (Fq := Fq) K p n ν ν).coeff t := hcoeff.symm
    · have hd : (carlitzMatrix (Fq := Fq) K p n ν j) = 0 :=
        Matrix.diagonal_apply_ne _ hν
      have hdcoeff : (carlitzMatrix (Fq := Fq) K p n ν j).coeff t = 0 := by
        rw [hd]; rfl
      have e : (⟨(carlitzMatrix (Fq := Fq) K p n ν j).coeff t, h⟩ : Rsub) = 0 :=
        Subtype.ext (by simpa using hdcoeff)
      calc ψ' ⟨(carlitzMatrix (Fq := Fq) K p n ν j).coeff t, h⟩
          = ψ' (0 : Rsub) := congrArg ψ' e
        _ = 0 := map_zero ψ'
        _ = (carlitzMatrix (Fq := Fq) K p n ν j).coeff t := hdcoeff.symm
  have hMint : ∃ cM NM : ℕ, ∀ N ≥ NM, ∀ π : Fq[X], π.Monic → Irreducible π → π.natDegree = N →
      ∀ i j t (h : (M i j).coeff t ∈ Rsub), t + cM < f * N →
        IntegralAway π (ψ' ⟨(M i j).coeff t, h⟩) := by
    classical
    have hP_ev : ∀ idx : (Fin s × Fin n) × Fin DP, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((P idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_φ_B _ (hP_B idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NP hNP using hP_ev
    have hQ_ev : ∀ idx : (Fin s × Fin n) × Fin DQ, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (φ ((Q idx.1.1 idx.1.2).coeff (idx.2 : ℕ))) :=
      fun idx => eventually_integralAway (Fq := Fq) _
        (halg_φ_B _ (hQ_B idx.1.1 idx.1.2 (idx.2 : ℕ)))
    choose NQ hNQ using hQ_ev
    let NPmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DP)).sup NP
    let NQmax := (Finset.univ : Finset ((Fin s × Fin n) × Fin DQ)).sup NQ
    refine ⟨1, max NPmax NQmax, ?_⟩
    intro N hN π hm hi hdeg i j t h ht
    have hN_P : NPmax ≤ N := le_trans (le_max_left _ _) hN
    have hN_Q : NQmax ≤ N := le_trans (le_max_right _ _) hN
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
    have hQint : ∀ (i : Fin s) (ν : Fin n) (a : ℕ), a ≤ t →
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
    have hFint : ∀ (ν : Fin n) (j : Fin n) (a : ℕ), a < f * N →
        IntegralAway π (φ ((carlitzMatrix (Fq := Fq) K p n ν j).coeff a)) := by
      intro ν j a ha
      rw [hφ_mem _ (hF_R ν j a), hFvalR ν j a (hF_R ν j a)]
      by_cases hνj : ν = j
      · subst hνj
        rw [show (carlitzMatrix (Fq := Fq) K p n) ν ν = carlitzOp (Fq := Fq) K p from
          Matrix.diagonal_apply_eq _ _]
        exact integralAway_coeff_carlitzOp hp f hf hm hi a (by rw [hdeg]; exact ha)
      · rw [show (carlitzMatrix (Fq := Fq) K p n) ν j = 0 from
          Matrix.diagonal_apply_ne _ hνj]
        exact integralAway_zero hi
    have hMformula : (M i j).coeff t =
        (P i j).coeff t + ∑ ν : Fin n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^ (p ^ x.1) := by
      have h1 : (M i j).coeff t =
          (P i j).coeff t + ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t := rfl
      rw [h1]
      congr 1
      have hsum : ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
          ∑ ν : Fin n, (Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t := by
        rw [Matrix.mul_apply]
        let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
        exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
      rw [hsum]
      refine Finset.sum_congr rfl fun ν _ => SkewSeries.coeff_mul _ _ _
    rw [show ψ' ⟨(M i j).coeff t, h⟩ = φ ((M i j).coeff t) from (hφ_mem _ h).symm]
    rw [hMformula]
    have htermR : ∀ (ν : Fin n) (x : ℕ × ℕ),
        (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^ (p ^ x.1) ∈ Rsub :=
      fun ν x => Rsub.mul_mem (hQ_R i ν x.1) (Rsub.pow_mem (hF_R ν j x.2) _)
    have hinnerR : ∀ ν : Fin n,
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
          (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^
            (p ^ x.1)) ∈ Rsub :=
      fun ν => Subring.sum_mem Rsub fun x _ => htermR ν x
    have hsumR : (∑ ν : Fin n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^
          (p ^ x.1)) ∈ Rsub :=
      Subring.sum_mem Rsub fun ν _ => hinnerR ν
    rw [hφ_add (hP_R i j t) hsumR]
    rw [hφ_sum (α := Fin n) Finset.univ
      (fun ν : Fin n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal t,
        (Q i ν).coeff x.1 * ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^
          (p ^ x.1)) (fun ν _ => hinnerR ν)]
    refine (hI _).mp (I.add_mem ((hI _).mpr hPint) ?_)
    refine Subring.sum_mem I fun ν _ => ?_
    rw [hφ_sum (α := ℕ × ℕ) (Finset.HasAntidiagonal.antidiagonal t)
      (fun x => (Q i ν).coeff x.1 *
        ((carlitzMatrix (Fq := Fq) K p n) ν j).coeff x.2 ^ (p ^ x.1))
      (fun x _ => htermR ν x)]
    refine Subring.sum_mem I fun x hx => ?_
    have hxy : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hφ_mul (hQ_R i ν x.1) (Rsub.pow_mem (hF_R ν j x.2) _),
      hφ_pow (hF_R ν j x.2) _]
    refine I.mul_mem ((hI _).mpr (hQint i ν x.1 (by omega))) ?_
    exact I.pow_mem ((hI _).mpr (hFint ν j x.2 (by omega))) _
  have image_trunc : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin m) (SkewSeries K p))
      (SX : Finset K) (cX : ℕ),
      (∀ x ∈ SX, x ∈ B) →
      (∀ R0 : Subring K, (∀ x : K, x ^ p ∈ R0 → x ∈ R0) → (∀ x ∈ SX, x ∈ R0) →
        ∀ t : ℕ, (∀ i j t', t' < t + cX → (M i j).coeff t' ∈ R0) →
          ∀ α β t', t' < t → (X α β).coeff t' ∈ R0) →
      (∀ α β t, ∃ k : ℕ, ((X α β).coeff t) ^ (p ^ k) ∈
        Subring.closure ((SX : Set K) ∪ {y : K | ∃ i j t, y = (M i j).coeff t})) →
      TruncIntegral (Fq := Fq) f
        (Matrix.of fun i j => (⟨fun t => φ ((X i j).coeff t)⟩ : SkewSeries K p)) := by
    intro m X SX cX hSX_B hctrl hperf
    obtain ⟨cM, NM, hMint'⟩ := hMint
    have hSX_alg : ∀ y : {x : K // x ∈ SX}, ∃ N : ℕ, ∀ π : Fq[X], Irreducible π →
        N ≤ π.natDegree → IntegralAway π (ψ' ⟨y.1, hB_R y.1 (hSX_B y.1 y.2)⟩) := by
      intro y
      refine eventually_integralAway (Fq := Fq) _ ?_
      rw [hψ'_B y.1 (hSX_B y.1 y.2)]
      exact hψB_alg ⟨y.1, hSX_B y.1 y.2⟩
    choose NS hNS using hSX_alg
    have hcl_B : ∀ x ∈ Subring.closure ((SX : Set K) ∪
        {y : K | ∃ i j t, y = (M i j).coeff t}), x ∈ B := by
      intro x hx
      have hle : Subring.closure ((SX : Set K) ∪
          {y : K | ∃ i j t, y = (M i j).coeff t}) ≤ B.toSubring := by
        rw [Subring.closure_le]
        rintro y (hy | ⟨i, j, t, rfl⟩)
        · exact hSX_B y hy
        · exact hM_B i j t
      exact hle hx
    have hX_R : ∀ α β t, (X α β).coeff t ∈ Rsub := by
      intro α β t
      obtain ⟨k, hk⟩ := hperf α β t
      exact hRroot_iter k _ (hB_R _ (hcl_B _ hk))
    refine ⟨cX + cM + 1, max NM (SX.attach.sup NS), ?_⟩
    intro N hN π hm hi hdeg α β t ht
    have hN_M : NM ≤ N := le_trans (le_max_left _ _) hN
    have hN_S : ∀ y : {x : K // x ∈ SX}, NS y ≤ N := fun y =>
      le_trans (Finset.le_sup (f := NS) (Finset.mem_attach SX y))
        (le_trans (le_max_right _ _) hN)
    obtain ⟨I, hI⟩ := exists_integralAwaySubring (Fq := Fq) (K := K) π hi
    let T : Subring K :=
      { carrier := {x : K | ∃ hx : x ∈ Rsub, ψ' ⟨x, hx⟩ ∈ I}
        one_mem' := by
          refine ⟨Rsub.one_mem, ?_⟩
          have e : (⟨1, Rsub.one_mem⟩ : Rsub) = 1 := Subtype.ext rfl
          rw [e, map_one]; exact I.one_mem
        zero_mem' := by
          refine ⟨Rsub.zero_mem, ?_⟩
          have e : (⟨0, Rsub.zero_mem⟩ : Rsub) = 0 := Subtype.ext rfl
          rw [e, map_zero]; exact I.zero_mem
        mul_mem' := by
          rintro x y ⟨hx, hxI⟩ ⟨hy, hyI⟩
          refine ⟨Rsub.mul_mem hx hy, ?_⟩
          have e : (⟨x * y, Rsub.mul_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
          rw [e, map_mul]; exact I.mul_mem hxI hyI
        add_mem' := by
          rintro x y ⟨hx, hxI⟩ ⟨hy, hyI⟩
          refine ⟨Rsub.add_mem hx hy, ?_⟩
          have e : (⟨x + y, Rsub.add_mem hx hy⟩ : Rsub) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
          rw [e, map_add]; exact I.add_mem hxI hyI
        neg_mem' := by
          rintro x ⟨hx, hxI⟩
          refine ⟨Rsub.neg_mem hx, ?_⟩
          have e : (⟨-x, Rsub.neg_mem hx⟩ : Rsub) = -⟨x, hx⟩ := Subtype.ext rfl
          rw [e, map_neg]; exact I.neg_mem hxI }
    have hTroot : ∀ x : K, x ^ p ∈ T → x ∈ T := by
      rintro x ⟨hxpR, hxpI⟩
      have hxR : x ∈ Rsub := hRroot x hxpR
      refine ⟨hxR, (hI _).mpr ?_⟩
      have h1 : IntegralAway π (ψ' ⟨x ^ p, hxpR⟩) := (hI _).mp hxpI
      have e : (⟨x ^ p, hxpR⟩ : Rsub) = (⟨x, hxR⟩ : Rsub) ^ p := Subtype.ext rfl
      rw [e, map_pow] at h1
      exact IntegralAway.of_pow (Fq := Fq) (π := π) h1
    have hST : ∀ y ∈ SX, y ∈ T := by
      intro y hy
      refine ⟨hB_R y (hSX_B y hy), (hI _).mpr ?_⟩
      exact hNS ⟨y, hy⟩ π hi (by rw [hdeg]; exact hN_S ⟨y, hy⟩)
    have hMT : ∀ i j t' (ht' : t' + cM < f * N), (M i j).coeff t' ∈ T := by
      intro i j t' ht'
      refine ⟨hM_R i j t', (hI _).mpr ?_⟩
      exact hMint' N hN_M π hm hi hdeg i j t' (hM_R i j t') ht'
    have hXT : (X α β).coeff t ∈ T := by
      refine hctrl T hTroot hST (t + 1) (fun i j t' ht' => ?_) α β t (Nat.lt_succ_self t)
      exact hMT i j t' (by omega)
    obtain ⟨hxR, hxI⟩ := hXT
    have hint : IntegralAway π (ψ' ⟨(X α β).coeff t, hxR⟩) := (hI _).mp hxI
    change IntegralAway π (φ ((X α β).coeff t))
    rw [hφ_mem _ (hX_R α β t)]
    have e1 : ψ' ⟨(X α β).coeff t, hxR⟩ = ψ' ⟨(X α β).coeff t, hX_R α β t⟩ :=
      congrArg ψ' (Subtype.ext rfl)
    rw [e1] at hint
    exact hint
  have hTruncL : TruncIntegral (Fq := Fq) f
      (Matrix.of fun i j => (⟨fun t => φ ((L i j).coeff t)⟩ : SkewSeries K p)) :=
    image_trunc L SL cL hSL_B hctrlL hLperf
  have hTruncR : TruncIntegral (Fq := Fq) f
      (Matrix.of fun i j => (⟨fun t => φ ((R i j).coeff t)⟩ : SkewSeries K p)) :=
    image_trunc R SR cR hSR_B hctrlR hRperf
  let mp := fun {a b : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p)) =>
    Matrix.of fun i j => (⟨fun t => φ ((X i j).coeff t)⟩ : SkewSeries K p)
  have hmp_add : ∀ {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) (SkewSeries K p)),
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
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
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
      mp (X * Y) = mp X * mp Y := by
    intro a b c X Y hX hY
    exact map_mul_of_subring Rsub ψ' φ hφ X Y hX hY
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
  have hmpF : mp (carlitzMatrix (Fq := Fq) K p n) = carlitzMatrix (Fq := Fq) K p n := by
    apply Matrix.ext
    intro ν j
    apply SkewSeries.coeff_injective
    funext t
    change φ ((carlitzMatrix (Fq := Fq) K p n ν j).coeff t) =
      (carlitzMatrix (Fq := Fq) K p n ν j).coeff t
    rw [hφ_mem _ (hF_R ν j t), hFvalR ν j t (hF_R ν j t)]
  have hQF_R : ∀ i j t, ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t ∈ Rsub := by
    intro i j t
    have hsum : ((Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t =
        ∑ ν : Fin n, (Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun ν => Q i ν * (carlitzMatrix (Fq := Fq) K p n) ν j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem Rsub fun ν _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem Rsub fun x _ => ?_
    exact Rsub.mul_mem (hQ_R i ν x.1) (Rsub.pow_mem (hF_R ν j x.2) _)
  have hmpM : mp M = mp P + mp Q * carlitzMatrix (Fq := Fq) K p n := by
    have hM_eq : M = P + Q * carlitzMatrix (Fq := Fq) K p n := rfl
    rw [hM_eq]
    rw [hmp_add P (Q * carlitzMatrix (Fq := Fq) K p n) hP_R hQF_R]
    rw [hmp_mul Q (carlitzMatrix (Fq := Fq) K p n) hQ_R hF_R]
    rw [hmpF]
  have hLM : L * M = 0 := hL
  have hMR : M * R = 0 := hR
  have hkerL : mp L * (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) = 0 := by
    rw [← hmpM, ← hmp_mul L M hL_R hM_R, hLM]
    exact hmp0
  have hkerR : (mp P + mp Q * carlitzMatrix (Fq := Fq) K p n) * mp R = 0 := by
    rw [← hmpM, ← hmp_mul M R hM_R hR_R, hMR]
    exact hmp0
  have hmpP_poly : ∀ i j, (mp P i j).IsPoly := by
    intro i j
    refine ⟨DP, fun t ht => ?_⟩
    change φ ((P i j).coeff t) = 0
    rw [hPzero i j t ht, hφ_zero]
  have hmpQ_poly : ∀ i j, (mp Q i j).IsPoly := by
    intro i j
    refine ⟨DQ, fun t ht => ?_⟩
    change φ ((Q i j).coeff t) = 0
    rw [hQzero i j t ht, hφ_zero]
  have hmpP_alg : ∀ i j t, IsAlgebraic (RatFunc Fq) ((mp P i j).coeff t) := by
    intro i j t
    change IsAlgebraic (RatFunc Fq) (φ ((P i j).coeff t))
    exact halg_φ_B _ (hP_B i j t)
  have hmpQ_alg : ∀ i j t, IsAlgebraic (RatFunc Fq) ((mp Q i j).coeff t) := by
    intro i j t
    change IsAlgebraic (RatFunc Fq) (φ ((Q i j).coeff t))
    exact halg_φ_B _ (hQ_B i j t)
  have coeffMatrixMul_R : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (SkewSeries K p))
      (Y : Matrix (Fin b) (Fin c) (SkewSeries K p)),
      (∀ i j t, (X i j).coeff t ∈ Rsub) → (∀ i j t, (Y i j).coeff t ∈ Rsub) →
      ∀ i j t, ((X * Y) i j).coeff t ∈ Rsub := by
    intro a b c X Y hX hY i j t
    have hsum : ((X * Y) i j).coeff t =
        ∑ k : Fin b, (X i k * Y k j).coeff t := by
      rw [Matrix.mul_apply]
      let cH : SkewSeries K p →+ K := ⟨⟨fun a => a.coeff t, rfl⟩, fun x y => rfl⟩
      exact map_sum cH (fun k => X i k * Y k j) Finset.univ
    rw [hsum]
    refine Subring.sum_mem Rsub fun k _ => ?_
    rw [SkewSeries.coeff_mul]
    refine Subring.sum_mem Rsub fun x _ => ?_
    exact Rsub.mul_mem (hX i k x.1) (Rsub.pow_mem (hY k j x.2) _)
  have hLQ_R : ∀ i j t, ((L * Q) i j).coeff t ∈ Rsub :=
    coeffMatrixMul_R L Q hL_R hQ_R
  have hU_R : ∀ i j t, ((L * Q * carlitzMatrix (Fq := Fq) K p n) i j).coeff t ∈ Rsub :=
    coeffMatrixMul_R (L * Q) (carlitzMatrix (Fq := Fq) K p n) hLQ_R hF_R
  have hU_img : mp (L * Q * carlitzMatrix (Fq := Fq) K p n) =
      mp L * mp Q * carlitzMatrix (Fq := Fq) K p n := by
    rw [hmp_mul (L * Q) (carlitzMatrix (Fq := Fq) K p n) hLQ_R hF_R]
    rw [hmp_mul L Q hL_R hQ_R, hmpF]
  have hA : PairVanishes (Fq := Fq)
      (mp L * mp Q * carlitzMatrix (Fq := Fq) K p n) (mp R) :=
    pairVanishes_of_truncIntegral_of_cofinalCount (hCofinal := hCofinal)
      (Fq := Fq) (K := K) hp f hf
      (mp P) (mp Q) hmpP_poly hmpQ_poly hmpP_alg hmpQ_alg
      (mp L) (mp R) hkerL hkerR hTruncL hTruncR
  have hA_ij := hA i j α β
  have htermA : ∀ ν : Fin n,
      ((mp L * mp Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i =
        φ (((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i) := by
    intro ν
    rw [← hU_img]
    rfl
  have hφa_term : ∀ ν : Fin n,
      (iterateFrobeniusEquiv K p i).symm
        (((mp L * mp Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i) =
        φ (aν ν) := by
    intro ν
    rw [htermA ν]
    have hu : ((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i =
        (aν ν) ^ (p ^ i) := by
      have h := (iterateFrobeniusEquiv K p i).apply_symm_apply
        (((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i)
      rw [iterateFrobeniusEquiv_def] at h
      exact h.symm
    have hfa : φ (((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i) =
        (iterateFrobeniusEquiv K p i) (φ (aν ν)) := by
      rw [hu, hφ_pow (hB_R _ (haν_B ν)) (p ^ i), iterateFrobeniusEquiv_def]
    rw [hfa, RingEquiv.symm_apply_apply]
  have hφb_term : ∀ ν : Fin n, ((mp R) ν β).coeff j = φ (bν ν) := by
    intro ν
    rfl
  have himg0 : (∑ ν : Fin n, ψ' ⟨aν ν, hB_R _ (haν_B ν)⟩ ⊗ₜ[RatFunc Fq]
      ψ' ⟨bν ν, hR_R ν β j⟩ : K ⊗[RatFunc Fq] K) = 0 := by
    rw [← hA_ij]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hφa_term ν, hφb_term ν, hφ_mem (aν ν) (hB_R _ (haν_B ν)),
      hφ_mem (bν ν) (hR_R ν β j)]
  have hV_R : ∀ x ∈ V, x ∈ Rsub := fun x hx => hB_R x (hV_B x hx)
  have hψ'_w_li : LinearIndependent (RatFunc Fq)
      (fun t : Fin r => ψ' ⟨wK t, hV_R _ (b t).2⟩) := by
    have hfun : (fun t : Fin r => ψ' ⟨wK t, hV_R _ (b t).2⟩) =
        (fun t : Fin r => ψB (wB t)) := by
      funext t
      have e : (⟨wK t, hV_R _ (b t).2⟩ : Rsub) =
          ⟨wK t, hB_R _ (hwK_B t)⟩ := Subtype.ext rfl
      rw [e, hψ'_B (wK t) (hwK_B t)]
    rw [hfun]
    have efun : (fun t : Fin r => ψB (wB t)) = (⇑ψB ∘ wB) := rfl
    rw [efun]
    exact hψB_li
  let ψV : V →ₗ[RatFunc Fq] K :=
    { toFun := fun x => ψ' ⟨(x : K), hV_R x.1 x.2⟩
      map_add' := by
        intro x y
        have hxy : (⟨((x + y : V) : K), hV_R _ (x + y).2⟩ : Rsub) =
            ⟨(x : K), hV_R _ x.2⟩ + ⟨(y : K), hV_R _ y.2⟩ := Subtype.ext rfl
        rw [hxy, map_add]
      map_smul' := by
        intro c x
        change ψ' ⟨((c • x : V) : K), hV_R _ (c • x).2⟩ =
          c • ψ' ⟨(x : K), hV_R _ x.2⟩
        rw [show c • ψ' ⟨(x : K), hV_R _ x.2⟩ =
            algebraMap (RatFunc Fq) K c * ψ' ⟨(x : K), hV_R _ x.2⟩ from
          Algebra.smul_def c _]
        have hsm : (⟨((c • x : V) : K), hV_R _ (c • x).2⟩ : Rsub) =
            ⟨algebraMap (RatFunc Fq) K c, (hkR c).choose⟩ *
              ⟨(x : K), hV_R _ x.2⟩ := by
          apply Subtype.ext
          show ((c • x : V) : K) = algebraMap (RatFunc Fq) K c * (x : K)
          rw [Submodule.coe_smul, Algebra.smul_def]
        rw [hsm, map_mul, (hkR c).choose_spec] }
  have hψV_inj : Function.Injective ψV := by
    intro x y hxy
    have hz : ψV (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz0 : x - y = 0 := by
      have hsum := b.sum_repr (x - y)
      have hzero : (∑ t : Fin r, (b.repr (x - y) t) • ψ' ⟨wK t, hV_R _ (b t).2⟩) = 0 := by
        calc ∑ t : Fin r, (b.repr (x - y) t) • ψ' ⟨wK t, hV_R _ (b t).2⟩
            = ψV (∑ t : Fin r, (b.repr (x - y) t) • b t) := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [map_smul]
                rfl
          _ = ψV (x - y) := by rw [hsum]
          _ = 0 := hz
      have hc := (Fintype.linearIndependent_iff.mp hψ'_w_li) (fun t => b.repr (x - y) t) hzero
      have hsum0 : (∑ t : Fin r, (b.repr (x - y)) t • b t) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hc t, zero_smul]
      exact hsum.symm.trans hsum0
    exact sub_eq_zero.mp hz0
  let VA : Submodule (RatFunc Fq) K := Submodule.span (RatFunc Fq) (Set.range aν)
  let VB : Submodule (RatFunc Fq) K := Submodule.span (RatFunc Fq) (Set.range bν)
  have hVA_le : VA ≤ V := by
    change Submodule.span (RatFunc Fq) (Set.range aν) ≤ V
    rw [Submodule.span_le]
    rintro x ⟨ν, rfl⟩
    apply Submodule.subset_span
    show aν ν ∈ (Wfin : Set K)
    exact Finset.mem_coe.mpr
      (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)))
  have hVB_le : VB ≤ V := by
    change Submodule.span (RatFunc Fq) (Set.range bν) ≤ V
    rw [Submodule.span_le]
    rintro x ⟨ν, rfl⟩
    apply Submodule.subset_span
    show bν ν ∈ (Wfin : Set K)
    exact Finset.mem_coe.mpr
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩)))
  let φ₁ : VA →ₗ[RatFunc Fq] K := ψV.comp (Submodule.inclusion hVA_le)
  let φ₂ : VB →ₗ[RatFunc Fq] K := ψV.comp (Submodule.inclusion hVB_le)
  have hφ₁_inj : Function.Injective φ₁ := by
    intro x y hxy
    apply Submodule.inclusion_injective hVA_le
    apply hψV_inj
    exact hxy
  have hφ₂_inj : Function.Injective φ₂ := by
    intro x y hxy
    apply Submodule.inclusion_injective hVB_le
    apply hψV_inj
    exact hxy
  have hne0 : (∑ ν : Fin n, aν ν ⊗ₜ[RatFunc Fq] bν ν : K ⊗[RatFunc Fq] K) ≠ 0 := by
    simpa [aν, bν] using hne
  have hne_img : (∑ ν : Fin n, φ₁ ⟨aν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[RatFunc Fq]
      φ₂ ⟨bν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : K ⊗[RatFunc Fq] K) ≠ 0 :=
    tensor_ne_zero_of_injective (Fq := Fq) aν bν φ₁ φ₂ hφ₁_inj hφ₂_inj hne0
  have himg_eq : (∑ ν : Fin n, φ₁ ⟨aν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ ⊗ₜ[RatFunc Fq]
      φ₂ ⟨bν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ : K ⊗[RatFunc Fq] K) =
      (∑ ν : Fin n, ψ' ⟨aν ν, hB_R _ (haν_B ν)⟩ ⊗ₜ[RatFunc Fq]
        ψ' ⟨bν ν, hR_R ν β j⟩ : K ⊗[RatFunc Fq] K) := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    have h1 : φ₁ ⟨aν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ =
        ψ' ⟨aν ν, hB_R _ (haν_B ν)⟩ := by
      change ψV (Submodule.inclusion hVA_le ⟨aν ν, Submodule.subset_span ⟨ν, rfl⟩⟩) = _
      change ψ' ⟨aν ν, _⟩ = ψ' ⟨aν ν, _⟩
      exact congrArg ψ' (Subtype.ext rfl)
    have h2 : φ₂ ⟨bν ν, Submodule.subset_span ⟨ν, rfl⟩⟩ =
        ψ' ⟨bν ν, hR_R ν β j⟩ := by
      change ψV (Submodule.inclusion hVB_le ⟨bν ν, Submodule.subset_span ⟨ν, rfl⟩⟩) = _
      change ψ' ⟨bν ν, _⟩ = ψ' ⟨bν ν, _⟩
      exact congrArg ψ' (Subtype.ext rfl)
    rw [h1, h2]
  exact hne_img (himg_eq.trans himg0)

/-- **E17p-3. The arithmetic core** (truncation, the first pole, and specialization).
For the canonical `L₀, R₀` of `M = P + Q𝓔` (the ones of E17p-2, `L₀ = τ^a(I − MG)`,
`R₀ = (I − GM)τ^a` from a maximal invertible pivot block), the pair tensors of `(L₀ Q 𝓔, R₀)`
vanish. Route: (i) algebraic case (coefficients of
`P, Q` algebraic over `k`): truncate `𝓔` below `h₀ = fN`; `L₀, R₀, M₀` integral at degree-`N`
primes (R1 `exists_inverse_integralAt`); Schur identity (R2 `schur_identity`); pole replacement
`D_{N+a}^{-1} ≡ D_a^{-1} d_N^{q^a}` (R3 `pole_identity`); expansion (R4); this is the
hypothesis of `separation_normalized` (E13) after `x ↦ x^e`. (ii) general case: E16
`exists_specialization` keeps one nonzero tensor nonzero while preserving all pivot identities.
**Now an assembly:** E17p-2 `exists_canonical_LR` (with control) and E17q-spec
`pairVanishes_of_controlled`. -/
theorem exists_canonical_LR_pairVanishes_of_cofinalCount
    (hCofinal : Arithmetic.FrobeniusCountCofinalAll Fq) [Algebra (RatFunc Fq) K]
    [IsAlgClosed K] (hp : p = ringChar Fq) {s n : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly) :
    ∃ (L₀ : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R₀ : Matrix (Fin n) (Fin n) (SkewSeries K p)),
      L₀ * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0 ∧
      (P + Q * carlitzMatrix (Fq := Fq) K p n) * R₀ = 0 ∧
      (∀ L : Matrix (Fin s) (Fin s) (SkewSeries K p), L * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0 →
        ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries K p)), (fun α ν => tau ^ b * L α ν) = X * L₀) ∧
      (∀ R : Matrix (Fin n) (Fin n) (SkewSeries K p), (P + Q * carlitzMatrix (Fq := Fq) K p n) * R = 0 →
        ∃ (b : ℕ) (Z : Matrix (Fin n) (Fin n) (SkewSeries K p)), (fun ν β => R ν β * tau ^ b) = R₀ * Z) ∧
      PairVanishes (Fq := Fq) (L₀ * Q * carlitzMatrix (Fq := Fq) K p n) R₀ := by
  obtain ⟨L₀, R₀, h1, h2, h3, h4, hLc, hRc⟩ :=
    exists_canonical_LR (Fq := Fq) (P + Q * carlitzMatrix (Fq := Fq) K p n)
  exact ⟨L₀, R₀, h1, h2, h3, h4,
    pairVanishes_of_controlled_of_cofinalCount hCofinal hp P Q hP hQ L₀ R₀ h1 h2 hLc hRc⟩

/-- **E17p. Pair tensors vanish** (pair tensors, one rank, no derivatives, so `U = L Q 𝓔`). For
**any** `L, R` over `C⟦τ⟧` with `L M = 0` and `M R = 0`, writing `U = Σ τ^i Vᵢ` (so
`Vᵢ = Uᵢ^{p^{-i}}`), `Σ_ν V_{iαν} ⊗ R_{jνβ} = 0` in `C ⊗_k C`.

Assembly from E17p-1a–d and E17p-3: `τ^b L Q𝓔 = X L₀ Q𝓔` and `R τ^{b'} = R₀ Z`. Original route: **E17p-1 (transfer)**: every such `L` is `X L_can` and `R = R_can Z` over `D` for the
canonical `L_can, R_can` of E17a, and the pairing is `D`-bilinear (first factor `C`-linear after
root-twisting, second factor by right multiplication), so it suffices to treat `L_can, R_can`.
**E17p-2 (algebraic case)**: coefficients of `P, Q` algebraic over `k`: truncation at `h₀ = fN`,
integrality (R1), Schur (R2), pole replacement (R3), expansion (R4), then `separation_normalized`
(E13) after Frobenius normalization. **E17p-3 (specialization)**: reduce to E17p-2 with E16
`exists_specialization`. -/
theorem pairTensor_eq_zero_of_cofinalCount
    (hCofinal : Arithmetic.FrobeniusCountCofinalAll Fq) [Algebra (RatFunc Fq) K] [IsAlgClosed K]
    (hp : p = ringChar Fq) {s n : ℕ} (P Q : Matrix (Fin s) (Fin n) (SkewSeries K p))
    (hP : ∀ i j, (P i j).IsPoly) (hQ : ∀ i j, (Q i j).IsPoly)
    (L : Matrix (Fin s) (Fin s) (SkewSeries K p)) (R : Matrix (Fin n) (Fin n) (SkewSeries K p))
    (hL : L * (P + Q * carlitzMatrix (Fq := Fq) K p n) = 0)
    (hR : (P + Q * carlitzMatrix (Fq := Fq) K p n) * R = 0) (i j : ℕ) (α : Fin s) (β : Fin n) :
    (∑ ν, (iterateFrobeniusEquiv K p i).symm
        (((L * Q * carlitzMatrix (Fq := Fq) K p n) α ν).coeff i) ⊗ₜ[RatFunc Fq] (R ν β).coeff j :
      K ⊗[RatFunc Fq] K) = 0 := by
  obtain ⟨L₀, R₀, -, -, hLfac, hRfac, hpv⟩ :=
    exists_canonical_LR_pairVanishes_of_cofinalCount (Fq := Fq) hCofinal hp P Q hP hQ
  obtain ⟨b, X, hXb⟩ := hLfac L hL
  obtain ⟨b', Z, hZb⟩ := hRfac R hR
  set F := carlitzMatrix (Fq := Fq) K p n with hF
  have h1 : PairVanishes (Fq := Fq) (X * (L₀ * Q * F)) R₀ := hpv.mul_left X
  have h2 : (fun α ν => tau ^ b * (L * Q * F) α ν) = X * (L₀ * Q * F) := by
    have e1 : X * (L₀ * Q * F) = (X * L₀) * Q * F := by
      simp only [Matrix.mul_assoc]
    rw [e1, ← hXb]
    have e2 : (fun α ν => tau ^ b * L α ν) =
        Matrix.diagonal (fun _ : Fin s => (tau ^ b : SkewSeries K p)) * L := by
      funext α ν
      simp [Matrix.diagonal_mul]
    rw [e2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    funext α ν
    simp [Matrix.diagonal_mul]
  have h3 : PairVanishes (Fq := Fq) (L * Q * F) R₀ :=
    PairVanishes.of_tau_pow_mul b (by rw [h2]; exact h1)
  have h4 : PairVanishes (Fq := Fq) (L * Q * F) (R₀ * Z) := h3.mul_right Z
  have h5 : PairVanishes (Fq := Fq) (L * Q * F) R :=
    PairVanishes.of_mul_tau_pow b' (by rw [hZb]; exact h4)
  exact h5 i j α β

omit [Fact p.Prime] [CharP K p] in
/-- The coefficient of a left constant multiple is the corresponding coefficient multiple. -/
theorem coeff_const_mul_left (a : K) (B : SkewSeries K p) (j : ℕ) :
    (const (p := p) a * B).coeff j = a * B.coeff j := by
  rw [SkewSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij : ℕ × ℕ => (const (p := p) a).coeff ij.1 *
        B.coeff ij.2 ^ (p ^ ij.1))]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ j))]
  · simp [SkewSeries.const]
  · intro i hi hi0
    simp [SkewSeries.const, hi0]

/- **E17 assembly route.** Given `[P Q]` independent and `M = P + Q𝓔` dependent: E17a gives
`L, R`; E17a-2 gives `L Q ≠ 0`, hence `U = L Q 𝓔 ≠ 0` (`𝓔` is a unit: constant term 1); E17p
gives the pair tensors; E17d gives `c ∈ kⁿ ∖ 0` with `c R = 0`; E17a puts `c` in the row span. -/

/-- **L2.R6. Rank condition for Carlitz** (rank condition), from the cofinal Chebotarev
counts. -/
theorem carlitz_rankCondition_of_cofinalCount
    (hCofinal : Arithmetic.FrobeniusCountCofinalAll Fq) [Algebra (RatFunc Fq) K] [IsAlgClosed K]
    (hp : p = ringChar Fq) (n : ℕ) :
    RankCondition (carlitzMatrix (Fq := Fq) K p n) (kRows (Fq := Fq) K n) := by
  intro s P Q hP hQ hind hdep
  let F := carlitzMatrix (Fq := Fq) K p n
  let M := P + Q * F
  obtain ⟨L, R, hL0, hLM, hMR, hrow⟩ := exists_LR M hdep
  have hL : L * (P + Q * F) = 0 := by simpa [M] using hLM
  have hLQ : L * Q ≠ 0 := mul_Q_ne_zero P Q F hind L hL0 hL
  have hUseries : ∃ α : Fin s, ∃ ν : Fin n, (L * Q * F) α ν ≠ 0 := by
    obtain ⟨α, ν, hα⟩ : ∃ α : Fin s, ∃ ν : Fin n, (L * Q) α ν ≠ 0 := by
      by_contra h
      apply hLQ
      apply Matrix.ext
      intro α ν
      exact not_ne_iff.mp ((not_exists.mp (not_exists.mp h α)) ν)
    have hcoeff0 : (carlitzOp (Fq := Fq) K p).coeff 0 ≠ 0 := by
      have hx : ∃ a : ℕ, 1 = Fintype.card Fq ^ a := ⟨0, by simp⟩
      have hfind : Nat.find hx = 0 := by
        have := Nat.find_min' hx (m := 0) ((pow_zero (Fintype.card Fq)).symm)
        omega
      simp [carlitzOp, expCoeff, hx, hfind, Dk, Carlitz.D_zero]
    have hop : carlitzOp (Fq := Fq) K p ≠ 0 := by
      intro hz
      have := congrArg (fun x : SkewSeries K p => x.coeff 0) hz
      exact hcoeff0 this
    let D : Matrix (Fin n) (Fin n) (SkewSeries K p) :=
      Matrix.diagonal (fun _ => carlitzOp (Fq := Fq) K p)
    have hentry : ((L * Q) * D) α ν ≠ 0 := by
      rw [Matrix.mul_diagonal]
      exact mul_ne_zero hα hop
    refine ⟨α, ν, ?_⟩
    simpa [F, D, carlitzMatrix] using hentry
  obtain ⟨α, ν, hUseries⟩ := hUseries
  have hUcoeff : ∃ i : ℕ, ((L * Q * F) α ν).coeff i ≠ 0 := by
    by_contra h
    apply hUseries
    ext i
    exact not_ne_iff.mp (not_exists.mp h i)
  obtain ⟨i, hi⟩ := hUcoeff
  have hU : ∃ i : ℕ, ∃ α : Fin s, ∃ ν : Fin n,
      (iterateFrobeniusEquiv K p i).symm (((L * Q * F) α ν).coeff i) ≠ 0 := by
    refine ⟨i, α, ν, ?_⟩
    intro hz
    apply hi
    have hzero := congrArg (iterateFrobeniusEquiv K p i) hz
    simpa using hzero
  have hpair : ∀ i j α β,
      (∑ ν, (iterateFrobeniusEquiv K p i).symm
        (((L * Q * F) α ν).coeff i) ⊗ₜ[RatFunc Fq] (R ν β).coeff j :
        K ⊗[RatFunc Fq] K) = 0 := by
    intro i j α β
    exact pairTensor_eq_zero_of_cofinalCount hCofinal hp P Q hP hQ L R hL
      (by simpa [M] using hMR) i j α β
  obtain ⟨c, hc0, hcoeff⟩ :=
    exists_kRow_of_tensor
      (U := fun i α ν => (iterateFrobeniusEquiv K p i).symm
        (((L * Q * F) α ν).coeff i))
      (R := fun j ν β => (R ν β).coeff j) hU hpair
  let cK : Fin n → K := fun ν => algebraMap (RatFunc Fq) K (c ν)
  have hkillSeries : ∀ β, ∑ ν, const (p := p) (cK ν) * R ν β = 0 := by
    intro β
    ext j
    let ev : SkewSeries K p →+ K :=
      { toFun := fun a : SkewSeries K p => a.coeff j
        map_zero' := rfl
        map_add' := by intros; rfl }
    have heval : (∑ ν, const (p := p) (cK ν) * R ν β).coeff j =
        ∑ ν, (const (p := p) (cK ν) * R ν β).coeff j := by
      change ev (∑ ν, const (p := p) (cK ν) * R ν β) = _
      rw [map_sum]
      rfl
    rw [heval]
    simpa [cK, coeff_const_mul_left] using hcoeff j β
  have hrowSpan := hrow cK hkillSeries
  have hcK0 : cK ≠ 0 := by
    intro hc
    apply hc0
    ext ν
    apply (algebraMap (RatFunc Fq) K).injective
    simpa [cK] using congrFun hc ν
  refine ⟨cK, ⟨hcK0, ?_⟩, ?_⟩
  intro ν
  · exact ⟨c ν, rfl⟩
  · simpa [M, F] using hrowSpan

end CarlitzAxSchanuel
