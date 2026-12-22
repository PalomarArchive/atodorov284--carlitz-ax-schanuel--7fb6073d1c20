module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairVanishes

@[expose] public section

set_option warningAsError false

/-!
# Transfer of pair-tensor vanishing along canonical annihilator factorizations

Given kernel factorizations `τ^b L = X L₀` and `R τ^b' = R₀ Z`, pair-tensor vanishing over
`kBlock C r` for `(L₀ A, R₀)` implies pair-tensor vanishing for `(L A, R)`.
-/

namespace CarlitzAxSchanuel

open SkewSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] {p r : ℕ} [Fact p.Prime] [CharP C p] [PerfectRing C p]
  [Algebra (RatFunc Fq) C]

/-- **Generic transfer.** Pair-tensor vanishing over `kBlock C r` transfers from
`(L₀ A, R₀)` to `(L A, R)` along the factorizations `τ^b L = X L₀`, `R τ^b' = R₀ Z`. -/
theorem pairVanishesSubfield_transfer
    {s n n' : ℕ}
    (A : Matrix (Fin s) (Fin n) (SkewSeries C p))
    (L L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R R₀ : Matrix (Fin n) (Fin n') (SkewSeries C p))
    (hLfac : ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
      (fun α ν => tau ^ b * L α ν) = X * L₀)
    (hRfac : ∃ (b' : ℕ) (Z : Matrix (Fin n') (Fin n') (SkewSeries C p)),
      (fun ν β => R ν β * tau ^ b') = R₀ * Z)
    (hpv : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) (L₀ * A) R₀) :
    PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) (L * A) R := by
  obtain ⟨b, X, hXb⟩ := hLfac
  obtain ⟨b', Z, hZb⟩ := hRfac
  have h1 : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (X * (L₀ * A)) R₀ := hpv.mul_left X
  have h2 : (fun α ν => tau ^ b * ((L * A) α ν)) = X * (L₀ * A) := by
    have e1 : X * (L₀ * A) = (X * L₀) * A := by rw [← Matrix.mul_assoc]
    rw [e1, ← hXb]
    have e2 : (fun α ν => tau ^ b * L α ν) =
        Matrix.diagonal (fun _ : Fin s => (tau ^ b : SkewSeries C p)) * L := by
      funext α ν
      simp [Matrix.diagonal_mul]
    rw [e2, Matrix.mul_assoc]
    funext α ν
    simp [Matrix.diagonal_mul]
  have h3 : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (L * A) R₀ :=
    PairVanishesSubfield.of_tau_pow_mul (Fq := Fq) (C := C) (p := p) (r := r) b
      (by rw [h2]; exact h1)
  have h4 : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (L * A) (R₀ * Z) := h3.mul_right Z
  exact PairVanishesSubfield.of_mul_tau_pow (Fq := Fq) (C := C) (p := p) (r := r) b'
    (by rw [hZb]; exact h4)

/-- Pair-tensor vanishing for the block operator transfers from the canonical
annihilators `(L₀, R₀)` to arbitrary kernel matrices `(L, R)` with the same factorizations. -/
theorem pairVanishes_block_general
    (B : Blocks) (r : ℕ) {s : ℕ}
    (Q : Matrix (Fin s) (Fin B.totalOutputs) (SkewSeries C p))
    (L L₀ : Matrix (Fin s) (Fin s) (SkewSeries C p))
    (R R₀ : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p))
    (hLfac : ∃ (b : ℕ) (X : Matrix (Fin s) (Fin s) (SkewSeries C p)),
      (fun α ν => tau ^ b * L α ν) = X * L₀)
    (hRfac : ∃ (b' : ℕ) (Z : Matrix (Fin B.totalInputs) (Fin B.totalInputs) (SkewSeries C p)),
      (fun ν β => R ν β * tau ^ b') = R₀ * Z)
    (hpv : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (L₀ * Q * blockOp (Fq := Fq) B C p) R₀) :
    PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (L * Q * blockOp (Fq := Fq) B C p) R := by
  have hA : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (L₀ * (Q * blockOp (Fq := Fq) B C p)) R₀ := by
    simpa only [Matrix.mul_assoc] using hpv
  have h := pairVanishesSubfield_transfer (Fq := Fq) (C := C) (p := p) (r := r)
    (A := Q * blockOp (Fq := Fq) B C p) L L₀ R R₀ hLfac hRfac hA
  simpa only [Matrix.mul_assoc] using h

end CarlitzAxSchanuel
