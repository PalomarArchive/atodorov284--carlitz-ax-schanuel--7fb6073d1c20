module

public import CarlitzAxSchanuel.MixedRank.Operator

@[expose] public section

set_option warningAsError false

/-!
# Pair-tensor vanishing over a rank block subfield

The pair-tensor property is stable under left and right matrix multiplication, and removing
the corresponding powers of the skew variable preserves it. These are the block versions of
the `PairVanishes` transfer lemmas, with base field `kBlock C r`.
-/

namespace CarlitzAxSchanuel


open SkewSeries TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] {p r : ℕ} [Fact p.Prime] [CharP C p]
  [PerfectRing C p] [Algebra (RatFunc Fq) C]

/-- Pair-tensor vanishing over an arbitrary coefficient subfield `k`. -/
def PairVanishesOver (k : Type*) [Field k] [Algebra k C]
    {s n n' : ℕ} (U : Matrix (Fin s) (Fin n) (SkewSeries C p))
    (R : Matrix (Fin n) (Fin n') (SkewSeries C p)) : Prop :=
  ∀ (i j : ℕ) (α : Fin s) (β : Fin n'),
    (∑ ν, (iterateFrobeniusEquiv C p i).symm ((U α ν).coeff i) ⊗ₜ[k]
      (R ν β).coeff j : C ⊗[k] C) = 0

/-- Pair-tensor vanishing with base field the rank block `kBlock C r`. -/
def PairVanishesSubfield {s n n' : ℕ}
    (U : Matrix (Fin s) (Fin n) (SkewSeries C p))
    (R : Matrix (Fin n) (Fin n') (SkewSeries C p)) : Prop := by
  let k := kBlock (Fq := Fq) C r
  letI : Algebra k C := Subfield.toAlgebra k
  exact PairVanishesOver (C := C) (p := p) k U R

/-- Pair-tensor vanishing over a coefficient subfield is preserved by left multiplication. -/
theorem PairVanishesOver.mul_left {k : Type*} [Field k] [Algebra k C]
    {a s n n' : ℕ} {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)}
    (h : PairVanishesOver (C := C) (p := p) k U R)
    (X : Matrix (Fin a) (Fin s) (SkewSeries C p)) :
    PairVanishesOver (C := C) (p := p) k (X * U) R := by
  intro i j α β
  have key : ∀ (a b : ℕ) (hab : a + b = i) (u : C),
      (iterateFrobeniusEquiv C p i).symm (u ^ (p ^ a)) =
        (iterateFrobeniusEquiv C p b).symm u := by
    intro a b hab u
    subst hab
    apply (iterateFrobeniusEquiv C p (a + b)).injective
    rw [(iterateFrobeniusEquiv C p (a + b)).apply_symm_apply]
    have e1 : ∀ y : C, (iterateFrobeniusEquiv C p (a + b)) y =
        ((iterateFrobeniusEquiv C p b) y) ^ (p ^ a) := fun y => by
      simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_add, pow_mul]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, (iterateFrobeniusEquiv C p b).apply_symm_apply]
  let cH : SkewSeries C p →+ C := ⟨⟨fun x => x.coeff i, rfl⟩, fun _ _ => rfl⟩
  have hcoeff : ∀ ν, ((X * U) α ν).coeff i = ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i,
      (X α σ).coeff a.1 * ((U σ ν).coeff a.2) ^ (p ^ a.1) := by
    intro ν
    rw [Matrix.mul_apply]
    have := map_sum cH (fun σ => X α σ * U σ ν) Finset.univ
    simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    exact Finset.sum_congr rfl fun σ _ => coeff_mul _ _ _
  have step : ∀ ν, ((iterateFrobeniusEquiv C p i).symm (((X * U) α ν).coeff i)) ⊗ₜ[k]
        (R ν β).coeff j =
      ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i,
        (((iterateFrobeniusEquiv C p i).symm ((X α σ).coeff a.1)) ⊗ₜ[k] (1 : C)) *
          ((iterateFrobeniusEquiv C p a.2).symm ((U σ ν).coeff a.2) ⊗ₜ[k]
            (R ν β).coeff j) := by
    intro ν
    rw [hcoeff, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hab : a.1 + a.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    rw [map_mul, key a.1 a.2 hab]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  calc (∑ ν, ((iterateFrobeniusEquiv C p i).symm (((X * U) α ν).coeff i)) ⊗ₜ[k]
        (R ν β).coeff j : C ⊗[k] C)
      = ∑ ν, ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i,
        (((iterateFrobeniusEquiv C p i).symm ((X α σ).coeff a.1)) ⊗ₜ[k] (1 : C)) *
          ((iterateFrobeniusEquiv C p a.2).symm ((U σ ν).coeff a.2) ⊗ₜ[k]
            (R ν β).coeff j) := Finset.sum_congr rfl fun ν _ => step ν
    _ = ∑ σ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i,
        (((iterateFrobeniusEquiv C p i).symm ((X α σ).coeff a.1)) ⊗ₜ[k] (1 : C)) *
          (∑ ν, (iterateFrobeniusEquiv C p a.2).symm ((U σ ν).coeff a.2) ⊗ₜ[k]
            (R ν β).coeff j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun a _ => ?_
        rw [h a.2 j σ β, mul_zero]

/-- Pair-tensor vanishing over a coefficient subfield is preserved by right multiplication. -/
theorem PairVanishesOver.mul_right {k : Type*} [Field k] [Algebra k C]
    {s n n' n'' : ℕ} {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)}
    (h : PairVanishesOver (C := C) (p := p) k U R)
    (Z : Matrix (Fin n') (Fin n'') (SkewSeries C p)) :
    PairVanishesOver (C := C) (p := p) k U (R * Z) := by
  intro i j α γ
  set x : Fin n → C := fun ν => (iterateFrobeniusEquiv C p i).symm ((U α ν).coeff i) with hx
  have hcoeff : ∀ ν, ((R * Z) ν γ).coeff j = ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
      (R ν μ).coeff a.1 * ((Z μ γ).coeff a.2) ^ (p ^ a.1) := by
    intro ν
    rw [Matrix.mul_apply]
    let cH : SkewSeries C p →+ C := ⟨⟨fun y => y.coeff j, rfl⟩, fun _ _ => rfl⟩
    have := map_sum cH (fun μ => R ν μ * Z μ γ) Finset.univ
    simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    exact Finset.sum_congr rfl fun μ _ => coeff_mul _ _ _
  have step : ∀ ν, x ν ⊗ₜ[k] ((R * Z) ν γ).coeff j =
      ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (x ν ⊗ₜ[k] (R ν μ).coeff a.1) *
          ((1 : C) ⊗ₜ[k] ((Z μ γ).coeff a.2) ^ (p ^ a.1)) := by
    intro ν
    rw [hcoeff, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  calc (∑ ν, x ν ⊗ₜ[k] ((R * Z) ν γ).coeff j : C ⊗[k] C)
      = ∑ ν, ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (x ν ⊗ₜ[k] (R ν μ).coeff a.1) *
          ((1 : C) ⊗ₜ[k] ((Z μ γ).coeff a.2) ^ (p ^ a.1)) :=
        Finset.sum_congr rfl fun ν _ => step ν
    _ = ∑ μ, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
        (∑ ν, x ν ⊗ₜ[k] (R ν μ).coeff a.1) *
          ((1 : C) ⊗ₜ[k] ((Z μ γ).coeff a.2) ^ (p ^ a.1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
    _ = 0 := by
        refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun a _ => ?_
        rw [h i a.1 α μ, zero_mul]

/-- Removing a left factor `τ^a` preserves pair-tensor vanishing over a coefficient subfield. -/
theorem PairVanishesOver.of_tau_pow_mul {k : Type*} [Field k] [Algebra k C]
    {s n n' : ℕ} {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)} (a : ℕ)
    (h : PairVanishesOver (C := C) (p := p) k (fun α ν => tau ^ a * U α ν) R) :
    PairVanishesOver (C := C) (p := p) k U R := by
  intro i j α β
  have key : ∀ (x : C), (iterateFrobeniusEquiv C p (i + a)).symm (x ^ (p ^ a)) =
      (iterateFrobeniusEquiv C p i).symm x := by
    intro x
    apply (iterateFrobeniusEquiv C p (i + a)).injective
    rw [(iterateFrobeniusEquiv C p (i + a)).apply_symm_apply]
    have h1 : (iterateFrobeniusEquiv C p (i + a)) ((iterateFrobeniusEquiv C p i).symm x) =
        x ^ (p ^ a) := by
      have e1 : ∀ y : C, (iterateFrobeniusEquiv C p (i + a)) y =
          ((iterateFrobeniusEquiv C p i) y) ^ (p ^ a) := fun y => by
        simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_add, pow_mul]
      rw [e1, (iterateFrobeniusEquiv C p i).apply_symm_apply]
    exact h1.symm
  have hc : ∀ ν, ((tau ^ a * U α ν : SkewSeries C p)).coeff (i + a) =
      (U α ν).coeff i ^ (p ^ a) := by
    intro ν
    rw [tau_pow_mul]
    exact (coeff_mul_tau_pow _ a i).1
  have := h (i + a) j α β
  simpa only [hc, key] using this

/-- Removing a right factor `τ^a` preserves pair-tensor vanishing over a coefficient subfield. -/
theorem PairVanishesOver.of_mul_tau_pow {k : Type*} [Field k] [Algebra k C]
    {s n n' : ℕ} {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)} (a : ℕ)
    (h : PairVanishesOver (C := C) (p := p) k U (fun ν β => R ν β * tau ^ a)) :
    PairVanishesOver (C := C) (p := p) k U R := by
  intro i j α β
  have := h i (j + a) α β
  simpa only [fun ν => (coeff_mul_tau_pow (R ν β) a j).1] using this

/-- Transfer left multiplication for `PairVanishesSubfield` over `kBlock C r`. -/
theorem PairVanishesSubfield.mul_left {a s n n' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)}
    (h : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) U R)
    (X : Matrix (Fin a) (Fin s) (SkewSeries C p)) :
    PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) (X * U) R := by
  let k := kBlock (Fq := Fq) C r
  letI : Algebra k C := Subfield.toAlgebra k
  change PairVanishesOver (C := C) (p := p) k U R at h
  change PairVanishesOver (C := C) (p := p) k (X * U) R
  exact PairVanishesOver.mul_left h X

/-- Transfer right multiplication for `PairVanishesSubfield` over `kBlock C r`. -/
theorem PairVanishesSubfield.mul_right {s n n' n'' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)}
    (h : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) U R)
    (Z : Matrix (Fin n') (Fin n'') (SkewSeries C p)) :
    PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) U (R * Z) := by
  let k := kBlock (Fq := Fq) C r
  letI : Algebra k C := Subfield.toAlgebra k
  change PairVanishesOver (C := C) (p := p) k U R at h
  change PairVanishesOver (C := C) (p := p) k U (R * Z)
  exact PairVanishesOver.mul_right h Z

/-- Remove a left `τ^a` factor from `PairVanishesSubfield` over `kBlock C r`. -/
theorem PairVanishesSubfield.of_tau_pow_mul {s n n' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)} (a : ℕ)
    (h : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      (fun α ν => tau ^ a * U α ν) R) :
    PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) U R := by
  let k := kBlock (Fq := Fq) C r
  letI : Algebra k C := Subfield.toAlgebra k
  change PairVanishesOver (C := C) (p := p) k (fun α ν => tau ^ a * U α ν) R at h
  change PairVanishesOver (C := C) (p := p) k U R
  exact PairVanishesOver.of_tau_pow_mul a h

/-- Remove a right `τ^a` factor from `PairVanishesSubfield` over `kBlock C r`. -/
theorem PairVanishesSubfield.of_mul_tau_pow {s n n' : ℕ}
    {U : Matrix (Fin s) (Fin n) (SkewSeries C p)}
    {R : Matrix (Fin n) (Fin n') (SkewSeries C p)} (a : ℕ)
    (h : PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r)
      U (fun ν β => R ν β * tau ^ a)) :
    PairVanishesSubfield (Fq := Fq) (C := C) (p := p) (r := r) U R := by
  let k := kBlock (Fq := Fq) C r
  letI : Algebra k C := Subfield.toAlgebra k
  change PairVanishesOver (C := C) (p := p) k U (fun ν β => R ν β * tau ^ a) at h
  change PairVanishesOver (C := C) (p := p) k U R
  exact PairVanishesOver.of_mul_tau_pow a h

end CarlitzAxSchanuel
