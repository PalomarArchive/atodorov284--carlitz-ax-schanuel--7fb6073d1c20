module

public import Mathlib

@[expose] public section

set_option warningAsError false

/-!
# Specialization to algebraic coefficients

Specialization from a finitely generated domain over `k = 𝔽_q(θ)` to algebraic coefficients.
-/

namespace CarlitzAxSchanuel.Specialization

/-- L2.R5a. Powers `γ^e`, `e < D`, of an algebraic element of degree `≥ D` are linearly
independent. -/
theorem linearIndependent_pow_of_le_natDegree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (γ : L) (hγ : IsIntegral K γ) (D : ℕ) (hD : D ≤ (minpoly K γ).natDegree) :
    LinearIndependent K (fun e : Fin D => γ ^ (e : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  let P : Polynomial K := ∑ e : Fin D, Polynomial.monomial (e : ℕ) (g e)
  have hP : Polynomial.aeval γ P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    simpa [Algebra.smul_def] using hsum
  have hPzero : P = 0 := by
    by_contra hPne
    have hDpos : 0 < D := by
      by_contra hnot
      have hD0 : D = 0 := Nat.eq_zero_of_not_pos hnot
      exact hPne (by simp [P, hD0])
    have hle := minpoly.degree_le_of_ne_zero K γ hPne hP
    have hdegP : P.natDegree < D := by
      unfold P
      have hsum_deg : (∑ e : Fin D, Polynomial.monomial (e : ℕ) (g e)).natDegree ≤
          D - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro e _
        exact (Polynomial.natDegree_monomial_le _).trans (by omega)
      omega
    have hmin : (minpoly K γ).degree = ((minpoly K γ).natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree (minpoly.ne_zero hγ)
    have hPdeg : P.degree = (P.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hPne
    have hlt : (P.natDegree : WithBot ℕ) < ((minpoly K γ).natDegree : WithBot ℕ) := by
      exact_mod_cast lt_of_lt_of_le hdegP hD
    rw [hPdeg, hmin] at hle
    exact not_lt_of_ge hle hlt
  intro e
  have hcoeff := congrArg (fun q : Polynomial K => q.coeff (e : ℕ)) hPzero
  simp only [Polynomial.coeff_zero] at hcoeff
  have hcoeff' : (∑ b : Fin D, (Polynomial.monomial (b : ℕ) (g b)).coeff (e : ℕ)) = 0 := by
    simpa [P] using hcoeff
  have hsingle : (∑ b : Fin D, (Polynomial.monomial (b : ℕ) (g b)).coeff (e : ℕ)) = g e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hbe
      have hbe' : (b : ℕ) ≠ (e : ℕ) := fun h => hbe (Fin.ext h)
      simp [Polynomial.coeff_monomial, hbe']
    · intro hnot
      exact absurd (Finset.mem_univ e) hnot
  rw [hsingle] at hcoeff'
  exact hcoeff'

/-- L2.R5b. A nonzero finite-dimensional algebra over an algebraically closed field has a
point. -/
theorem nonempty_algHom_of_finite {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Nontrivial A] [Module.Finite K A] : Nonempty (A →ₐ[K] K) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  haveI : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hsurj : Function.Surjective (Ideal.Quotient.mkₐ K m) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, rfl⟩
  have hfin : Module.Finite K (A ⧸ m) := by
    have hlin : Module.Finite K (A ⧸ m) :=
      Module.Finite.of_surjective (σ := RingHom.id K)
        (Ideal.Quotient.mkₐ K m).toLinearMap hsurj
    exact hlin
  have hint : Algebra.IsIntegral K (A ⧸ m) := Algebra.IsIntegral.of_finite K (A ⧸ m)
  have hbij : Function.Bijective (algebraMap K (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A ⧸ m)
  let e : K ≃ₐ[K] (A ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m)) hbij
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)⟩

/-- Base-`E` encoding of a vector of `n` digits, with the first coordinate as the least
significant digit. -/
def radixCode (E n : ℕ) (μ : Fin n → Fin E) : ℕ :=
  ∑ i : Fin n, (μ i : ℕ) * E ^ (i : ℕ)

/-- The digit encoding separates its low digit from the remaining digits. -/
lemma radixCode_succ (E n : ℕ) (μ : Fin (n + 1) → Fin E) :
    radixCode E (n + 1) μ = (μ 0 : ℕ) + E * radixCode E n (fun i => μ i.succ) := by
  classical
  simp [radixCode, Fin.sum_univ_succ, pow_succ, Fin.val_succ, ← Finset.mul_sum,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- A fixed-length vector of base-`E` digits encodes a number below `E^n`. -/
lemma radixCode_lt (E n : ℕ) (hE : 2 ≤ E) (μ : Fin n → Fin E) :
    radixCode E n μ < E ^ n := by
  induction n with
  | zero => simp [radixCode]
  | succ n ih =>
      rw [radixCode_succ]
      have htail := ih (fun i => μ i.succ)
      have hsmall : (μ 0 : ℕ) + E * radixCode E n (fun i => μ i.succ) <
          E * (radixCode E n (fun i => μ i.succ) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        simpa [Nat.add_comm] using
          (Nat.add_lt_add_left (Fin.isLt (μ 0)) (E * radixCode E n (fun i => μ i.succ)))
      calc
        (μ 0 : ℕ) + E * radixCode E n (fun i => μ i.succ)
            < E * (radixCode E n (fun i => μ i.succ) + 1) := hsmall
        _ ≤ E * E ^ n := Nat.mul_le_mul_left E (Nat.succ_le_of_lt htail)
        _ = E ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

/-- Fixed-length base-`E` digits are uniquely determined by their encoded number. -/
lemma radixCode_injective (E n : ℕ) (hE : 2 ≤ E) :
    Function.Injective (radixCode E n) := by
  induction n with
  | zero =>
      intro μ ν _
      exact Subsingleton.elim _ _
  | succ n ih =>
      intro μ ν h
      rw [radixCode_succ, radixCode_succ] at h
      have hlow : (μ 0 : ℕ) = (ν 0 : ℕ) := by
        have hm := congrArg (fun x : ℕ => x % E) h
        simpa [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (Fin.isLt (μ 0)),
          Nat.mod_eq_of_lt (Fin.isLt (ν 0))] using hm
      have hmul : E * radixCode E n (fun i => μ i.succ) =
          E * radixCode E n (fun i => ν i.succ) := by omega
      have htailCode : radixCode E n (fun i => μ i.succ) =
          radixCode E n (fun i => ν i.succ) :=
        Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have htail := ih htailCode
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Fin.ext hlow
      · exact congrFun htail j

/-- L2.R5c-1. **Monomials at a point of large degree are independent.** If `γ` is algebraic over `K`
of degree `≥ E^{n+1}`, then the monomials `∏ᵢ (γ^{E^{i+1}})^{μᵢ}` with `μᵢ < E` are `K`-linearly
independent: they are distinct powers `γ^{Σ μᵢ E^{i+1}}` with exponents `< E^{n+1}`, by
uniqueness of base-`E` digits and R5a. -/
theorem linearIndependent_monomials_at_point {K L : Type*} [Field K] [Field L] [Algebra K L]
    (γ : L) (hγ : IsIntegral K γ) (E n : ℕ) (hE : 2 ≤ E)
    (hdeg : E ^ (n + 1) ≤ (minpoly K γ).natDegree) :
    LinearIndependent K (fun μ : Fin n → Fin E =>
      ∏ i : Fin n, (γ ^ (E ^ ((i : ℕ) + 1))) ^ ((μ i : ℕ))) := by
  classical
  let D := E ^ (n + 1)
  let idx : (Fin n → Fin E) → Fin D := fun μ =>
    ⟨E * radixCode E n μ, by
      have hcode := radixCode_lt E n hE μ
      dsimp [D]
      calc
        E * radixCode E n μ < E * E ^ n := Nat.mul_lt_mul_of_pos_left hcode (by omega)
        _ = E ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]⟩
  have hinj : Function.Injective idx := by
    intro μ ν h
    apply radixCode_injective E n hE
    have hval := congrArg (fun x : Fin D => (x : ℕ)) h
    dsimp [idx] at hval
    exact Nat.eq_of_mul_eq_mul_left (by omega) hval
  have hpow := linearIndependent_pow_of_le_natDegree γ hγ D (by simpa [D] using hdeg)
  have hli := hpow.comp idx hinj
  convert hli using 1
  ext μ
  change (∏ i : Fin n, (γ ^ (E ^ ((i : ℕ) + 1))) ^ ((μ i : ℕ))) =
    γ ^ (E * radixCode E n μ)
  calc
    (∏ i : Fin n, (γ ^ (E ^ ((i : ℕ) + 1))) ^ ((μ i : ℕ))) =
        ∏ i : Fin n, γ ^ (E ^ ((i : ℕ) + 1) * (μ i : ℕ)) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [pow_mul]
    _ = γ ^ (∑ i : Fin n, E ^ ((i : ℕ) + 1) * (μ i : ℕ)) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = γ ^ (E * radixCode E n μ) := by
          congr 1
          simp [radixCode, pow_succ, ← Finset.mul_sum, Nat.mul_assoc,
            Nat.mul_left_comm, Nat.mul_comm]

/-- E15b. **Nonzero integral elements divide nonzero base elements.** If `x ≠ 0` in a domain `B` is
integral over `A`, then `algebraMap A B n = x * y` for some `n ≠ 0` in `A` and some `y ∈ B`.
Proof: take a monic `P` with `P(x) = 0`, write `P = X^m · Q` with `Q(0) ≠ 0`; then `Q(x) = 0`, so
`Q(0) = −x · (Q.divX)(x)`. -/
theorem exists_algebraMap_eq_mul_of_isIntegral {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] {x : B} (hx : IsIntegral A x) (hx0 : x ≠ 0) :
    ∃ n : A, n ≠ 0 ∧ ∃ y : B, algebraMap A B n = x * y := by
  classical
  haveI : Nontrivial A := (algebraMap A B).domain_nontrivial
  obtain ⟨P, hPm, hPx⟩ := hx
  have hP0 : P ≠ 0 := hPm.ne_zero
  obtain ⟨Q, hPQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  simp only [map_zero, sub_zero] at hPQ hndvd
  have hQ0 : Q.coeff 0 ≠ 0 := fun h => hndvd (Polynomial.X_dvd_iff.mpr h)
  have hQx : Polynomial.eval₂ (algebraMap A B) x Q = 0 := by
    have h1 := hPx
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hx0)
  refine ⟨Q.coeff 0, hQ0, -Polynomial.eval₂ (algebraMap A B) x Q.divX, ?_⟩
  have h2 := congrArg (Polynomial.eval₂ (algebraMap A B) x) (Polynomial.divX_mul_X_add Q)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, hQx] at h2
  linear_combination h2

/-- **E15e. Degree of an evaluation.** Evaluating the outer variables of `Φ ∈ k[X][c]` at constants
`c₀ ∈ k^r` does not raise the `X_j`-degree beyond the maximum over the coefficients. -/
theorem degreeOf_eval_C_le {k : Type*} [Field k] {r s : ℕ}
    (Φ : MvPolynomial (Fin r) (MvPolynomial (Fin s) k)) (c₀ : Fin r → k) (j : Fin s) :
    (MvPolynomial.eval (fun i => MvPolynomial.C (c₀ i)) Φ).degreeOf j ≤
      Φ.support.sup (fun m => (Φ.coeff m).degreeOf j) := by
  classical
  rw [MvPolynomial.eval_eq]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
  refine Finset.sup_le fun m hm => ?_
  have : (Φ.coeff m * ∏ i ∈ m.support, MvPolynomial.C (c₀ i) ^ m i) =
      MvPolynomial.C (∏ i ∈ m.support, c₀ i ^ m i) * Φ.coeff m := by
    rw [map_prod]; simp only [map_pow]; ring
  rw [this]
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (Finset.le_sup (f := fun m => (Φ.coeff m).degreeOf j) hm)


open Polynomial in
/-- Helper for E15: the determinant trick. For a finite `A = k[X]`-algebra `B` (domain), every nonzero
`ξ = Σ cᵢ wᵢ` has a nonzero `A`-multiple `g Nc = ξ y`, with `Nc` the evaluation at `c` of a fixed
coefficient of the characteristic polynomial of a generic matrix (degree bounded uniformly). -/
theorem norm_bound_gen {k : Type*} [Field k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
    {r s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] B) (hfin : g.Finite) (w : Fin r → B) :
    ∃ M : ℕ, ∀ c : Fin r → k, (∑ i, c i • w i) ≠ 0 → ∃ Nc : MvPolynomial (Fin s) k, Nc ≠ 0 ∧
      (∀ j, Nc.degreeOf j ≤ M) ∧ ∃ y : B, g Nc = (∑ i, c i • w i) * y := by
  classical
  set A := MvPolynomial (Fin s) k with hA
  letI algAB : Algebra A B := g.toRingHom.toAlgebra
  haveI : Module.Finite A B := hfin
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' A B
  let b : Fin m → B := fun j => f (fun l => if j = l then 1 else 0)
  have hspan : ∀ x : B, ∃ u : Fin m → A, x = ∑ l, g (u l) * b l := by
    intro x
    obtain ⟨v, rfl⟩ := hf x
    refine ⟨v, ?_⟩
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Algebra.smul_def]
    rfl
  choose W hW using fun i j => hspan (w i * b j)
  obtain ⟨e, he⟩ := hspan 1
  let Y : Matrix (Fin m) (Fin m) (MvPolynomial (Fin r) A) := fun j l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (W i j l)
  let Φ := Y.charpoly
  let M : ℕ := (Finset.range (m + 1)).sup fun j => Finset.univ.sup fun q : Fin s =>
    (Φ.coeff j).support.sup fun mon => ((Φ.coeff j).coeff mon).degreeOf q
  refine ⟨M, fun c hc => ?_⟩
  set ξ : B := ∑ i, c i • w i with hξ
  let ev : MvPolynomial (Fin r) A →+* A := MvPolynomial.eval (fun i => MvPolynomial.C (c i))
  let X0 : Matrix (Fin m) (Fin m) A := Y.map ev
  have hX0 : ∀ j l, X0 j l = ∑ i, MvPolynomial.C (c i) * W i j l := by
    intro j l
    show ev (∑ i, MvPolynomial.X i * MvPolynomial.C (W i j l)) = _
    simp [map_sum, map_mul, ev, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hgC : ∀ x : k, g (MvPolynomial.C x) = algebraMap k B x := fun x => by
    rw [← MvPolynomial.algebraMap_eq]; exact g.commutes x
  have hrel : ∀ j, ξ * b j = ∑ l, g (X0 j l) * b l := by
    intro j
    simp only [hX0, hξ, Finset.sum_mul, map_sum, map_mul, hgC, Algebra.smul_def]
    calc ∑ i, algebraMap k B (c i) * w i * b j
        = ∑ i, algebraMap k B (c i) * ∑ l, g (W i j l) * b l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, hW i j]
      _ = ∑ l, ∑ i, algebraMap k B (c i) * g (W i j l) * b l := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
          ring
  have hdet : (Matrix.scalar (Fin m) ξ - X0.map g).det = 0 := by
    set N := Matrix.scalar (Fin m) ξ - X0.map g with hN
    have hNb : N.mulVec b = 0 := by
      funext j
      have h1 : (N.mulVec b) j = ξ * b j - ∑ l, g (X0 j l) * b l := by
        simp only [Matrix.mulVec, dotProduct, hN, Matrix.sub_apply, Matrix.map_apply, sub_mul,
          Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [Matrix.scalar_apply]
        · intro l _ hl
          simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, hrel j, sub_self]; rfl
    have h2 : N.det • b = 0 := by
      have := congrArg N.adjugate.mulVec hNb
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at this
      simpa [Matrix.smul_mulVec] using this
    calc N.det = N.det * 1 := (mul_one _).symm
      _ = N.det * ∑ l, g (e l) * b l := by rw [← he]
      _ = ∑ l, g (e l) * (N.det * b l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          have := congrFun h2 l
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          rw [this, mul_zero]
  let PA : A[X] := X0.charpoly
  have hPA : (aeval ξ) PA = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have : PA.map (algebraMap A B) = (X0.map g).charpoly := (Matrix.charpoly_map X0 g.toRingHom).symm
    rw [this, Matrix.eval_charpoly]
    exact hdet
  have hPA0 : PA ≠ 0 := (Matrix.charpoly_monic X0).ne_zero
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd PA hPA0 0
  simp only [map_zero, sub_zero] at hPQ hQ
  have hQ0 : Q.coeff 0 ≠ 0 := fun h => hQ (Polynomial.X_dvd_iff.mpr h)
  set j0 := Polynomial.rootMultiplicity 0 PA with hj0
  have hQξ : (aeval ξ) Q = 0 := by
    have h1 := hPA
    rw [hPQ, map_mul, map_pow, aeval_X] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc)
  have hmapPA : PA = Φ.map ev := Matrix.charpoly_map Y ev
  have hQc : Q.coeff 0 = ev (Φ.coeff j0) := by
    have h1 : PA.coeff j0 = Q.coeff 0 := by
      rw [hPQ, Polynomial.coeff_X_pow_mul']
      simp
    rw [← h1, hmapPA, Polynomial.coeff_map]
  have hj0m : j0 ≤ m := by
    have : PA.coeff j0 ≠ 0 := by
      rw [show PA.coeff j0 = Q.coeff 0 from by rw [hPQ, Polynomial.coeff_X_pow_mul']; simp]
      exact hQ0
    have h2 := Polynomial.le_natDegree_of_ne_zero this
    have h3 : PA.natDegree = m := by
      show X0.charpoly.natDegree = m
      rw [Matrix.charpoly_natDegree_eq_dim X0]
      simp
    omega
  refine ⟨ev (Φ.coeff j0), by rw [← hQc]; exact hQ0, fun q => ?_, -(aeval ξ) Q.divX, ?_⟩
  · refine (degreeOf_eval_C_le (Φ.coeff j0) c q).trans ?_
    refine le_trans ?_ (Finset.le_sup (f := fun j => Finset.univ.sup fun q : Fin s =>
      (Φ.coeff j).support.sup fun mon => ((Φ.coeff j).coeff mon).degreeOf q)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj0m)))
    exact Finset.le_sup (f := fun q : Fin s => (Φ.coeff j0).support.sup fun mon =>
      ((Φ.coeff j0).coeff mon).degreeOf q) (Finset.mem_univ q)
  · have h1 := congrArg (aeval ξ) (Polynomial.divX_mul_X_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, hQξ] at h1
    rw [← hQc]
    have : (algebraMap A B) (Q.coeff 0) = g (Q.coeff 0) := rfl
    rw [this] at h1
    linear_combination h1

theorem exists_norm_bound_strong {Fq : Type*} [Field Fq] [Fintype Fq] {B : Type*} [CommRing B]
    [IsDomain B] [Algebra (RatFunc Fq) B] [Algebra.FiniteType (RatFunc Fq) B] {r : ℕ}
    (w : Fin r → B) (hw : LinearIndependent (RatFunc Fq) w) :
    ∃ (d : ℕ) (g : MvPolynomial (Fin d) (RatFunc Fq) →ₐ[RatFunc Fq] B) (M : ℕ),
      Function.Injective g ∧ g.Finite ∧
      ∀ c : Fin r → RatFunc Fq, c ≠ 0 → ∃ Nc : MvPolynomial (Fin d) (RatFunc Fq),
        Nc ≠ 0 ∧ (∀ i, Nc.degreeOf i ≤ M) ∧ ∃ y : B, g Nc = (∑ i, c i • w i) * y := by
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg (RatFunc Fq) B
  obtain ⟨M, hM⟩ := norm_bound_gen g hfin w
  refine ⟨d, g, M, hinj, hfin, fun c hc => hM c ?_⟩
  intro h0
  exact hc (Fintype.linearIndependent_iff.mp hw c h0 |> funext)

/-- L2.R5c-2. **Norms have bounded degree.** Let `B` be a f.g. domain over `k`, and
`w : Fin r → B` independent. There are `d`, algebraically independent `t : Fin d → B`, a nonzero
`f ∈ k[t]` and a bound `M` such that, for every `c ≠ 0` in `k^r`, there is a nonzero polynomial
`Nc ∈ k[X₁..X_d]` of degree `≤ M` in each variable with `Nc(t) ≠ 0` and `Nc(t) ∈ (Σ cᵢ wᵢ) · B[1/f]`.
(Noether normalization: `B[1/f]` is finite free over `k[t][1/f]`; take `Nc` = numerator of the norm.)
The assembly also needs `B[1/f]` integral over `k[t][1/f]`, to extend `t ↦ t₀` to a point. -/
theorem exists_norm_bound {Fq : Type*} [Field Fq] [Fintype Fq] {B : Type*} [CommRing B]
    [IsDomain B] [Algebra (RatFunc Fq) B] [Algebra.FiniteType (RatFunc Fq) B] {r : ℕ}
    (w : Fin r → B) (hw : LinearIndependent (RatFunc Fq) w) :
    ∃ (d : ℕ) (t : Fin d → B) (f : MvPolynomial (Fin d) (RatFunc Fq)) (M : ℕ),
      AlgebraicIndependent (RatFunc Fq) t ∧ f ≠ 0 ∧
      ∀ c : Fin r → RatFunc Fq, c ≠ 0 → ∃ Nc : MvPolynomial (Fin d) (RatFunc Fq),
        Nc ≠ 0 ∧ (∀ i, Nc.degreeOf i ≤ M) ∧
        ∃ y : B, ∃ k : ℕ, MvPolynomial.aeval t (f ^ k * Nc) = (∑ i, c i • w i) * y := by
  obtain ⟨d, g, M, hinj, hfin, hM⟩ := exists_norm_bound_strong w hw
  have hag : MvPolynomial.aeval (fun i => g (MvPolynomial.X i)) = g :=
    (MvPolynomial.aeval_unique g).symm
  refine ⟨d, fun i => g (MvPolynomial.X i), 1, M, ?_, one_ne_zero, fun c hc => ?_⟩
  · show Function.Injective (MvPolynomial.aeval (fun i => g (MvPolynomial.X i)))
    rw [hag]; exact hinj
  · obtain ⟨Nc, hN0, hNd, y, hy⟩ := hM c hc
    exact ⟨Nc, hN0, hNd, y, 0, by rw [hag]; simpa using hy⟩

/-- Helper for E16: a finite injective `k[X]`-algebra `B` (domain, f.g. over `k`) maps to an
algebraically closed `K ⊇ k` extending any `k`-point `ev` of `k[X]` up to kernels (lying over, then
Nullstellensatz). -/
theorem exists_alg_ext {k K B : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic k K] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    {d : ℕ} (g : MvPolynomial (Fin d) k →ₐ[k] B) (hinj : Function.Injective g) (hfin : g.Finite)
    (ev : MvPolynomial (Fin d) k →ₐ[k] K) :
    ∃ ψ : B →ₐ[k] K, ∀ a, ψ (g a) = 0 ↔ ev a = 0 := by
  classical
  set A := MvPolynomial (Fin d) k with hA
  letI algAB : Algebra A B := g.toRingHom.toAlgebra
  haveI : Module.Finite A B := hfin
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  -- the kernel of `ev` is maximal
  let m : Ideal A := RingHom.ker ev.toRingHom
  haveI hmmax : m.IsMaximal := by
    let Rr : Subalgebra k K := ev.range
    haveI : Algebra.IsIntegral k Rr := inferInstance
    have hfield : IsField Rr := isField_of_isIntegral_of_isField' (Field.toIsField k)
    letI : Field Rr := hfield.toField
    have h1 := RingHom.ker_isMaximal_of_surjective ev.rangeRestrict.toRingHom
      ev.rangeRestrict_surjective
    have h2 : RingHom.ker ev.rangeRestrict.toRingHom = m := by
      ext x
      simp [m, RingHom.mem_ker, Subtype.ext_iff]
    rwa [h2] at h1
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m (by
    intro x hx
    have : x = 0 := hinj (show g x = g 0 from by rw [map_zero]; exact hx)
    simp [this])
  haveI : Q.IsMaximal := hQmax
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  haveI : Algebra.FiniteType k (B ⧸ Q) := inferInstance
  haveI : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  haveI : Algebra.IsAlgebraic k (B ⧸ Q) := Algebra.IsAlgebraic.of_finite k (B ⧸ Q)
  let ψ0 : (B ⧸ Q) →ₐ[k] K := IsAlgClosed.lift
  refine ⟨ψ0.comp (Ideal.Quotient.mkₐ k Q), fun a => ?_⟩
  have hinj0 : Function.Injective ψ0 := ψ0.toRingHom.injective
  have h1 : (ψ0.comp (Ideal.Quotient.mkₐ k Q)) (g a) = 0 ↔ g a ∈ Q := by
    rw [AlgHom.comp_apply, ← map_zero ψ0, hinj0.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [h1]
  have h2 : a ∈ m ↔ ev a = 0 := by simp [m, RingHom.mem_ker]
  rw [← h2, ← hQ]
  rfl

/-- Helper for E16: a nonzero polynomial of small degree does not vanish at the Kronecker-type point
`(γ^{E}, γ^{E²}, …)` (L2.R5c-1). -/
theorem aeval_t0_ne_zero {k L : Type*} [Field k] [Field L] [Algebra k L] (γ : L) (hγ : IsIntegral k γ)
    (E d : ℕ) (hE : 2 ≤ E) (hdeg : E ^ (d + 1) ≤ (minpoly k γ).natDegree)
    (N : MvPolynomial (Fin d) k) (hN0 : N ≠ 0) (hN : ∀ i, N.degreeOf i < E) :
    MvPolynomial.aeval (fun i : Fin d => γ ^ (E ^ ((i : ℕ) + 1))) N ≠ 0 := by
  classical
  have hli := linearIndependent_monomials_at_point γ hγ E d hE hdeg
  rw [Fintype.linearIndependent_iff] at hli
  intro h0
  let toF : (Fin d → Fin E) → (Fin d →₀ ℕ) := fun ν => Finsupp.equivFunOnFinite.symm (fun i => (ν i : ℕ))
  have hsum : ∑ ν : Fin d → Fin E, N.coeff (toF ν) • ∏ i : Fin d, (γ ^ (E ^ ((i : ℕ) + 1))) ^ ((ν i : ℕ))
      = MvPolynomial.aeval (fun i : Fin d => γ ^ (E ^ ((i : ℕ) + 1))) N := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_bij_ne_zero (fun ν _ _ => toF ν) ?_ ?_ ?_ ?_
    · intro ν _ hne
      rw [MvPolynomial.mem_support_iff]
      intro h
      apply hne
      simp [h]
    · intro ν1 _ _ ν2 _ _ h
      funext i
      apply Fin.ext
      have := DFunLike.congr_fun h i
      simpa [toF] using this
    · intro m hm hne
      have hlt : ∀ i, m i < E := fun i =>
        lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hm) (hN i)
      have htoF : toF (fun i => ⟨m i, hlt i⟩) = m := by ext i; simp [toF]
      refine ⟨fun i => ⟨m i, hlt i⟩, Finset.mem_univ _, ?_, htoF⟩
      rw [htoF, Algebra.smul_def]
      simpa using hne
    · intro ν _ _
      simp [Algebra.smul_def, toF]
  have hzero := hli (fun ν => N.coeff (toF ν)) (by rw [hsum]; exact h0)
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hN0
  have hmem : m ∈ N.support := MvPolynomial.mem_support_iff.mpr hm
  have hlt : ∀ i, m i < E := fun i => lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hmem) (hN i)
  have htoF : toF (fun i => ⟨m i, hlt i⟩) = m := by ext i; simp [toF]
  have := hzero (fun i => ⟨m i, hlt i⟩)
  simp only [htoF] at this
  exact hm this

/-- Helper for E16. -/
theorem intDegree_pow' {Fq : Type*} [Field Fq] {b : RatFunc Fq} (hb : b ≠ 0) (n : ℕ) :
    (b ^ n).intDegree = n * b.intDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hb) hb, ih]; push_cast; ring

/-- Helper for E16: `AlgebraicClosure (𝔽_q(θ))` has elements of arbitrarily large degree. -/
theorem exists_large_degree {Fq : Type*} [Field Fq] (D : ℕ) :
    ∃ γ : AlgebraicClosure (RatFunc Fq), IsIntegral (RatFunc Fq) γ ∧
      D ≤ (minpoly (RatFunc Fq) γ).natDegree := by
  obtain ⟨ℓ, hℓD, hℓ⟩ := Nat.exists_infinite_primes (D + 2)
  have ha : ∀ b : RatFunc Fq, b ^ ℓ ≠ RatFunc.X := by
    intro b hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓ.ne_zero] at hb
      exact RatFunc.X_ne_zero hb.symm
    have h1 := congrArg RatFunc.intDegree hb
    rw [RatFunc.intDegree_X, intDegree_pow' hb0] at h1
    have h2 : (ℓ : ℤ) ∣ 1 := ⟨b.intDegree, h1.symm⟩
    have h3 : ℓ ∣ 1 := by exact_mod_cast h2
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp h3)
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) RatFunc.X)
    hℓ.pos
  have hirr := irreducible_X_pow_sub_C_of_prime hℓ ha
  have hmonic : (Polynomial.X ^ ℓ - Polynomial.C (RatFunc.X : RatFunc Fq)).Monic :=
    Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero
  have hroot : Polynomial.aeval γ (Polynomial.X ^ ℓ - Polynomial.C (RatFunc.X : RatFunc Fq)) = 0 := by
    simp [hγ]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmonic
  refine ⟨γ, ⟨_, hmonic, by simpa [Polynomial.aeval_def] using hroot⟩, ?_⟩
  rw [← hmin, Polynomial.natDegree_X_pow_sub_C]
  omega

/-- L2.R5c. **Specialization lemma.** A finitely generated domain `B` over `k = 𝔽_q(θ)` admits a
`k`-algebra map to `k̄` that is injective on the `k`-span of any given finite independent family.

Proof outline:
1. Put `B` inside a finite free algebra over a localization `k[t]_f` of a polynomial ring.
2. The norm of every nonzero `k`-combination of `w` is nonzero, with `t`-degree bounded
   independently of the combination.
3. Choose `t₀ = (γ^{E}, γ^{E²}, …)` with `γ` algebraic of large degree, so that all monomials up
   to the bound are `k`-independent (L2.R5a).
4. The specialized algebra is finite and nonzero, so it has a point (L2.R5b).

Assembly from R5c-1 and R5c-2: specialize `t ↦` the point of R5c-1 (with `E > M`) inside a finite
extension, so that `f` and all `Nc` stay nonzero; a point of the finite algebra exists (R5b).
This statement is false over an algebraically closed base field; it is stated for `𝔽_q(θ)` only. -/
theorem exists_specialization {Fq : Type*} [Field Fq] [Fintype Fq] {B : Type*} [CommRing B]
    [IsDomain B] [Algebra (RatFunc Fq) B] [Algebra.FiniteType (RatFunc Fq) B] {r : ℕ}
    (w : Fin r → B) (hw : LinearIndependent (RatFunc Fq) w) :
    ∃ ψ : B →ₐ[RatFunc Fq] AlgebraicClosure (RatFunc Fq),
      LinearIndependent (RatFunc Fq) (ψ ∘ w) := by
  obtain ⟨d, g, M, hinj, hfin, hM⟩ := exists_norm_bound_strong w hw
  obtain ⟨γ, hγ, hdeg⟩ := exists_large_degree (Fq := Fq) ((M + 2) ^ (d + 1))
  obtain ⟨ψ, hψ⟩ := exists_alg_ext g hinj hfin
    (MvPolynomial.aeval (fun i : Fin d => γ ^ ((M + 2) ^ ((i : ℕ) + 1))))
  refine ⟨ψ, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hne' : c ≠ 0 := fun h => hne (fun i => by simp [h])
  obtain ⟨Nc, hN0, hNd, y, hy⟩ := hM c hne'
  have hz : ψ (g Nc) = 0 := by
    rw [hy, map_mul]
    have : ψ (∑ i, c i • w i) = ∑ i, c i • (ψ ∘ w) i := by simp [map_sum, map_smul]
    rw [this, hc, zero_mul]
  exact aeval_t0_ne_zero γ hγ (M + 2) d (by omega) hdeg Nc hN0 (fun i => by have := hNd i; omega)
    ((hψ Nc).mp hz)

end CarlitzAxSchanuel.Specialization
