module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.NormPolynomial

@[expose] public section

set_option warningAsError false

set_option maxHeartbeats 2000000

/-!
# Divisibility of the norm collision polynomial: evaluation core

We show that the mod-`P` vanishing of the evaluated collision polynomial forces
`g ∣ evalConj l G g`, where `G` is the cleared norm polynomial from and `g` is the
degree-`N/l` factor attached to `P`.
-/

namespace CarlitzAxSchanuel

open Polynomial CarlitzAxSchanuel.Arithmetic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Evaluating the image of `G` under `map f` with `aeval t` equals `eval₂Hom f t`. -/
lemma aeval_map_eq_eval₂Hom {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}
    (f : R →+* S) (t : σ → S) (Q : MvPolynomial σ R) :
    MvPolynomial.aeval t (MvPolynomial.map f Q) = MvPolynomial.eval₂Hom f t Q := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
      rfl
  | add p q hp hq =>
      rw [map_add (MvPolynomial.map f), map_add (MvPolynomial.aeval t),
        map_add (MvPolynomial.eval₂Hom f t), hp, hq]
  | mul_X p i hp =>
      rw [map_mul (MvPolynomial.map f), map_mul (MvPolynomial.aeval t),
        map_mul (MvPolynomial.eval₂Hom f t), MvPolynomial.map_X,
        MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', hp]

/-- Evaluation of the `Option`-variable polynomial `evalConj` at a point in `K`: substituting
`X ↦ θ` commutes with mapping coefficients from `Fql` to `K`. -/
lemma polynomial_aeval_map_evalConj {Fq : Type*} [Field Fq] [Fintype Fq]
    {Fql K : Type*} [Field Fql] [Field K] [Algebra Fq Fql] [FiniteDimensional Fq Fql]
    [Algebra.IsAlgebraic Fq Fql] [Algebra Fql K]
    (l : ℕ) (G : MvPolynomial (Option (Fin l)) Fql) (g : Fql[X]) (θ : K) :
    Polynomial.aeval θ ((evalConj (Fq := Fq) l G g).map (algebraMap Fql K)) =
      MvPolynomial.aeval (fun o : Option (Fin l) =>
        match o with
        | none => θ
        | some a => Polynomial.aeval θ ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))) G := by
  classical
  let φ : Polynomial Fql →+* K := Polynomial.eval₂RingHom (algebraMap Fql K) θ
  have hφ : ∀ p : Polynomial Fql,
      Polynomial.aeval θ (p.map (algebraMap Fql K)) = φ p := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp [φ]
  let e : Option (Fin l) → Polynomial Fql := fun o =>
    match o with
    | none => Polynomial.X
    | some a => conjEntry (Fq := Fq) l g a
  let tup : Option (Fin l) → K := fun o =>
    match o with
    | none => θ
    | some a => Polynomial.aeval θ ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  have hφe : ∀ o : Option (Fin l), φ (e o) = tup o := by
    intro o
    cases o with
    | none =>
        simp only [e, tup, φ]
        change Polynomial.eval₂ (algebraMap Fql K) θ Polynomial.X = θ
        simp
    | some a =>
        simp only [e, tup]
        exact (hφ (conjEntry (Fq := Fq) l g a)).symm
  have hgen : ∀ P : MvPolynomial (Option (Fin l)) Fql,
      φ ((MvPolynomial.aeval e) P) = (MvPolynomial.aeval tup) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
        change φ ((MvPolynomial.aeval e) (MvPolynomial.C c)) =
          (MvPolynomial.aeval tup) (MvPolynomial.C c)
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        change φ (Polynomial.C c) = algebraMap Fql K c
        simp [φ]
    | add p q hp hq =>
        rw [map_add (MvPolynomial.aeval e), map_add φ,
          map_add (MvPolynomial.aeval tup), hp, hq]
    | mul_X p o hp =>
        rw [map_mul (MvPolynomial.aeval e), map_mul φ,
          map_mul (MvPolynomial.aeval tup), MvPolynomial.aeval_X, hp]
        rw [MvPolynomial.aeval_X, hφe o]
  rw [show evalConj (Fq := Fq) l G g = (MvPolynomial.aeval e) G from rfl]
  rw [hφ ((MvPolynomial.aeval e) G)]
  exact hgen G


lemma eval₂_optionEquivRight_symm {Fql K : Type*} [Field Fql] [Field K]
    [Algebra Fql K] (l : ℕ)
    (P0 : MvPolynomial (Fin l) (Polynomial Fql)) (θ : K) (z : Fin l → K) :
    MvPolynomial.eval₂Hom (algebraMap Fql K)
        (fun o : Option (Fin l) => match o with | none => θ | some a => z a)
        ((MvPolynomial.optionEquivRight Fql (Fin l)).symm P0) =
      MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap Fql K) θ) z P0 := by
  classical
  set E : MvPolynomial (Option (Fin l)) Fql →+* K :=
    MvPolynomial.eval₂Hom (algebraMap Fql K)
      (fun o : Option (Fin l) => match o with | none => θ | some a => z a)
  set φ : Polynomial Fql →+* K := Polynomial.eval₂RingHom (algebraMap Fql K) θ
  induction P0 using MvPolynomial.induction_on with
  | C p =>
      rw [MvPolynomial.eval₂Hom_C]
      have hs : (MvPolynomial.optionEquivRight Fql (Fin l)).symm (MvPolynomial.C p) =
          Polynomial.aeval (MvPolynomial.X (none : Option (Fin l))) p := by
        rw [MvPolynomial.optionEquivRight_symm_apply, MvPolynomial.aevalTower_C]
      rw [hs]
      change E (Polynomial.aeval (MvPolynomial.X (none : Option (Fin l))) p) = φ p
      rw [Polynomial.aeval_def]
      change E (eval₂ (MvPolynomial.C : Fql →+* MvPolynomial (Option (Fin l)) Fql)
        (MvPolynomial.X (none : Option (Fin l))) p) = φ p
      have hhom := Polynomial.hom_eval₂ p
        (MvPolynomial.C : Fql →+* MvPolynomial (Option (Fin l)) Fql) E
        (MvPolynomial.X (none : Option (Fin l)))
      have hEC : E.comp (MvPolynomial.C : Fql →+* MvPolynomial (Option (Fin l)) Fql) =
          (algebraMap Fql K : Fql →+* K) := by
        apply RingHom.ext
        intro a
        simp [E]
      rw [hhom, hEC]
      simp only [E, φ, MvPolynomial.eval₂Hom_X', Polynomial.eval₂RingHom]
      rfl
  | add p q hp hq =>
      rw [map_add (MvPolynomial.optionEquivRight Fql (Fin l)).symm, map_add E,
        map_add (MvPolynomial.eval₂Hom φ z), hp, hq]
  | mul_X p i hp =>
      rw [map_mul (MvPolynomial.optionEquivRight Fql (Fin l)).symm]
      have hX : (MvPolynomial.optionEquivRight Fql (Fin l)).symm (MvPolynomial.X i) =
          (MvPolynomial.X (some i) : MvPolynomial (Option (Fin l)) Fql) := by
        rw [MvPolynomial.optionEquivRight_symm_apply, MvPolynomial.aevalTower_X]
      rw [hX, map_mul E, map_mul (MvPolynomial.eval₂Hom φ z), hp]
      simp only [E, MvPolynomial.eval₂Hom_X', φ, Polynomial.eval₂RingHom]

lemma eval₂Hom_killCompl_eq_of_noNone {Fql K : Type*} [Field Fql] [Field K]
    (l : ℕ) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (hno : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0)
    (f : Polynomial Fql →+* K) (θ : K) (z : Fin l → K) :
    MvPolynomial.eval₂Hom f z (MvPolynomial.killCompl (Option.some_injective (Fin l)) G') =
      MvPolynomial.eval₂Hom f
        (fun o : Option (Fin l) => match o with | none => θ | some a => z a) G' := by
  classical
  let P0 := MvPolynomial.killCompl (Option.some_injective (Fin l)) G'
  have hren : MvPolynomial.rename (Option.some : Fin l → Option (Fin l)) P0 = G' :=
    rename_some_killCompl_eq_of_noNone G' hno
  change MvPolynomial.eval₂Hom f z P0 =
    MvPolynomial.eval₂Hom f
      (fun o : Option (Fin l) => match o with | none => θ | some a => z a) G'
  rw [← hren, MvPolynomial.eval₂Hom_rename]
  rfl

lemma aeval_map_algEquiv_fix {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] (l : ℕ)
    (τ : K ≃ₐ[RatFunc Fql] K) (t : Option (Fin l) → K)
    (ht : ∀ o, τ (t o) = t o) (Q : MvPolynomial (Option (Fin l)) K) :
    MvPolynomial.aeval t (MvPolynomial.map (τ : K →+* K) Q) =
      τ (MvPolynomial.aeval t Q) := by
  classical
  let f : MvPolynomial (Option (Fin l)) K →+* K :=
    (MvPolynomial.aeval t).toRingHom.comp (MvPolynomial.map (τ : K →+* K))
  let g : MvPolynomial (Option (Fin l)) K →+* K :=
    (τ : K →+* K).comp (MvPolynomial.aeval t).toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      dsimp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
      rw [MvPolynomial.map_C]
      change MvPolynomial.aeval t (MvPolynomial.C (τ c)) = τ (MvPolynomial.aeval t (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      simp only [Algebra.algebraMap_self_apply]
    · intro o
      dsimp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
      rw [MvPolynomial.map_X]
      change MvPolynomial.aeval t (MvPolynomial.X o) = τ (MvPolynomial.aeval t (MvPolynomial.X o))
      simp only [MvPolynomial.aeval_X]
      exact (ht o).symm
  exact congrArg (fun h : MvPolynomial (Option (Fin l)) K →+* K => h Q) hfg

/-- A `τ ∈ Gal(K/Fql(θ))` fixes the polynomial evaluation at `θK` of polynomials with
`Fql`-coefficients when it fixes `θK`. -/
lemma algEquiv_fix_polynomial_aeval {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    (τ : K ≃ₐ[RatFunc Fql] K) (θK : K)
    (hθ : τ θK = θK) (q : Polynomial Fql) :
    τ (Polynomial.aeval θK (q.map (algebraMap Fql K))) =
      Polynomial.aeval θK (q.map (algebraMap Fql K)) := by
  classical
  have hFql : ∀ a : Fql, τ (algebraMap Fql K a) = algebraMap Fql K a := by
    intro a
    rw [IsScalarTower.algebraMap_apply Fql (RatFunc Fql) K a]
    exact τ.commutes _
  induction q using Polynomial.induction_on with
  | C c =>
      simp only [Polynomial.map_C, Polynomial.aeval_C]
      exact hFql c
  | add p q' hp hq =>
      simp only [Polynomial.map_add, map_add]
      rw [hp, hq]
  | monomial n a ih =>
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      simp only [Algebra.algebraMap_self, RingHom.id_comp]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [map_mul, map_pow, hFql a, hθ]

/-- **Evaluation core.** If the cleared collision polynomial evaluated at the
conjugate-factor tuple vanishes modulo `P`, then the norm polynomial `G` specializes to a
polynomial divisible by `g`. -/
theorem dvd_evalConj_of_inPrime_aeval
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Fintype Fq] [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l : ℕ) [Fact p.Prime] (hl : 0 < l)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (G : MvPolynomial (Option (Fin l)) Fql)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (g : Fql[X])
    (hGdecomp : G = clearedNormPolynomial (Fql := Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))
    (hno : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0)
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hdint : IntegralAt P (algebraMap (Polynomial Fql) K d))
    (hEvalP : InPrime P
      (MvPolynomial.aeval
        (fun o : Option (Fin l) => match o with
          | none => algebraMap (RatFunc Fq) K RatFunc.X
          | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
              ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
        (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ)))
    (hfacint : ∀ τ : K ≃ₐ[RatFunc Fql] K,
      IntegralAt P (algebraMap (Polynomial Fql) K d *
        τ (MvPolynomial.aeval
          (fun o : Option (Fin l) => match o with
            | none => algebraMap (RatFunc Fq) K RatFunc.X
            | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
                ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))))
    (hcomap_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) → g ∣ h) :
    g ∣ evalConj (Fq := Fq) l G g := by
  classical
  set θK : K := algebraMap (RatFunc Fq) K RatFunc.X with hθKdef
  set z : Fin l → K := fun a => Polynomial.aeval θK
    ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)) with hzdef
  set tup : Option (Fin l) → K := fun o =>
    match o with | none => θK | some a => z a with htupdef
  let Gs : MvPolynomial (Option (Fin l)) K :=
    collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  -- τ fixes θK and hence fixes tup
  have hθfix : ∀ τ : K ≃ₐ[RatFunc Fql] K, τ θK = θK := by
    intro τ
    have hA : algebraMap (Polynomial Fql) K Polynomial.X = θK := by
      rw [hθKdef]
      exact hθeq
    have hB : algebraMap (Polynomial Fql) K Polynomial.X =
        algebraMap (RatFunc Fql) K RatFunc.X := by
      rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K]
      rfl
    have h1 : θK = algebraMap (RatFunc Fql) K RatFunc.X := hA.symm.trans hB
    rw [h1]
    exact τ.commutes _
  have htupfix : ∀ τ : K ≃ₐ[RatFunc Fql] K, ∀ o, τ (tup o) = tup o := by
    intro τ o
    cases o with
    | none =>
        simp only [tup]
        exact hθfix τ
    | some a =>
        simp only [tup, z]
        exact algEquiv_fix_polynomial_aeval τ θK (hθfix τ) (conjEntry (Fq := Fq) l g a)
  -- norm identity evaluated at tup
  have hmap_eval : MvPolynomial.aeval tup
      (MvPolynomial.map (algebraMap (Polynomial Fql) K) G') =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        (algebraMap (Polynomial Fql) K d) * τ (MvPolynomial.aeval tup Gs) := by
    rw [hnorm]
    have hprod : ∀ s : Finset (K ≃ₐ[RatFunc Fql] K),
        (MvPolynomial.aeval tup)
            (∏ τ ∈ s, MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
              MvPolynomial.map (τ : K →+* K) Gs) =
          ∏ τ ∈ s, (algebraMap (Polynomial Fql) K d) * τ (MvPolynomial.aeval tup Gs) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih, map_mul,
            MvPolynomial.aeval_C]
          have hfix := aeval_map_algEquiv_fix (Fql := Fql) l a tup (htupfix a) Gs
          rw [hfix]
          simp only [Algebra.algebraMap_self_apply]
    exact hprod Finset.univ
  -- the product is in `P`
  have hprodint : InPrime P
      (∏ τ : K ≃ₐ[RatFunc Fql] K,
        (algebraMap (Polynomial Fql) K d) * τ (MvPolynomial.aeval tup Gs)) := by
    let f : (K ≃ₐ[RatFunc Fql] K) → K := fun τ =>
      algebraMap (Polynomial Fql) K d * τ (MvPolynomial.aeval tup Gs)
    have h1 : InPrime P (f 1) := by
      simp only [f, AlgEquiv.one_apply]
      exact inPrime_mul_left hdint hEvalP
    have hrest : IntegralAt P (∏ τ ∈ Finset.univ.erase (1 : K ≃ₐ[RatFunc Fql] K), f τ) :=
      Finset.prod_induction f (IntegralAt P) (fun x y hx hy => integralAt_mul hx hy)
        integralAt_one (fun τ _ => hfacint τ)
    have h2 := inPrime_mul_left hrest h1
    have h2' : InPrime P (f 1 * ∏ τ ∈ Finset.univ.erase (1 : K ≃ₐ[RatFunc Fql] K), f τ) := by
      simpa only [mul_comm] using h2
    have hprod_eq := Finset.mul_prod_erase Finset.univ f
      (Finset.mem_univ (1 : K ≃ₐ[RatFunc Fql] K))
    rw [← hprod_eq]
    exact h2'
  have hLeftP : InPrime P
      (MvPolynomial.aeval tup (MvPolynomial.map (algebraMap (Polynomial Fql) K) G')) := by
    rw [hmap_eval]
    exact hprodint
  -- compare the coefficient map `Polynomial Fql → K` with evaluation at `θK`
  let α : Polynomial Fql →+* K := algebraMap (Polynomial Fql) K
  let φ : Polynomial Fql →+* K :=
    Polynomial.eval₂RingHom (algebraMap Fql K) θK
  have hαφ : α = φ := by
    apply Polynomial.ringHom_ext
    · intro c
      change algebraMap (Polynomial Fql) K (algebraMap Fql (Polynomial Fql) c) =
        Polynomial.eval₂ (algebraMap Fql K) θK (Polynomial.C c)
      rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K]
      rw [← IsScalarTower.algebraMap_apply Fql (Polynomial Fql) (RatFunc Fql) c]
      rw [← IsScalarTower.algebraMap_apply Fql (RatFunc Fql) K c]
      rw [Polynomial.eval₂_C]
    · change algebraMap (Polynomial Fql) K Polynomial.X =
        Polynomial.eval₂ (algebraMap Fql K) θK Polynomial.X
      rw [hθeq]
      simp [Polynomial.eval₂_X, hθKdef]
  have hleft_eq :
      MvPolynomial.aeval tup (MvPolynomial.map (algebraMap (Polynomial Fql) K) G') =
        Polynomial.aeval θK ((evalConj (Fq := Fq) l G g).map (algebraMap Fql K)) := by
    rw [show MvPolynomial.map (algebraMap (Polynomial Fql) K) =
        MvPolynomial.map α from rfl]
    rw [aeval_map_eq_eval₂Hom α tup G', hαφ]
    let P0 : MvPolynomial (Fin l) (Polynomial Fql) :=
      MvPolynomial.killCompl (Option.some_injective (Fin l)) G'
    have hP0 : MvPolynomial.eval₂Hom φ z P0 =
        MvPolynomial.eval₂Hom φ tup G' := by
      have h := eval₂Hom_killCompl_eq_of_noNone (Fql := Fql) (K := K) l G' hno φ θK z
      simpa only [P0, tup] using h
    rw [← hP0]
    have hE : MvPolynomial.eval₂Hom (algebraMap Fql K) tup
        ((MvPolynomial.optionEquivRight Fql (Fin l)).symm P0) =
        MvPolynomial.eval₂Hom φ z P0 := by
      have h := eval₂_optionEquivRight_symm (Fql := Fql) (K := K) l P0 θK z
      simpa only [φ, tup] using h
    rw [← hE]
    have hP0eq : (MvPolynomial.optionEquivRight Fql (Fin l)).symm P0 =
        clearedNormPolynomial (Fql := Fql) l G' := rfl
    rw [hP0eq, ← hGdecomp]
    have hpc := polynomial_aeval_map_evalConj (Fq := Fq) (Fql := Fql) (K := K) l G g θK
    rw [hpc]
    rfl
  have hInPrimeH : InPrime P (Polynomial.aeval θK
      ((evalConj (Fq := Fq) l G g).map (algebraMap Fql K))) := by
    rw [← hleft_eq]
    exact hLeftP
  exact hcomap_g (evalConj (Fq := Fq) l G g) hInPrimeH

/-- Substitute the conjugate-factor entries `g', g^{(a)}-g` into a multivariate polynomial
over `Fql`, obtaining a polynomial in `X`. -/
noncomputable def conjSubst {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l : ℕ) (g : Fql[X]) (P : MvPolynomial (Fin l) Fql) : Fql[X] :=
  MvPolynomial.aeval (fun a : Fin l => conjEntry (Fq := Fq) l g a) P

lemma aeval_conjSubst {Fql L : Type*} [Field Fql] [Field L] [Fintype Fq] [Field Fq]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra Fql L] (l : ℕ) (g : Fql[X]) (lam : L)
    (P : MvPolynomial (Fin l) Fql) :
    Polynomial.aeval lam (conjSubst (Fq := Fq) l g P) =
      MvPolynomial.aeval (fun a : Fin l =>
        Polynomial.aeval lam (conjEntry (Fq := Fq) l g a)) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [conjSubst, MvPolynomial.aeval_C]
      change Polynomial.aeval lam (Polynomial.C c) = algebraMap Fql L c
      rw [Polynomial.aeval_C]
  | add p q hp hq =>
      simp only [conjSubst, map_add, Polynomial.aeval_add] at hp hq ⊢
      rw [hp, hq]
  | mul_X p a hp =>
      simp only [conjSubst, map_mul, MvPolynomial.aeval_X, Polynomial.aeval_mul] at hp ⊢
      rw [hp]

lemma conjSubst_orbitDenom_sub_U_dvd
    {Fql : Type*} [Field Fql] [Fintype Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l N r e : ℕ) (hl : 0 < l) (hr : 0 < r) (hrl : r ∣ l)
    (hfinrank : Module.finrank Fq Fql = l) (hdiv : l ∣ N)
    {π : Fq[X]} (hπmonic : π.Monic) (hπirr : Irreducible π) (hπdeg : π.natDegree = N)
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql)) :
    g ∣ conjSubst (Fq := Fq) l g (orbitDenom Fql l hl e r) -
      (Polynomial.map (algebraMap Fq Fql) (Urank (Fq := Fq) r N)) ^ e := by
  classical
  let L := AdjoinRoot g
  letI : Fact (Irreducible g) := ⟨hgirr⟩
  letI : IsScalarTower Fq Fql L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let lam : L := AdjoinRoot.root g
  have h1 := aeval_orbitDenom_eq_aeval_Urank (Fq := Fq) l N r e hl hr hrl hfinrank hdiv
    hπmonic hπirr hπdeg hgirr hgmonic hgdeg hgdvd
  have ha := aeval_conjSubst (Fq := Fq) (Fql := Fql) (L := L) l g lam
    (orbitDenom Fql l hl e r)
  have h2 : Polynomial.aeval lam (conjSubst (Fq := Fq) l g (orbitDenom Fql l hl e r)) =
      Polynomial.aeval lam ((Polynomial.map (algebraMap Fq Fql) (Urank (Fq := Fq) r N)) ^ e) := by
    rw [ha]
    rw [h1]
    rw [← Polynomial.aeval_map_algebraMap (A := Fql) (B := L) lam (Urank (Fq := Fq) r N)]
    rw [map_pow (Polynomial.aeval lam)]
  have hzero : Polynomial.aeval lam
      (conjSubst (Fq := Fq) l g (orbitDenom Fql l hl e r) -
        (Polynomial.map (algebraMap Fq Fql) (Urank (Fq := Fq) r N)) ^ e) = 0 := by
    rw [map_sub, h2, sub_self]
  have hmk : AdjoinRoot.mk g
      (conjSubst (Fq := Fq) l g (orbitDenom Fql l hl e r) -
        (Polynomial.map (algebraMap Fq Fql) (Urank (Fq := Fq) r N)) ^ e) = 0 := by
    rw [← AdjoinRoot.aeval_eq]
    exact hzero
  exact AdjoinRoot.mk_eq_zero.mp hmk

/-! ## Integrality and evaluation helpers for the assembly -/

/-- A finite product of elements integral at `P` is integral at `P`. -/
lemma integralAt_prod' {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {ι : Type*}
    (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IntegralAt P (f i)) :
    IntegralAt P (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact integralAt_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact integralAt_mul (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `1` is not in the maximal ideal of a prime `P`. -/
lemma not_inPrime_one {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] :
    ¬ InPrime P (1 : K) := by
  rintro ⟨a, b, ha, hb, h⟩
  rw [mul_one] at h
  have hba : b = a := Subtype.ext h
  exact hb (hba ▸ ha)

/-- The complement of the maximal ideal at `P` consists of units: if `x` is integral at `P`
and not in the maximal ideal, then `x⁻¹` is integral at `P`. -/
lemma integralAt_inv_of_not_inPrime {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (hint : IntegralAt P x) (hnx : ¬ InPrime P x) :
    IntegralAt P x⁻¹ := by
  obtain ⟨a, b, hb, hbx⟩ := hint
  have ha : a ∉ P := fun hA => hnx ⟨a, b, hA, hb, hbx⟩
  have hx0 : x ≠ 0 := fun h0 => hnx (h0 ▸ inPrime_zero)
  refine ⟨b, a, ha, ?_⟩
  have hbx' : (b : K) * x = (a : K) := hbx
  calc
    (a : K) * x⁻¹ = ((b : K) * x) * x⁻¹ := by rw [hbx']
    _ = (b : K) := by rw [mul_assoc, mul_inv_cancel₀ hx0, mul_one]

/-- Powers of a unit at `P` remain units at `P`. -/
lemma not_inPrime_pow_of_not_inPrime {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime] {x : K}
    (hint : IntegralAt P x) (hnx : ¬ InPrime P x) (n : ℕ) :
    ¬ InPrime P (x ^ n) := by
  have hx0 : x ≠ 0 := fun h0 => hnx (h0 ▸ inPrime_zero)
  have hxinv : IntegralAt P x⁻¹ := integralAt_inv_of_not_inPrime hint hnx
  intro hpow
  have hmul : InPrime P ((x⁻¹) ^ n * x ^ n) :=
    inPrime_mul_left (integralAt_pow hxinv n) hpow
  have h1 : (x⁻¹) ^ n * x ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  rw [h1] at hmul
  exact not_inPrime_one P hmul

/-- An element of `O_K` outside `P` is not in the localized maximal ideal at `P`. -/
lemma not_inPrime_of_not_mem {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (T : integralClosure Fq[X] K) (hT : T ∉ P) : ¬ InPrime P (T : K) := by
  rintro ⟨a, b, ha, hb, h⟩
  have hO : b * T = a := Subtype.ext (by simpa using h)
  have hmem : b * T ∈ P := hO ▸ ha
  rcases ‹P.IsPrime›.mem_or_mem hmem with hbp | htp
  · exact hb hbp
  · exact hT htp

/-- `Urank r N` is a unit at every prime `P` above `π` (when `r > 0`, `r ∣ N`). -/
lemma algebraMap_Urank_not_mem {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (r : ℕ) (hr : 0 < r) (hrd : r ∣ N) :
    algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∉ P := by
  intro hmem
  have hcomp : Urank (Fq := Fq) r N ∈
      P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) := hmem
  rw [hPπ, Ideal.mem_span_singleton] at hcomp
  exact Urank_not_dvd r N hr (by omega) hrd hm hi hd hcomp

/-- Polynomial evaluation at `θ` of an `Fql`-polynomial is integral at `P` when `θ` and all
constants from `Fql` are integral at `P`. -/
lemma integralAt_aeval_map_polynomial {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fq) K] [Algebra Fql K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (θ : K) (hθ : IntegralAt P θ)
    (hc : ∀ c : Fql, IntegralAt P (algebraMap Fql K c))
    (q : Polynomial Fql) :
    IntegralAt P (Polynomial.aeval θ (q.map (algebraMap Fql K))) := by
  classical
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [Polynomial.map_add]
      simp only [map_add]
      exact integralAt_add hp hr
  | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
      exact integralAt_mul (hc a) (integralAt_pow hθ n)

/-- The constant polynomial `C a` in `Fql[X]` maps to `a` in `K`. -/
lemma algebraMap_poly_Fql_C {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K] (a : Fql) :
    algebraMap (Polynomial Fql) K (Polynomial.C a) = algebraMap Fql K a := by
  rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K]
  rw [IsScalarTower.algebraMap_apply Fql (RatFunc Fql) K a]
  congr 1

/-- An element of `Fql`, embedded in `K`, is integral over `Fq[θ]`. -/
lemma isIntegral_FqX_algebraMap_Fql {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra Fql K]
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (c : Fql) :
    IsIntegral Fq[X] (algebraMap Fql K c) := by
  classical
  have hc : IsIntegral Fq c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  let p := minpoly Fq c
  have hpmonic : p.Monic := minpoly.monic hc
  have hpaeval : Polynomial.aeval c p = 0 := minpoly.aeval Fq c
  let q : (Fq[X])[X] := p.map (Polynomial.C : Fq →+* Fq[X])
  have hqmonic : q.Monic := hpmonic.map (Polynomial.C : Fq →+* Fq[X])
  refine ⟨q, hqmonic, ?_⟩
  change Polynomial.aeval (algebraMap Fql K c) (p.map (Polynomial.C : Fq →+* Fq[X])) = 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap Fq[X] K).comp
      (Polynomial.C : Fq →+* Fq[X]) = (algebraMap Fql K).comp (algebraMap Fq Fql) := by
    ext a
    exact (hFqcompat a).symm
  rw [hcomp]
  have hhom := Polynomial.hom_eval₂ p (algebraMap Fq Fql) (algebraMap Fql K) c
  rw [← hhom]
  change algebraMap Fql K (Polynomial.aeval c p) = 0
  rw [hpaeval, map_zero]

/-- Every constant from `Fql` is integral at `P`. -/
lemma integralAt_algebraMap_Fql {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra Fql K]
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] (c : Fql) :
    IntegralAt P (algebraMap Fql K c) := by
  let a : integralClosure Fq[X] K := ⟨algebraMap Fql K c, isIntegral_FqX_algebraMap_Fql hFqcompat c⟩
  exact integralAt_of_mem (P := P) a

/-- Every element of `Fql[X]`, evaluated at `θ`, is integral over `Fq[θ]`. -/
lemma isIntegral_algebraMap_poly_Fql {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (q : Polynomial Fql) :
    IsIntegral Fq[X] (algebraMap (Polynomial Fql) K q) := by
  classical
  have hθX : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap Fq[X] K Polynomial.X := by
    rw [hθeq, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [map_add]
      exact hp.add hr
  | monomial n a =>
      have hmono : (Polynomial.monomial n a : Polynomial Fql) =
          Polynomial.C a * Polynomial.X ^ n := (Polynomial.C_mul_X_pow_eq_monomial).symm
      rw [hmono, map_mul, map_pow, algebraMap_poly_Fql_C, hθX]
      refine IsIntegral.mul (isIntegral_FqX_algebraMap_Fql hFqcompat a) ?_
      rw [← map_pow]
      exact isIntegral_algebraMap

/-- Transitivity of integrality: an element of `K` integral over `Fql[θ]` is integral over
`Fq[θ]`. -/
lemma isIntegral_FqX_of_isIntegral_poly_Fql {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    {y : K} (hy : IsIntegral (Polynomial Fql) y) :
    IsIntegral Fq[X] y := by
  classical
  obtain ⟨p, hpmonic, hpaeval⟩ := hy
  let ρ : Polynomial Fql →+* integralClosure Fq[X] K :=
    RingHom.codRestrict (algebraMap (Polynomial Fql) K)
      (integralClosure Fq[X] K).toSubring
      (fun c => isIntegral_algebraMap_poly_Fql hFqcompat hθeq c)
  letI : Algebra (Polynomial Fql) (integralClosure Fq[X] K) := ρ.toAlgebra
  let q : (integralClosure Fq[X] K)[X] := p.map ρ
  have hqmonic : q.Monic := hpmonic.map ρ
  have hqv : Polynomial.aeval y q = 0 := by
    rw [Polynomial.aeval_def]
    change Polynomial.eval₂ (algebraMap (integralClosure Fq[X] K) K) y (p.map ρ) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (integralClosure Fq[X] K) K).comp ρ =
        algebraMap (Polynomial Fql) K := by
      apply RingHom.ext
      intro c
      rfl
    rw [hcomp]
    simpa [Polynomial.aeval_def] using hpaeval
  have hIntO : IsIntegral (integralClosure Fq[X] K) y := ⟨q, hqmonic, hqv⟩
  exact isIntegral_trans (R := Fq[X]) (A := integralClosure Fq[X] K) y hIntO

/-- An element of `K` integral over `Fql[θ]` is integral at every prime `P`. -/
lemma integralAt_of_isIntegral_poly_Fql {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime] {y : K}
    (hy : IsIntegral (Polynomial Fql) y) :
    IntegralAt P y := by
  let a : integralClosure Fq[X] K :=
    ⟨y, isIntegral_FqX_of_isIntegral_poly_Fql hFqcompat hθeq hy⟩
  exact integralAt_of_mem (P := P) a

/-- Mapping `q ∈ Fql[X]` to `K[X]` does not change its evaluation at a point of `K`. -/
lemma aeval_map_coeffs_eq_aeval {Fql K : Type*} [Field Fql] [Field K] [Algebra Fql K]
    (θ : K) (q : Polynomial Fql) :
    Polynomial.aeval θ (q.map (algebraMap Fql K)) = Polynomial.aeval θ q := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- The `Fql[X] → K` algebra map is evaluation at the image of `X`. -/
lemma algebraMap_poly_eq_aeval_map_X {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    (q : Polynomial Fql) :
    algebraMap (Polynomial Fql) K q =
      Polynomial.aeval (algebraMap (Polynomial Fql) K Polynomial.X)
        (q.map (algebraMap Fql K)) := by
  classical
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      simp only [Polynomial.map_add, map_add, hp, hr]
  | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
      have hmono : (Polynomial.monomial n a : Polynomial Fql) =
          Polynomial.C a * Polynomial.X ^ n := (Polynomial.C_mul_X_pow_eq_monomial).symm
      rw [hmono, map_mul, map_pow, algebraMap_poly_Fql_C]
      simp

/-- Under the compatibility of `θ`-variables, the `Fql[X] → K` algebra map is evaluation
at `θ = algebraMap (RatFunc Fq) K RatFunc.X`. -/
lemma algebraMap_poly_Fql_eq_aeval_map {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (q : Polynomial Fql) :
    algebraMap (Polynomial Fql) K q =
      Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (q.map (algebraMap Fql K)) := by
  rw [algebraMap_poly_eq_aeval_map_X, ← hθeq]

/-- Evaluating a `rename some` multivariate polynomial at a tuple with a `none` value is the
same as evaluating the original polynomial at the `some`-coordinates. -/
lemma aeval_rename_some_option {R K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
    {l : ℕ} (z : Fin l → K) (θ : K) (P : MvPolynomial (Fin l) R) :
    MvPolynomial.aeval (fun o : Option (Fin l) => match o with | none => θ | some a => z a)
      (MvPolynomial.rename (Option.some : Fin l → Option (Fin l)) P) =
      MvPolynomial.aeval z P := by
  rw [MvPolynomial.aeval_rename]
  rfl

/-- Evaluating `conjSubst l g P` in `K` at `θ` agrees with substituting the conjugate-factor
values into `P`. -/
lemma aeval_map_conjSubst_eq_aeval {Fql K : Type*} [Field Fql] [Field K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra Fql K]
    (l : ℕ) (g : Fql[X]) (θ : K) (P : MvPolynomial (Fin l) Fql) :
    Polynomial.aeval θ ((conjSubst (Fq := Fq) l g P).map (algebraMap Fql K)) =
      MvPolynomial.aeval (fun a : Fin l =>
        Polynomial.aeval θ ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))) P := by
  classical
  rw [aeval_map_coeffs_eq_aeval (Fql := Fql), aeval_conjSubst]
  have hf : (fun a : Fin l => Polynomial.aeval θ (conjEntry (Fq := Fq) l g a)) =
      (fun a : Fin l =>
        Polynomial.aeval θ ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))) := by
    funext a
    exact (aeval_map_coeffs_eq_aeval (Fql := Fql) θ (conjEntry (Fq := Fq) l g a)).symm
  rw [← hf]

/-- Mapping `p ∈ Fq[X]` to `Fql[X]` and evaluating at `θ` recovers `p(θ)`. -/
lemma aeval_theta_map_Fq_to_Fql {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fql K] [Algebra Fq Fql] [Algebra (Polynomial Fql) K]
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (p : Fq[X]) :
    Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (((p.map (algebraMap Fq Fql) : Fql[X]).map (algebraMap Fql K) : K[X])) =
      algebraMap Fq[X] K p := by
  classical
  have hθX : algebraMap (RatFunc Fq) K RatFunc.X = algebraMap Fq[X] K Polynomial.X := by
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X]
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
      simp only [Polynomial.map_add, map_add, hp, hr]
  | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
      have hmono : (Polynomial.monomial n a : Fq[X]) =
          Polynomial.C a * Polynomial.X ^ n := (Polynomial.C_mul_X_pow_eq_monomial).symm
      rw [hmono, map_mul, map_pow, ← hFqcompat a, ← hθX]
      simp

/-- Evaluating `orbitDenom` over `K` and over `Fql` at a tuple in `K` gives the same element. -/
lemma aeval_orbitDenom_Fql_eq_K {Fql K : Type*} [Field Fql] [Field K] [Algebra Fql K]
    (l : ℕ) (hl : 0 < l) (e r : ℕ) (z : Fin l → K) :
    (MvPolynomial.aeval (R := K) z (orbitDenom K l hl e r) : K) =
      (MvPolynomial.aeval (R := Fql) z (orbitDenom Fql l hl e r) : K) := by
  classical
  simp only [orbitDenom]
  rw [map_pow, map_pow, map_mul, map_mul, map_prod, map_prod]
  simp only [MvPolynomial.aeval_X]

/-- The conjugate-denominator monomial evaluated at the conjugate entries is integral at `P`. -/
lemma integralAt_aeval_orbitDenom {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fq) K] [Algebra Fql K] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (l : ℕ) (hl : 0 < l) (e r : ℕ) (g : Fql[X]) (θK : K)
    (hθ : IntegralAt P θK)
    (hc : ∀ c : Fql, IntegralAt P (algebraMap Fql K c)) :
    IntegralAt P
      (MvPolynomial.aeval (fun a : Fin l =>
        Polynomial.aeval θK ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
        (orbitDenom K l hl e r)) := by
  classical
  let z : Fin l → K := fun a =>
    Polynomial.aeval θK ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  have hz : ∀ a : Fin l, IntegralAt P (z a) := fun a =>
    integralAt_aeval_map_polynomial (P := P) θK hθ hc (conjEntry (Fq := Fq) l g a)
  have h : MvPolynomial.aeval z (orbitDenom K l hl e r) =
      (z ⟨0, hl⟩ * ∏ a ∈ (Finset.univ : Finset (Fin l)).filter
        (fun a => r ∣ a.1 ∧ a.1 ≠ 0), z a) ^ e := by
    simp only [orbitDenom]
    rw [map_pow, map_mul, map_prod]
    simp only [MvPolynomial.aeval_X]
  rw [h]
  refine integralAt_pow (integralAt_mul (hz ⟨0, hl⟩) (integralAt_prod' _ _ ?_)) e
  intro a ha
  exact hz a

/-- The leading collision coefficient is integral at `P` from integrality of the input
families and the Frobenius condition. -/
lemma integralAt_leadCoeff {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {P : Ideal (integralClosure Fq[X] K)} [P.IsPrime]
    (p m N : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ → ℕ} (bmax : ℕ → ℕ)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (σ : K ≃ₐ[RatFunc Fq] K) (r i ρ : ℕ)
    (hγ : ∀ b ∈ Finset.range (bmax r + 1), ∀ ν ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N))) :
    IntegralAt P (leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ r i ρ) := by
  classical
  unfold leadCoeff
  refine integralAt_sum' _ _ fun b hb => integralAt_sum' _ _ fun h hh => ?_
  split_ifs with hcond
  · exact integralAt_mul (integralAt_pow integralAt_neg_one' h)
      (integralAt_rankJetHf (Fq := Fq) (K := K) p m N P r i b σ hfrob γ c
        (hγ b hb) (hc b hb) h)
  · exact integralAt_zero' (Fq := Fq) (K := K) (P := P)

/-- **Denominator congruence.** At the prime `P` attached to the degree-`N/l` factor
`g` of `π`, the conjugate-denominator monomial `orbitDenom` evaluated at the conjugate entries
in `K` is congruent modulo `P` to `Urank r N ^ p^m` (at `θ`). -/
lemma inPrime_aeval_orbitDenom_sub_Urank_pow
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l N : ℕ) [Fact p.Prime] (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l)
    (hlN : l ∣ N) (r : ℕ) (hr : 0 < r) (hrl : r ∣ l) (hrd : r ∣ N)
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql))
    (hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) ↔ g ∣ h) :
    InPrime P
      (MvPolynomial.aeval
        (fun a : Fin l =>
          Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
            ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
        (orbitDenom K l hl (p ^ m) r) -
      (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ (p ^ m)) := by
  classical
  letI : Finite Fql := Module.finite_of_finite Fq
  haveI : Fintype Fql := Fintype.ofFinite Fql
  let θK : K := algebraMap (RatFunc Fq) K RatFunc.X
  let z : Fin l → K := fun a =>
    Polynomial.aeval θK ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  let Dpoly : Fql[X] :=
    conjSubst (Fq := Fq) l g (orbitDenom Fql l hl (p ^ m) r) -
      (Polynomial.map (algebraMap Fq Fql) (Urank (Fq := Fq) r N)) ^ (p ^ m)
  have hDvd : g ∣ Dpoly :=
    conjSubst_orbitDenom_sub_U_dvd (Fq := Fq) l N r (p ^ m) hl hr hrl hfinrank hlN
      hm hi hd hgirr hgmonic hgdeg hgdvd
  obtain ⟨Q, hQ⟩ := hDvd
  have hθint : IntegralAt P θK := integralAt_theta P
  have hcint : ∀ c : Fql, IntegralAt P (algebraMap Fql K c) :=
    fun c => integralAt_algebraMap_Fql hFqcompat P c
  have hgθ : InPrime P (Polynomial.aeval θK (g.map (algebraMap Fql K))) :=
    (hP_g g).mpr (dvd_refl g)
  have hQint : IntegralAt P (Polynomial.aeval θK (Q.map (algebraMap Fql K))) :=
    integralAt_aeval_map_polynomial (P := P) θK hθint hcint Q
  have hprod : InPrime P
      (Polynomial.aeval θK (g.map (algebraMap Fql K)) *
        Polynomial.aeval θK (Q.map (algebraMap Fql K))) := by
    have h := inPrime_mul_left hQint hgθ
    simpa [mul_comm] using h
  have hmap : Polynomial.aeval θK (Dpoly.map (algebraMap Fql K)) =
      Polynomial.aeval θK (g.map (algebraMap Fql K)) *
        Polynomial.aeval θK (Q.map (algebraMap Fql K)) := by
    rw [show Dpoly = g * Q from hQ, Polynomial.map_mul]
    simp only [map_mul]
  have hEeq : Polynomial.aeval θK
        ((conjSubst (Fq := Fq) l g (orbitDenom Fql l hl (p ^ m) r)).map
          (algebraMap Fql K)) =
      (MvPolynomial.aeval (R := K) z (orbitDenom K l hl (p ^ m) r) : K) := by
    rw [aeval_map_conjSubst_eq_aeval (Fql := Fql) (K := K)]
    change (MvPolynomial.aeval (R := Fql) z (orbitDenom Fql l hl (p ^ m) r) : K) =
      (MvPolynomial.aeval (R := K) z (orbitDenom K l hl (p ^ m) r) : K)
    exact (aeval_orbitDenom_Fql_eq_K (Fql := Fql) (K := K) l hl (p ^ m) r z).symm
  have hUeq : Polynomial.aeval θK
        (((Polynomial.map (algebraMap Fq Fql) (Urank (Fq := Fq) r N)) ^ (p ^ m)).map
          (algebraMap Fql K)) =
      (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ (p ^ m) := by
    rw [Polynomial.map_pow, map_pow (Polynomial.aeval θK)]
    simpa [θK] using congrArg (fun z : K => z ^ (p ^ m))
      (aeval_theta_map_Fq_to_Fql (Fq := Fq) (Fql := Fql) (K := K) hFqcompat
        (Urank (Fq := Fq) r N))
  have hDval : Polynomial.aeval θK (Dpoly.map (algebraMap Fql K)) =
      (MvPolynomial.aeval (R := K) z (orbitDenom K l hl (p ^ m) r) : K) -
        (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ (p ^ m) := by
    dsimp only [Dpoly]
    rw [Polynomial.map_sub]
    simp only [map_sub]
    rw [hEeq, hUeq]
  have hInPrimeD : InPrime P (Polynomial.aeval θK (Dpoly.map (algebraMap Fql K))) := by
    rw [hmap]
    exact hprod
  rw [hDval] at hInPrimeD
  exact hInPrimeD

/-- Elementary field identity used to compare a cleared collision term with the cancellation term once the denominator `E^q` is replaced by `(U^n)^q`. -/
private lemma collision_term_field_identity {K : Type*} [Field K] (E U L : K) (n q : ℕ)
    (hE : E ≠ 0) (hU : U ≠ 0) :
    L ^ q / E ^ q - ((U⁻¹) ^ n * L) ^ q =
      ((U ^ n) ^ q)⁻¹ * ((E ^ q)⁻¹ * (L ^ q * ((U ^ n) ^ q - E ^ q))) := by
  have hUnq : (U ^ n) ^ q ≠ 0 := pow_ne_zero q (pow_ne_zero n hU)
  have hUn_inv : ((U⁻¹) ^ n) ^ q = ((U ^ n) ^ q)⁻¹ := by
    rw [← inv_pow, ← inv_pow]
  rw [mul_pow, hUn_inv]
  field_simp [hE, hUnq]

/-- **Mod-`P` vanishing.** From the cancellation equation at `P` and the
denominator congruence at `θ`, the cleared collision polynomial evaluated at the
conjugate-factor tuple vanishes modulo `P`. -/
lemma inPrime_aeval_normalizedCollisionPolynomial
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l N : ℕ) [Fact p.Prime] [CharP K p]
    (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N)
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) ↔ g ∣ h)
    (hLead : InPrime P (∑ x ∈ topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ,
      ((algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N))⁻¹ ^ (p ^ m) *
        leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ x.1 x.2.1
          (p ^ m * (x.2.2 + 1) -
            firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^
        (p ^ x.2.1))) :
    InPrime P (MvPolynomial.aeval
      (fun o : Option (Fin l) => match o with
        | none => algebraMap (RatFunc Fq) K RatFunc.X
        | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
            ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
      (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ)) := by
  classical
  letI : Finite Fql := Module.finite_of_finite Fq
  haveI : Fintype Fql := Fintype.ofFinite Fql
  let θK : K := algebraMap (RatFunc Fq) K RatFunc.X
  let z : Fin l → K := fun a =>
    Polynomial.aeval θK ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  let J : Finset (ℕ × ℕ × ℕ) :=
    topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ
  let E : ℕ → K := fun r =>
    (MvPolynomial.aeval (R := K) z (orbitDenom K l hl (p ^ m) r) : K)
  let Uinv : ℕ → K := fun r => (algebraMap Fq[X] K (Urank (Fq := Fq) r N))⁻¹
  let L : ℕ → ℕ → ℕ → K := fun r i ρ =>
    leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ r i ρ
  let Qcol : ℕ → K := fun i => p ^ i
  let P0 : MvPolynomial (Fin l) K :=
    normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  let Gs : MvPolynomial (Option (Fin l)) K :=
    collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  have hren : MvPolynomial.aeval
        (fun o : Option (Fin l) => match o with
          | none => θK | some a => z a) Gs =
      MvPolynomial.aeval z P0 := by
    dsimp only [Gs, P0, collisionPolyOption]
    exact aeval_rename_some_option z θK P0
  change InPrime P (MvPolynomial.aeval
    (fun o : Option (Fin l) => match o with | none => θK | some a => z a) Gs)
  rw [hren]
  have hθint : IntegralAt P θK := integralAt_theta P
  have hcint : ∀ c : Fql, IntegralAt P (algebraMap Fql K c) :=
    fun c => integralAt_algebraMap_Fql hFqcompat P c
  have hcong : ∀ r : ℕ, 0 < r → r ∣ l → r ∣ N → InPrime P
      (E r - (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ (p ^ m)) := by
    intro r hr hrl hrd
    have h := inPrime_aeval_orbitDenom_sub_Urank_pow (Fq := Fq) (Fql := Fql) (K := K)
      p m l N hl hfinrank hlN r hr hrl hrd hm hi hd P hθeq hFqcompat hgirr hgmonic
      hgdeg hgdvd hP_g
    simpa only [E, z, θK] using h
  have hUrank_not_mem : ∀ r : ℕ, 0 < r → r ∣ N →
      algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N) ∉ P :=
    fun r hr hrd => algebraMap_Urank_not_mem (Fq := Fq) (K := K) N hN hm hi hd P hPπ r hr hrd
  have hUint : ∀ r : ℕ, 0 < r → r ∣ N →
      IntegralAt P (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) := by
    intro r hr hrd
    exact integralAt_of_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N))
  have hUnotIn : ∀ r : ℕ, 0 < r → r ∣ N →
      ¬ InPrime P (algebraMap Fq[X] K (Urank (Fq := Fq) r N)) := by
    intro r hr hrd
    exact not_inPrime_of_not_mem (P := P)
      (algebraMap Fq[X] (integralClosure Fq[X] K) (Urank (Fq := Fq) r N))
      (hUrank_not_mem r hr hrd)
  have hUnotInPow : ∀ r : ℕ, 0 < r → r ∣ N →
      ¬ InPrime P ((algebraMap Fq[X] K (Urank (Fq := Fq) r N)) ^ (p ^ m)) := by
    intro r hr hrd
    exact not_inPrime_pow_of_not_inPrime (P := P) (hUint r hr hrd) (hUnotIn r hr hrd) (p ^ m)
  have hxmem : ∀ x ∈ J, x.1 ∈ R ∧ x.1 ∣ N ∧ x.1 ∣ l ∧ 0 < x.1 ∧
      x.2.1 ∈ I ∧ x.2.2 ∈ Finset.range (bmax x.1 + 1) := by
    intro x hx
    have hx' := (mem_topCollisionSet (Fq := Fq) (K := K) p m bmax R I γ c σ).mp hx
    obtain ⟨hxall, -, -⟩ := hx'
    obtain ⟨hrR, hiI, hbR⟩ := mem_allTripleSet.mp hxall
    exact ⟨hrR, hRdvd x.1 hrR, hrlR x.1 hrR, hRpos x.1 hrR, hiI, hbR⟩
  have hEint : ∀ x ∈ J, IntegralAt P (E x.1) := by
    intro x hx
    obtain ⟨hrR, hrd, hrl, hrpos, -, -⟩ := hxmem x hx
    have h := integralAt_aeval_orbitDenom (Fq := Fq) (Fql := Fql) (K := K)
      (P := P) l hl (p ^ m) x.1 g θK hθint hcint
    simpa only [E, z] using h
  have hEnotIn : ∀ x ∈ J, ¬ InPrime P (E x.1) := by
    intro x hx hin
    obtain ⟨-, hrd, hrl, hrpos, -, -⟩ := hxmem x hx
    have hsub := inPrime_sub' (P := P) hin (hcong x.1 hrpos hrl hrd)
    have heq : E x.1 - (E x.1 - (algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N)) ^ (p ^ m)) =
        (algebraMap Fq[X] K (Urank (Fq := Fq) x.1 N)) ^ (p ^ m) := by ring
    rw [heq] at hsub
    exact hUnotInPow x.1 hrpos hrd hsub
  have hEne : ∀ x ∈ J, E x.1 ≠ 0 := by
    intro x hx h0
    exact hEnotIn x hx (by rw [h0]; exact inPrime_zero)
  have hDval : ∀ x : ℕ × ℕ × ℕ,
      MvPolynomial.aeval z (collisionDenom p m l hl K x) = E x.1 ^ (p ^ x.2.1) := by
    intro x
    dsimp only [collisionDenom, E]
    rw [map_pow]
  have hz : ∀ y ∈ J, MvPolynomial.aeval z (collisionDenom p m l hl K y) ≠ 0 := by
    intro y hy
    rw [hDval y]
    exact pow_ne_zero _ (hEne y hy)
  have hclear : MvPolynomial.aeval z P0 =
      (∏ y ∈ J, MvPolynomial.aeval z (collisionDenom p m l hl K y)) *
        ∑ x ∈ J, collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x /
          MvPolynomial.aeval z (collisionDenom p m l hl K x) := by
    dsimp only [P0, J]
    exact aeval_normalizedCollisionPolynomial (Fq := Fq) (K := K)
      p m l hl bmax R I γ c σ z hz
  rw [hclear]
  let Scl : K := ∑ x ∈ J, collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x /
    MvPolynomial.aeval z (collisionDenom p m l hl K x)
  let S0 : K := ∑ x ∈ J,
    (Uinv x.1 ^ (p ^ m) *
      L x.1 x.2.1 (p ^ m * (x.2.2 + 1) -
        firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^ (p ^ x.2.1)
  have hS0 : InPrime P S0 := by
    dsimp only [S0, J, Uinv, L]
    exact hLead
  have hScl : InPrime P Scl := by
    have hterm : ∀ x ∈ J, InPrime P
        (collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x /
          MvPolynomial.aeval z (collisionDenom p m l hl K x) -
          (Uinv x.1 ^ (p ^ m) *
            L x.1 x.2.1 (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^ (p ^ x.2.1)) := by
      intro x hx
      rcases x with ⟨r, i, b⟩
      obtain ⟨hrR, hrd, hrl, hrpos, hiI, hbR⟩ := hxmem (r, i, b) hx
      let q : ℕ := p ^ i
      let Er : K := E r
      let U : K := algebraMap Fq[X] K (Urank (Fq := Fq) r N)
      let Ue : K := U ^ (p ^ m)
      let Lx : K := leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ r i
        (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b)
      have hLint : IntegralAt P Lx := by
        exact integralAt_leadCoeff (Fq := Fq) (K := K) (P := P) p m N bmax γ c σ r i
          (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b)
          (fun b' hb' ν ℓ => hγ r hrR i hiI b' hb' ν ℓ)
          (fun b' hb' ν => hc r hrR i hiI b' hb' ν) hfrob
      have hCongE : InPrime P (Er - Ue) := by
        simpa only [Er, Ue, U] using hcong r hrpos hrl hrd
      have hEintr : IntegralAt P Er := hEint (r, i, b) hx
      have hUintr : IntegralAt P U := hUint r hrpos hrd
      have hUeint : IntegralAt P Ue := integralAt_pow hUintr (p ^ m)
      have hPowCong : InPrime P (Er ^ q - Ue ^ q) :=
        inPrime_pow_sub_of_inPrime (P := P) hCongE hEintr hUeint q
      have hUePowNot : ¬ InPrime P (Ue ^ q) := by
        have h := not_inPrime_pow_of_not_inPrime (P := P) hUeint (hUnotInPow r hrpos hrd) q
        simpa only [Ue, U] using h
      have hErPowNot : ¬ InPrime P (Er ^ q) := by
        intro hErP
        have hsub := inPrime_sub' (P := P) hErP hPowCong
        have heq : Er ^ q - (Er ^ q - Ue ^ q) = Ue ^ q := by ring
        rw [heq] at hsub
        exact hUePowNot hsub
      have hErPowInt : IntegralAt P (Er ^ q) := integralAt_pow hEintr q
      have hErPowInvInt : IntegralAt P ((Er ^ q)⁻¹) :=
        integralAt_inv_of_not_inPrime hErPowInt hErPowNot
      have hUePowInt : IntegralAt P (Ue ^ q) := integralAt_pow hUeint q
      have hUePowInvInt : IntegralAt P ((Ue ^ q)⁻¹) :=
        integralAt_inv_of_not_inPrime hUePowInt hUePowNot
      have hE0 : Er ≠ 0 := hEne (r, i, b) hx
      have hU0 : U ≠ 0 := by
        intro h0
        have h0' : (algebraMap Fq[X] K (Urank (Fq := Fq) r N) : K) = 0 := h0
        exact hUnotIn r hrpos hrd (by rw [h0']; exact inPrime_zero)
      have hdiffalg :
          collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ (r, i, b) /
              MvPolynomial.aeval z (collisionDenom p m l hl K (r, i, b)) -
            (Uinv r ^ (p ^ m) *
              L r i (p ^ m * (b + 1) -
                firstJetF (Fq := Fq) (K := K) p m γ c σ r i b)) ^ q =
          (Ue ^ q)⁻¹ * ((Er ^ q)⁻¹ * (Lx ^ q * (Ue ^ q - Er ^ q))) := by
        dsimp only [collisionCoeff, L, Uinv, q, Er, Ue, Lx, U]
        rw [hDval (r, i, b)]
        exact collision_term_field_identity (E r)
          (algebraMap Fq[X] K (Urank (Fq := Fq) r N))
          (leadCoeff (Fq := Fq) (K := K) p m bmax γ c σ r i
            (p ^ m * (b + 1) - firstJetF (Fq := Fq) (K := K) p m γ c σ r i b))
          (p ^ m) (p ^ i) hE0 hU0
      have hpowneg : InPrime P (Ue ^ q - Er ^ q) := by
        simpa only [neg_sub] using inPrime_neg (P := P) hPowCong
      have hA : InPrime P (Lx ^ q * (Ue ^ q - Er ^ q)) :=
        inPrime_mul_left (integralAt_pow hLint q) hpowneg
      have hB : InPrime P ((Er ^ q)⁻¹ * (Lx ^ q * (Ue ^ q - Er ^ q))) :=
        inPrime_mul_left hErPowInvInt hA
      have hC : InPrime P ((Ue ^ q)⁻¹ * ((Er ^ q)⁻¹ * (Lx ^ q * (Ue ^ q - Er ^ q)))) :=
        inPrime_mul_left hUePowInvInt hB
      rw [hdiffalg]
      exact hC
    have hsumdiff : InPrime P (Scl - S0) := by
      have h := inPrime_sum' J (fun x =>
        collisionCoeff (Fq := Fq) (K := K) p m bmax γ c σ x /
          MvPolynomial.aeval z (collisionDenom p m l hl K x) -
          (Uinv x.1 ^ (p ^ m) *
            L x.1 x.2.1 (p ^ m * (x.2.2 + 1) -
              firstJetF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)) ^ (p ^ x.2.1))
        hterm
      simpa only [Scl, S0, Finset.sum_sub_distrib] using h
    have hsum := inPrime_add (P := P) hsumdiff hS0
    have heq : (Scl - S0) + S0 = Scl := by ring
    rwa [heq] at hsum
  have hprodint : IntegralAt P
      (∏ y ∈ J, MvPolynomial.aeval z (collisionDenom p m l hl K y)) := by
    refine integralAt_prod' J _ fun y hy => ?_
    rw [hDval y]
    exact integralAt_pow (hEint y hy) _
  exact inPrime_mul_left hprodint hScl

/-- If the norm identity over `Fql[θ]` holds and the collision polynomial has no `θ`-variable
coefficients, then `G'` itself has no `none`-coefficients. -/
lemma noNone_coeff_of_norm_eq {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    {l : ℕ} (d : Polynomial Fql)
    (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (Gs : MvPolynomial (Option (Fin l)) K)
    (hno_gs : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → Gs.coeff μ = 0)
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K) Gs) :
    ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0 := by
  classical
  have hinj : Function.Injective (algebraMap (Polynomial Fql) K) := by
    intro a b hab
    rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K a,
      IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K b] at hab
    exact IsFractionRing.injective (Polynomial Fql) (RatFunc Fql)
      ((algebraMap (RatFunc Fql) K).injective hab)
  have hC_no : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (m : Option (Fin l) →₀ ℕ), m none ≠ 0 →
      (MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
        MvPolynomial.map (τ : K →+* K) Gs).coeff m = 0 := by
    intro τ m hm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hno_gs m hm, map_zero, mul_zero]
  have hmulNo : ∀ (A B : MvPolynomial (Option (Fin l)) K),
      (∀ m, m none ≠ 0 → A.coeff m = 0) →
      (∀ m, m none ≠ 0 → B.coeff m = 0) →
      ∀ m, m none ≠ 0 → (A * B).coeff m = 0 := by
    intro A B hA hB m hm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 none = 0
    · have h2 : x.2 none ≠ 0 := by
        intro h2
        apply hm
        rw [← hxsum]
        simp only [Finsupp.add_apply, h1, h2, add_zero]
      rw [hB x.2 h2, mul_zero]
    · rw [hA x.1 h1, zero_mul]
  have hprodNo : ∀ s : Finset (K ≃ₐ[RatFunc Fql] K),
      ∀ m : Option (Fin l) →₀ ℕ, m none ≠ 0 →
        (∏ τ ∈ s, MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K) Gs).coeff m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro m hm
        simp only [Finset.prod_empty]
        rw [MvPolynomial.coeff_one]
        split_ifs with h0
        · subst h0; simp at hm
        · rfl
    | insert a s ha ih =>
        intro m hm
        rw [Finset.prod_insert ha]
        exact hmulNo _ _ (hC_no a) ih m hm
  intro m hm
  have hcoeff := congrArg (fun Q : MvPolynomial (Option (Fin l)) K => Q.coeff m) hnorm
  rw [MvPolynomial.coeff_map, hprodNo Finset.univ m hm] at hcoeff
  exact hinj (by simpa using hcoeff)

/-- A multivariate polynomial over `K` whose coefficients are integral over `R` evaluates at
integral coordinates to an integral element. -/
lemma isIntegral_mv_aeval_of_coeffs {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {σ : Type*} (t : σ → K) (Q : MvPolynomial σ K)
    (hQ : ∀ μ, IsIntegral R (Q.coeff μ))
    (ht : ∀ o, IsIntegral R (t o)) :
    IsIntegral R (MvPolynomial.aeval t Q) := by
  classical
  rw [MvPolynomial.as_sum Q, map_sum]
  refine IsIntegral.sum _ fun μ hμ => ?_
  rw [MvPolynomial.aeval_monomial]
  have hmap : IsIntegral R ((algebraMap K K) (Q.coeff μ)) := by
    simpa using hQ μ
  refine IsIntegral.mul hmap ?_
  rw [Finsupp.prod]
  exact IsIntegral.prod _ fun o ho => IsIntegral.pow (ht o) _

/-- The denominator-cleared norm factor `d · τ(Gs(θ, ·))` is integral at `P`. -/
lemma integralAt_norm_factor_aeval {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    {l : ℕ} {g : Fql[X]}
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    (d : Polynomial Fql) (Gs : MvPolynomial (Option (Fin l)) K)
    (hint : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
      IsIntegral (Polynomial Fql)
        (algebraMap (Polynomial Fql) K d * τ (Gs.coeff μ)))
    (τ : K ≃ₐ[RatFunc Fql] K) :
    IntegralAt P (algebraMap (Polynomial Fql) K d *
      τ (MvPolynomial.aeval
        (fun o : Option (Fin l) => match o with
          | none => algebraMap (RatFunc Fq) K RatFunc.X
          | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
              ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))) Gs)) := by
  classical
  let θ : K := algebraMap (RatFunc Fq) K RatFunc.X
  let tup : Option (Fin l) → K := fun o => match o with
    | none => algebraMap (RatFunc Fq) K RatFunc.X
    | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))
  have hτθ : τ θ = θ := by
    dsimp only [θ]
    rw [← hθeq]
    rw [IsScalarTower.algebraMap_apply (Polynomial Fql) (RatFunc Fql) K Polynomial.X]
    exact τ.commutes _
  have hfix : ∀ o, τ (tup o) = tup o := by
    intro o
    cases o with
    | none => exact hτθ
    | some a =>
        dsimp only [tup]
        exact algEquiv_fix_polynomial_aeval (Fql := Fql) (K := K) τ θ hτθ
          (conjEntry (Fq := Fq) l g a)
  have hfixEval : τ (MvPolynomial.aeval tup Gs) =
      MvPolynomial.aeval tup (MvPolynomial.map (τ : K →+* K) Gs) :=
    (aeval_map_algEquiv_fix (Fql := Fql) (K := K) l τ tup hfix Gs).symm
  let Qτ : MvPolynomial (Option (Fin l)) K :=
    MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
      MvPolynomial.map (τ : K →+* K) Gs
  have hyEq : algebraMap (Polynomial Fql) K d * τ (MvPolynomial.aeval tup Gs) =
      MvPolynomial.aeval tup Qτ := by
    rw [hfixEval]
    dsimp only [Qτ]
    rw [map_mul, MvPolynomial.aeval_C]
    simp only [Algebra.algebraMap_self_apply]
  have hQcoeff : ∀ μ, IsIntegral (Polynomial Fql) (Qτ.coeff μ) := by
    intro μ
    dsimp only [Qτ]
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    exact hint τ μ
  have htuple_int : ∀ o : Option (Fin l), IsIntegral (Polynomial Fql) (tup o) := by
    intro o
    cases o with
    | none =>
        change IsIntegral (Polynomial Fql) θ
        rw [show θ = algebraMap (Polynomial Fql) K Polynomial.X from hθeq.symm]
        exact isIntegral_algebraMap
    | some a =>
        dsimp only [tup, θ]
        have hq := algebraMap_poly_Fql_eq_aeval_map (Fql := Fql) (K := K) (Fq := Fq)
          hθeq (conjEntry (Fq := Fq) l g a)
        rw [← hq]
        exact isIntegral_algebraMap
  have hIntFql : IsIntegral (Polynomial Fql) (MvPolynomial.aeval tup Qτ) :=
    isIntegral_mv_aeval_of_coeffs tup Qτ hQcoeff htuple_int
  have hintP : IntegralAt P (MvPolynomial.aeval tup Qτ) :=
    integralAt_of_isIntegral_poly_Fql (Fql := Fql) (K := K) (P := P) hFqcompat hθeq hIntFql
  rwa [← hyEq] at hintP

/-- Divisibility of the norm collision polynomial at a prime `P` attached to the
degree-`N/l` factor `g` of `π`.  From the leading cancellation equation at `P`, the denominator congruence, the clearing identity, and the norm/specialization identity,
one obtains `g ∣ evalConj l G g`.  The place hypothesis `hP_g` records that `P` corresponds to
the factor `g` (i.e. contraction of `P` to `Fql[θ]` is generated by `g`). -/
theorem g_dvd_evalConj_of_leading_collision
    {Fql K : Type*} [Field Fql] [Field K]
    [Algebra (RatFunc Fql) K] [Algebra Fql K] [IsScalarTower Fql (RatFunc Fql) K]
    [Algebra (Polynomial Fql) K] [IsScalarTower (Polynomial Fql) (RatFunc Fql) K]
    [FiniteDimensional (RatFunc Fql) K] [IsGalois (RatFunc Fql) K]
    [Fintype (K ≃ₐ[RatFunc Fql] K)]
    [Algebra (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] [IsGalois (RatFunc Fq) K]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p m l N : ℕ) [Fact p.Prime] [CharP K p]
    (hl : 0 < l) (hfinrank : Module.finrank Fq Fql = l) (hlN : l ∣ N)
    (hN : 1 ≤ N) (hdiv : p ^ m ∣ Fintype.card Fq ^ N)
    {n : ℕ → ℕ} (bmax : ℕ → ℕ) (R I : Finset ℕ)
    (hRpos : ∀ r ∈ R, 0 < r) (hrlR : ∀ r ∈ R, r ∣ l) (hRdvd : ∀ r ∈ R, r ∣ N)
    (P : Ideal (integralClosure Fq[X] K)) [P.IsPrime]
    {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π) (hd : π.natDegree = N)
    (hPπ : P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π})
    (hunram : algebraMap Fq[X] (integralClosure Fq[X] K) π ∉ P ^ 2)
    (σ : K ≃ₐ[RatFunc Fq] K)
    (hfrob : ∀ y : K, IntegralAt P y → InPrime P (σ y - y ^ (Fintype.card Fq ^ N)))
    (a c : (r : ℕ) → ℕ → ℕ → Fin (n r) → K)
    (γ : (r : ℕ) → ℕ → ℕ → Fin (n r) → ℕ → K)
    (ha : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      a r i b ν = ∑ ℓ ∈ Finset.range (p ^ m),
        γ r i b ν ℓ ^ (p ^ m) * (algebraMap (RatFunc Fq) K RatFunc.X) ^ ℓ)
    (hγ : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν, ∀ ℓ,
      IntegralAt P (γ r i b ν ℓ))
    (hc : ∀ r ∈ R, ∀ i ∈ I, ∀ b ∈ Finset.range (bmax r + 1), ∀ ν,
      IntegralAt P (c r i b ν))
    (hint : IntegralAt P (∑ r ∈ R.filter (fun r => r ∣ N), ∑ i ∈ I,
      (∑ b ∈ Finset.range (bmax r + 1),
        (algebraMap (RatFunc Fq) K (dRankHasse (Fq := Fq) r N b)) ^ (p ^ m) *
        ∑ ν : Fin (n r), a r i b ν * c r i b ν ^ (Fintype.card Fq ^ N)) ^ (p ^ i)))
    (hact : ∃ x ∈ allTripleSet bmax R I,
      activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2)
    (hTopActive : ∀ x ∈ allTripleSet bmax R I,
      ¬ activeF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 →
      poleWeightF (Fq := Fq) (K := K) p m γ c σ x.1 x.2.1 x.2.2 <
        (allTripleSet bmax R I).sup
          (fun y => poleWeightF (Fq := Fq) (K := K) p m γ c σ y.1 y.2.1 y.2.2))
    {g : Fql[X]} (hgirr : Irreducible g) (hgmonic : g.Monic)
    (hgdeg : g.natDegree = N / l) (hgdvd : g ∣ π.map (algebraMap Fq Fql))
    (d : Polynomial Fql) (G' : MvPolynomial (Option (Fin l)) (Polynomial Fql))
    (G : MvPolynomial (Option (Fin l)) Fql)
    (hGdecomp : G = clearedNormPolynomial (Fql := Fql) l G')
    (hnorm : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K)
            (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))
    (hcoeff_int : ∀ (τ : K ≃ₐ[RatFunc Fql] K) (μ : Option (Fin l) →₀ ℕ),
      IsIntegral (Polynomial Fql)
        (algebraMap (Polynomial Fql) K d * τ (
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ).coeff μ)))
    (hθeq : algebraMap (Polynomial Fql) K Polynomial.X =
      algebraMap (RatFunc Fq) K RatFunc.X)
    (hFqcompat : ∀ a : Fq, algebraMap Fql K (algebraMap Fq Fql a) =
      algebraMap Fq[X] K (Polynomial.C a))
    (hP_g : ∀ h : Fql[X],
      InPrime P (Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
        (h.map (algebraMap Fql K))) ↔ g ∣ h) :
    g ∣ evalConj (Fq := Fq) l G g := by
  classical
  obtain ⟨-, -, hLead⟩ :=
    leading_collision_fixed (Fq := Fq) (K := K) p m N hN hdiv hm hi hd P hPπ hunram
      σ hfrob R hRpos hRdvd n bmax I a c γ ha hγ hc hint hact hTopActive
  let P0 : MvPolynomial (Fin l) K :=
    normalizedCollisionPolynomial (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  let Gs : MvPolynomial (Option (Fin l)) K :=
    collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ
  have hno_gs : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → Gs.coeff μ = 0 := by
    intro μ hμ
    dsimp only [Gs, collisionPolyOption]
    exact noNone_rename_some P0 μ hμ
  have hnorm' : MvPolynomial.map (algebraMap (Polynomial Fql) K) G' =
      ∏ τ : K ≃ₐ[RatFunc Fql] K,
        MvPolynomial.C (algebraMap (Polynomial Fql) K d) *
          MvPolynomial.map (τ : K →+* K) Gs := by
    simpa only [Gs] using hnorm
  have hno : ∀ μ : Option (Fin l) →₀ ℕ, μ none ≠ 0 → G'.coeff μ = 0 :=
    noNone_coeff_of_norm_eq (Fql := Fql) (K := K) (l := l) d G' Gs hno_gs hnorm'
  have hEvalP : InPrime P (MvPolynomial.aeval
      (fun o : Option (Fin l) => match o with
        | none => algebraMap (RatFunc Fq) K RatFunc.X
        | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
            ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K))) Gs) := by
    exact inPrime_aeval_normalizedCollisionPolynomial (Fq := Fq) (Fql := Fql) (K := K)
      p m l N hl hfinrank hlN hN hdiv bmax R I hRpos hrlR hRdvd P a c γ hγ hc
      hm hi hd hPπ hunram σ hfrob hgirr hgmonic hgdeg hgdvd hθeq hFqcompat hP_g hLead
  have hdint : IntegralAt P (algebraMap (Polynomial Fql) K d) :=
    integralAt_of_isIntegral_poly_Fql (Fql := Fql) (K := K) (P := P) hFqcompat hθeq
      (isIntegral_algebraMap (R := Polynomial Fql) (A := K) (x := d))
  have hfacint : ∀ τ : K ≃ₐ[RatFunc Fql] K,
      IntegralAt P (algebraMap (Polynomial Fql) K d *
        τ (MvPolynomial.aeval
          (fun o : Option (Fin l) => match o with
            | none => algebraMap (RatFunc Fq) K RatFunc.X
            | some a => Polynomial.aeval (algebraMap (RatFunc Fq) K RatFunc.X)
                ((conjEntry (Fq := Fq) l g a).map (algebraMap Fql K)))
          (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ))) := by
    intro τ
    exact integralAt_norm_factor_aeval (Fql := Fql) (K := K) (Fq := Fq)
      hθeq hFqcompat P d
      (collisionPolyOption (Fq := Fq) (K := K) p m l hl bmax R I γ c σ)
      hcoeff_int τ
  exact dvd_evalConj_of_inPrime_aeval (Fq := Fq) (Fql := Fql) (K := K)
    p m l hl bmax R I γ c σ d G' G P g hGdecomp hnorm hno hθeq hdint
    (by simpa only [Gs] using hEvalP) hfacint (fun h hh => (hP_g h).mp hh)


end CarlitzAxSchanuel
