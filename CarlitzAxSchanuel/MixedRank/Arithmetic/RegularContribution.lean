module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count

@[expose] public section

set_option warningAsError false

/-!
# Regular derivative-fiber contribution to the uniform bad-factor count

Counts coefficient tables of monic irreducible degree-`v` polynomials `g` with nonzero evaluated
conjugate polynomial and `g ∣ evalConj l G g`. The bound is the regular term of
`s3f6a_bad_factor_count`: `C * q^(l * v - ceil(v / p))`.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

noncomputable def s3f6aRegularTablePairEquiv {v l : ℕ} (hl : 0 < l) :
    (Fin v → Fin l → Fq) ≃
      (Polynomial.degreeLT Fq v × (Fin (l - 1) → Polynomial.degreeLT Fq v)) := by
  let e0 : (Fin v → Fq) ≃ Polynomial.degreeLT Fq v :=
    (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  let etail : (Fin (l - 1) → Fin v → Fq) ≃
      (Fin (l - 1) → Polynomial.degreeLT Fq v) := {
    toFun := fun u j => (Polynomial.degreeLTEquiv Fq v).symm (u j)
    invFun := fun u j => Polynomial.degreeLTEquiv Fq v (u j)
    left_inv := by intro u; funext j; exact (Polynomial.degreeLTEquiv Fq v).apply_symm_apply (u j)
    right_inv := by intro u; funext j; exact (Polynomial.degreeLTEquiv Fq v).symm_apply_apply (u j) }
  exact (s3f6aTableProductEquiv (Fq := Fq) hl).trans (Equiv.prodCongr e0 etail)

/-- The first degree-bounded coordinate is the coefficient row at basis index zero. -/
private theorem s3f6aRegularTablePair_coordinate_zero {v l : ℕ} (hl : 0 < l)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    s3f6aCoordinatePolynomial
      ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u)) ⟨0, hl⟩ = b := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · rw [s3f6aCoordinatePolynomial_coeff _ _ n hn]
    have htable := s3f6a_tableProductEquiv_symm_zero (Fq := Fq) hl
      ((Polynomial.degreeLTEquiv Fq v) b) (fun j => Polynomial.degreeLTEquiv Fq v (u j))
      ⟨n, hn⟩
    simpa [s3f6aRegularTablePairEquiv, Polynomial.degreeLTEquiv] using htable
  · have hv : v ≤ n := Nat.le_of_not_gt hn
    rw [s3f6aCoordinatePolynomial_coeff_eq_zero _ _ n hv]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp b.property) (by exact_mod_cast hv))).symm

/-- Every tail coordinate is the corresponding remaining coefficient row. -/
private theorem s3f6aRegularTablePair_coordinate_succ {v l : ℕ} (hl : 0 < l)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v)
    (j : Fin (l - 1)) :
    s3f6aCoordinatePolynomial
      ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u))
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ) = u j := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · rw [s3f6aCoordinatePolynomial_coeff _ _ n hn]
    have htable := s3f6a_tableProductEquiv_symm_succ (Fq := Fq) hl
      ((Polynomial.degreeLTEquiv Fq v) b)
      (fun i => Polynomial.degreeLTEquiv Fq v (u i)) ⟨n, hn⟩ j
    simpa [s3f6aRegularTablePairEquiv, Polynomial.degreeLTEquiv] using htable
  · have hv : v ≤ n := Nat.le_of_not_gt hn
    rw [s3f6aCoordinatePolynomial_coeff_eq_zero _ _ n hv]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (u j).property) (by exact_mod_cast hv))).symm

/-- Derivative of a monic table polynomial in the `(b,u)` parameterization. -/
private theorem s3f6aRegularTablePair_derivative {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] {v l : ℕ} (hl : 0 < l) (hv : 0 < v)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    Polynomial.derivative (s3f6aMonicOfTable (Fq := Fq) e
        ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u))) =
      Polynomial.map (algebraMap Fq Fql)
          (Polynomial.derivative (b : Polynomial Fq)) +
        Polynomial.C (v : Fql) * Polynomial.X ^ (v - 1) +
          ∑ j : Fin (l - 1), Polynomial.C
              (e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)) *
            Polynomial.map (algebraMap Fq Fql)
              (Polynomial.derivative (u j : Polynomial Fq)) := by
  classical
  rw [s3f6aMonicOfTable, s3f6a_derivative_lower]
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin ((l - 1) + 1) ≃ Fin l := (Fin.castOrderIso h).toEquiv
  let term : Fin l → Polynomial Fql := fun i =>
    Polynomial.C (e i) * Polynomial.map (algebraMap Fq Fql)
      (Polynomial.derivative
        (s3f6aCoordinatePolynomial
          ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u)) i))
  have hsum : (∑ i : Fin l, term i) =
      term ⟨0, hl⟩ + ∑ j : Fin (l - 1), term (Fin.cast h j.succ) := by
    calc
      _ = ∑ i : Fin ((l - 1) + 1), term (q i) := (Equiv.sum_comp q term).symm
      _ = term (q 0) + ∑ j : Fin (l - 1), term (q j.succ) := Fin.sum_univ_succ _
      _ = term ⟨0, hl⟩ + ∑ j : Fin (l - 1), term (Fin.cast h j.succ) := by
        have hq0 : q 0 = ⟨0, hl⟩ := by apply Fin.ext; rfl
        rw [hq0]
        congr 1
  rw [show (∑ i : Fin l,
      Polynomial.C (e i) * Polynomial.map (algebraMap Fq Fql)
        (Polynomial.derivative
          (s3f6aCoordinatePolynomial
            ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u)) i))) =
        ∑ i : Fin l, term i by rfl, hsum]
  simp only [term, s3f6aRegularTablePair_coordinate_zero,
    s3f6aRegularTablePair_coordinate_succ, he0, Polynomial.C_1, one_mul]
  ring

/-- The non-derivative conjugate entries depend only on the tail parameter `u`. -/
private theorem s3f6aRegularTablePair_twist_difference_eq {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (hl : 0 < l) (e : Module.Basis (Fin l) Fq Fql)
    (he0 : e ⟨0, hl⟩ = 1) (a : ℕ)
    (b b' : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    frobTwistPoly (Fq := Fq) a
        (s3f6aMonicOfTable (Fq := Fq) e
          ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u))) -
          s3f6aMonicOfTable (Fq := Fq) e
            ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u)) =
    frobTwistPoly (Fq := Fq) a
        (s3f6aMonicOfTable (Fq := Fq) e
          ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b', u))) -
          s3f6aMonicOfTable (Fq := Fq) e
            ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b', u)) := by
  classical
  simp only [s3f6aMonicOfTable]
  rw [s3f6a_twist_difference, s3f6a_twist_difference]
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin ((l - 1) + 1) ≃ Fin l := (Fin.castOrderIso h).toEquiv
  let c := (s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u)
  let c' := (s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b', u)
  let term (z : Fin v → Fin l → Fq) (i : Fin l) : Polynomial Fql :=
    Polynomial.C ((e i) ^ (Fintype.card Fq ^ a) - e i) *
      Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial z i)
  have hsplit (z : Fin _ → Fin l → Fq) :
      (∑ i : Fin l, term z i) =
        term z ⟨0, hl⟩ + ∑ j : Fin (l - 1), term z (Fin.cast h j.succ) := by
    calc
      _ = ∑ i : Fin ((l - 1) + 1), term z (q i) := (Equiv.sum_comp q (term z)).symm
      _ = term z (q 0) + ∑ j : Fin (l - 1), term z (q j.succ) := Fin.sum_univ_succ _
      _ = term z ⟨0, hl⟩ + ∑ j : Fin (l - 1), term z (Fin.cast h j.succ) := by
        have hq0 : q 0 = ⟨0, hl⟩ := by apply Fin.ext; rfl
        rw [hq0]
        congr 1
  rw [show (∑ i : Fin l, Polynomial.C ((e i) ^ (Fintype.card Fq ^ a) - e i) *
      Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c i)) =
      ∑ i : Fin l, term c i by rfl,
    show (∑ i : Fin l, Polynomial.C ((e i) ^ (Fintype.card Fq ^ a) - e i) *
      Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c' i)) =
      ∑ i : Fin l, term c' i by rfl,
    hsplit c, hsplit c']
  simp [term, c, c', s3f6aRegularTablePair_coordinate_zero,
    s3f6aRegularTablePair_coordinate_succ, he0]

/-- The evaluated conjugate polynomial is constant on each derivative-and-tail fiber. -/
private theorem s3f6aRegular_evalConj_eq_of_params {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (hl : 0 < l) (hv : 0 < v)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql)
    (b b' : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v)
    (hdb : Polynomial.derivative (b : Polynomial Fq) =
      Polynomial.derivative (b' : Polynomial Fq)) :
    evalConj (Fq := Fq) l G
        (s3f6aMonicOfTable (Fq := Fq) e
          ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u))) =
    evalConj (Fq := Fq) l G
        (s3f6aMonicOfTable (Fq := Fq) e
          ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b', u))) := by
  classical
  let g := s3f6aMonicOfTable (Fq := Fq) e
    ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b, u))
  let g' := s3f6aMonicOfTable (Fq := Fq) e
    ((s3f6aRegularTablePairEquiv (Fq := Fq) hl).symm (b', u))
  have hderiv : Polynomial.derivative g = Polynomial.derivative g' := by
    calc
      _ = Polynomial.map (algebraMap Fq Fql) (Polynomial.derivative (b : Polynomial Fq)) +
          Polynomial.C (v : Fql) * Polynomial.X ^ (v - 1) +
          ∑ j : Fin (l - 1), Polynomial.C
            (e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)) *
            Polynomial.map (algebraMap Fq Fql) (Polynomial.derivative (u j : Polynomial Fq)) :=
          s3f6aRegularTablePair_derivative hl hv e he0 b u
      _ = Polynomial.map (algebraMap Fq Fql) (Polynomial.derivative (b' : Polynomial Fq)) +
          Polynomial.C (v : Fql) * Polynomial.X ^ (v - 1) +
          ∑ j : Fin (l - 1), Polynomial.C
            (e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)) *
            Polynomial.map (algebraMap Fq Fql) (Polynomial.derivative (u j : Polynomial Fq)) := by
          rw [hdb]
      _ = Polynomial.derivative g' :=
          (s3f6aRegularTablePair_derivative hl hv e he0 b' u).symm
  have hentry (i : Fin l) : conjEntry (Fq := Fq) l g i = conjEntry (Fq := Fq) l g' i := by
    by_cases hi : i.1 = 0
    · simp [conjEntry, hi, hderiv]
    · have htwist := s3f6aRegularTablePair_twist_difference_eq
        (Fq := Fq) (Fql := Fql) hl e he0 i.1 b b' u
      simpa [conjEntry, hi, g, g'] using htwist
  have hfun : (fun o : Option (Fin l) =>
      match o with
      | none => (Polynomial.X : Polynomial Fql)
      | some i => conjEntry (Fq := Fq) l g i) =
      (fun o : Option (Fin l) =>
      match o with
      | none => (Polynomial.X : Polynomial Fql)
      | some i => conjEntry (Fq := Fq) l g' i) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact hentry i
  unfold evalConj
  exact congrArg (fun f : Option (Fin l) → Polynomial Fql => MvPolynomial.aeval f G) hfun

/-- Substituting polynomials of degree at most `v` into an `MvPolynomial` multiplies its
total degree by at most `v`. -/
private theorem s3f6a_natDegree_eval₂_le_totalDegree_mul {σ : Type*} {Fql : Type*}
    [Field Fql] (P : MvPolynomial σ Fql) (x : σ → Polynomial Fql) (v : ℕ)
    (hx : ∀ i, (x i).natDegree ≤ v) :
    (MvPolynomial.eval₂ (algebraMap Fql (Polynomial Fql)) x P).natDegree ≤ P.totalDegree * v := by
  classical
  let term (d : σ →₀ ℕ) : Polynomial Fql :=
    algebraMap Fql (Polynomial Fql) (P.coeff d) *
      ∏ i ∈ d.support, x i ^ d i
  have hterm (d : σ →₀ ℕ) (hd : d ∈ P.support) :
      (term d).natDegree ≤ P.totalDegree * v := by
    have hcoeff : (algebraMap Fql (Polynomial Fql) (P.coeff d)).natDegree ≤ 0 := by simp
    have hprod : (∏ i ∈ d.support, x i ^ d i).natDegree ≤
        (∑ i ∈ d.support, d i) * v := by
      calc
        _ ≤ ∑ i ∈ d.support, (x i ^ d i).natDegree :=
          Polynomial.natDegree_prod_le d.support (fun i => x i ^ d i)
        _ ≤ ∑ i ∈ d.support, d i * v := by
          apply Finset.sum_le_sum
          intro i hi
          exact (Polynomial.natDegree_pow_le.trans
            (Nat.mul_le_mul_left (d i) (hx i)))
        _ = (∑ i ∈ d.support, d i) * v := by rw [Finset.sum_mul]
    have hsum : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree]
      have hdegsum : (∑ i ∈ d.support, d i) = d.sum (fun _ n => n) := by
        simp [Finsupp.sum]
      rw [hdegsum]
      exact Finset.le_sup (α := ℕ) (β := σ →₀ ℕ) (s := P.support)
        (f := fun m => m.sum (fun _ n => n)) hd
    calc
      _ ≤ (algebraMap Fql (Polynomial Fql) (P.coeff d)).natDegree +
          (∏ i ∈ d.support, x i ^ d i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + (∑ i ∈ d.support, d i) * v := Nat.add_le_add hcoeff hprod
      _ ≤ P.totalDegree * v := by nlinarith [Nat.mul_le_mul_right v hsum]
  rw [MvPolynomial.eval₂_eq]
  refine (Polynomial.natDegree_sum_le P.support term).trans ?_
  rw [Finset.fold_max_le]
  constructor
  · omega
  · intro d hd
    exact hterm d hd

/-- Degree in `θ` of `evalConj` grows at most linearly with the degree of its monic input. -/
private theorem s3f6aRegular_evalConj_natDegree_le {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l v : ℕ) (hv : 0 < v) (G : MvPolynomial (Option (Fin l)) Fql)
    (g : Polynomial Fql) (hg0 : g ≠ 0) (hg : g.natDegree = v) :
    (evalConj (Fq := Fq) l G g).natDegree ≤ G.totalDegree * v := by
  classical
  let x : Option (Fin l) → Polynomial Fql := fun o =>
    match o with
    | none => Polynomial.X
    | some i => conjEntry (Fq := Fq) l g i
  have hx (o : Option (Fin l)) : (x o).natDegree ≤ v := by
    cases o with
    | none =>
      simp [x]
      omega
    | some i =>
      by_cases hi : i.1 = 0
      · simp only [x, conjEntry, hi]
        calc
          (Polynomial.derivative g).natDegree ≤ g.natDegree - 1 :=
            Polynomial.natDegree_derivative_le _
          _ = v - 1 := by rw [hg]
          _ ≤ v := Nat.sub_le _ _
      · have htwist : (frobTwistPoly (Fq := Fq) i.1 g).natDegree ≤ v := by
          by_cases hg0' : g = 0
          · simp [frobTwistPoly, hg0']
          · let ψ : Fql ≃ₐ[Fq] Fql :=
              (FiniteField.frobeniusAlgEquivOfAlgebraic Fq Fql) ^ i.1
            have hmap : (frobTwistPoly (Fq := Fq) i.1 g).natDegree = g.natDegree := by
              simpa [frobTwistPoly, ψ] using
                Polynomial.natDegree_map_eq_of_injective ψ.injective g
            rw [hmap, hg]
        simp only [x, conjEntry, hi]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le htwist (Nat.le_of_eq hg))
  rw [evalConj, MvPolynomial.aeval_def]
  exact s3f6a_natDegree_eval₂_le_totalDegree_mul G x v hx

/-- The coefficient-table reconstruction is injective. -/
private theorem s3f6aRegular_monicOfTable_injective {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] {v l : ℕ} (e : Module.Basis (Fin l) Fq Fql) :
    Function.Injective (s3f6aMonicOfTable (Fq := Fq) e :
      (Fin v → Fin l → Fq) → Polynomial Fql) := by
  intro c d h
  let mc : Polynomial.MonicDegreeEq Fql v :=
    Polynomial.MonicDegreeEq.mk (s3f6aMonicOfTable (Fq := Fq) e c)
      (s3f6aMonicOfTable_monic e c) (s3f6aMonicOfTable_natDegree e c)
  let md : Polynomial.MonicDegreeEq Fql v :=
    Polynomial.MonicDegreeEq.mk (s3f6aMonicOfTable (Fq := Fq) e d)
      (s3f6aMonicOfTable_monic e d) (s3f6aMonicOfTable_natDegree e d)
  have hmd : mc = md := by
    apply Subtype.ext
    exact h
  have htable := congrArg (monicLowerCoeffTable (Fq := Fq) l v e) hmd
  rw [s3f6aMonicOfTable_table, s3f6aMonicOfTable_table] at htable
  exact htable

/-- Union bound over a finite family of sets with a uniform cardinality bound. -/
private lemma s3f6aRegular_ncard_biUnion_le_mul {ι α : Type*} (t : Set ι)
    (ht : t.Finite) (s : ι → Set α) (M : ℕ)
    (hM : ∀ i ∈ t, (s i).ncard ≤ M) : (⋃ i ∈ t, s i).ncard ≤ t.ncard * M := by
  classical
  refine (Set.Finite.ncard_biUnion_le ht s).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ ht, Set.ncard_eq_toFinset_card t ht]
  calc
    ∑ i ∈ ht.toFinset, (s i).ncard ≤ ∑ _i ∈ ht.toFinset, M :=
      Finset.sum_le_sum fun i hi => hM i (ht.mem_toFinset.mp hi)
    _ = ht.toFinset.card * M := by simp

/-- Regular nonzero-evaluation bad factors: the number of coefficient tables
`c` whose monic degree-`v` polynomial `g = s3f6aMonicOfTable e c` is irreducible of degree `v`,
satisfies `evalConj l G g ≠ 0`, and divides `evalConj l G g`, is bounded by
`C * q^(l * v - ceil(v / p))` with `C` independent of `v`. -/
theorem s3f6a_regular_contribution {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p l : ℕ) [Fact p.Prime] (hp : p = ringChar Fq) (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql) (hG : G ≠ 0) :
    ∃ C : ℕ, ∀ v : ℕ, 0 < v →
      ({c : Fin v → Fin l → Fq |
          let g : Fql[X] := s3f6aMonicOfTable (Fq := Fq) e c
          Irreducible g ∧ g.natDegree = v ∧
            evalConj (Fq := Fq) l G g ≠ 0 ∧
            g ∣ evalConj (Fq := Fq) l G g} :
        Set (Fin v → Fin l → Fq)).ncard ≤
        C * (Fintype.card Fq) ^ (l * v - (v + p - 1) / p) := by
  classical
  refine ⟨G.totalDegree, ?_⟩
  intro v hv
  let B := Polynomial.degreeLT Fq v
  let U := Fin (l - 1) → B
  let CTab := Fin v → Fin l → Fq
  let pairE := s3f6aRegularTablePairEquiv (Fq := Fq) (v := v) hl
  let R : Set (Polynomial Fq) := Set.range
    (fun b : B => Polynomial.derivative (b : Polynomial Fq))
  let RType := {d : Polynomial Fq // d ∈ R}
  let Y := {y : Polynomial Fq × U // y.1 ∈ R}
  let baseB (y : Y) : B := Classical.choose y.property
  have hbaseB (y : Y) :
      Polynomial.derivative (baseB y : Polynomial Fq) = y.1.1 := by
    exact Classical.choose_spec y.property
  let evalAt (y : Y) : Polynomial Fql :=
    evalConj (Fq := Fq) l G
      (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm (baseB y, y.1.2)))
  let Ygood := {y : Y // evalAt y ≠ 0}
  let Factors (y : Ygood) : Set (Polynomial Fql) :=
    {g | g.Monic ∧ Irreducible g ∧ g.natDegree = v ∧
      g ∣ evalAt y.1}
  let AllFactors : Set (Polynomial Fql) := ⋃ y : Ygood, Factors y
  let A : Set CTab := {c |
    let g : Fql[X] := s3f6aMonicOfTable (Fq := Fq) e c
    Irreducible g ∧ g.natDegree = v ∧ evalConj (Fq := Fq) l G g ≠ 0 ∧
      g ∣ evalConj (Fq := Fq) l G g}
  change A.ncard ≤ G.totalDegree *
    (Fintype.card Fq) ^ (l * v - (v + p - 1) / p)
  let ImageA : Set (Polynomial Fql) :=
    (fun c : CTab => s3f6aMonicOfTable (Fq := Fq) e c) '' A
  letI : Finite B := Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype U := inferInstance
  letI : Fintype CTab := inferInstance
  have hRfin : R.Finite := Set.finite_range _
  letI : Fintype RType := hRfin.fintype
  let eY : Y ≃ RType × U := {
    toFun := fun y => (⟨y.1.1, y.2⟩, y.1.2)
    invFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
    left_inv := by intro y; cases y; rfl
    right_inv := by intro z; cases z; rfl }
  letI : Fintype Y := Fintype.ofEquiv (RType × U) eY.symm
  letI : Fintype Ygood := Fintype.ofFinite Ygood
  have hEvalActual {c : CTab} (hc : c ∈ A) :
      evalConj (Fq := Fq) l G (s3f6aMonicOfTable (Fq := Fq) e c) =
        evalAt ⟨(Polynomial.derivative ((pairE c).1 : Polynomial Fq), (pairE c).2),
          Set.mem_range_self (pairE c).1⟩ := by
    let z := pairE c
    let y : Y := ⟨(Polynomial.derivative (z.1 : Polynomial Fq), z.2),
      Set.mem_range_self z.1⟩
    have hdb : Polynomial.derivative (z.1 : Polynomial Fq) =
        Polynomial.derivative (baseB y : Polynomial Fq) := by
      rw [hbaseB y]
    have hparam := s3f6aRegular_evalConj_eq_of_params
      (Fq := Fq) (Fql := Fql) (l := l) (v := v) hl hv e he0 G
      z.1 (baseB y) z.2 hdb
    calc
      evalConj (Fq := Fq) l G (s3f6aMonicOfTable (Fq := Fq) e c) =
          evalConj (Fq := Fq) l G
            (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm (z.1, z.2))) := by
        rw [← pairE.symm_apply_apply c]
      _ = evalAt ⟨(Polynomial.derivative (z.1 : Polynomial Fq), z.2),
          Set.mem_range_self z.1⟩ := by
        change evalConj (Fq := Fq) l G
            (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm (z.1, z.2))) =
          evalConj (Fq := Fq) l G
            (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm (baseB y, z.2)))
        exact hparam
  have hFactorsBound (y : Ygood) : (Factors y).ncard ≤ G.totalDegree := by
    let P := evalAt y.1
    have hP : P ≠ 0 := y.2
    let g := s3f6aMonicOfTable (Fq := Fq) e
      (pairE.symm (baseB y.1, y.1.1.2))
    have hg0 : g ≠ 0 := (s3f6aMonicOfTable_monic e
      (pairE.symm (baseB y.1, y.1.1.2))).ne_zero
    have hdegP : P.natDegree ≤ G.totalDegree * v := by
      change (evalConj (Fq := Fq) l G g).natDegree ≤ G.totalDegree * v
      exact s3f6aRegular_evalConj_natDegree_le l v hv G g hg0
        (s3f6aMonicOfTable_natDegree e (pairE.symm (baseB y.1, y.1.1.2)))
    have hcount := s3f5_irreducible_factor_count_le P hP v G.totalDegree hv hdegP
    simpa [Factors, P, evalAt] using hcount
  have hFactorsFinite (y : Ygood) : (Factors y).Finite := by
    let P := evalAt y.1
    have hP : P ≠ 0 := y.2
    letI : Fintype {g : Polynomial Fql // g.Monic ∧ g ∣ P} :=
      Polynomial.fintypeSubtypeMonicDvd P hP
    have hfin : ({g : Polynomial Fql | g.Monic ∧ g ∣ P} :
        Set (Polynomial Fql)).Finite := by
      have hrange := Set.finite_range
        (fun g : {g : Polynomial Fql // g.Monic ∧ g ∣ P} => (g : Polynomial Fql))
      apply hrange.subset
      intro g hg
      exact ⟨⟨g, hg.1, hg.2⟩, rfl⟩
    apply hfin.subset
    intro g hg
    exact ⟨hg.1, hg.2.2.2⟩
  have hAllFinite : AllFactors.Finite := by
    simpa [AllFactors] using
      (Set.Finite.biUnion (Set.finite_univ : (Set.univ : Set Ygood).Finite)
        (fun y _ => hFactorsFinite y))
  have hAllBound : AllFactors.ncard ≤ Fintype.card Ygood * G.totalDegree := by
    have h := s3f6aRegular_ncard_biUnion_le_mul (Set.univ : Set Ygood)
      (Set.finite_univ) Factors G.totalDegree (fun y _ => hFactorsBound y)
    simpa [AllFactors, Set.ncard_univ] using h
  have hImageSubset : ImageA ⊆ AllFactors := by
    intro g hg
    rcases hg with ⟨c, hc, rfl⟩
    change (let g : Fql[X] := s3f6aMonicOfTable (Fq := Fq) e c
      Irreducible g ∧ g.natDegree = v ∧ evalConj (Fq := Fq) l G g ≠ 0 ∧
        g ∣ evalConj (Fq := Fq) l G g) at hc
    dsimp at hc
    rcases hc with ⟨hirr, hdegc, hne, hdvd⟩
    let z := pairE c
    let y : Y := ⟨(Polynomial.derivative (z.1 : Polynomial Fq), z.2),
      Set.mem_range_self z.1⟩
    have heval := hEvalActual (c := c) ⟨hirr, hdegc, hne, hdvd⟩
    have hy : evalAt y ≠ 0 := by
      intro hz
      apply hne
      rw [heval]
      exact hz
    let ygood : Ygood := ⟨y, hy⟩
    have hmem : s3f6aMonicOfTable (Fq := Fq) e c ∈ Factors ygood := by
      refine ⟨s3f6aMonicOfTable_monic e c, hirr, hdegc, ?_⟩
      rw [← heval]
      exact hdvd
    exact Set.mem_iUnion.mpr ⟨ygood, hmem⟩
  have hinj : Function.Injective
      (fun c : CTab => s3f6aMonicOfTable (Fq := Fq) e c) :=
    s3f6aRegular_monicOfTable_injective e
  have hImageCard : ImageA.ncard = A.ncard :=
    Set.ncard_image_of_injective A hinj
  have hAtoAll : A.ncard ≤ AllFactors.ncard := by
    rw [← hImageCard]
    exact Set.ncard_le_ncard hImageSubset hAllFinite
  have hYgoodCard : Fintype.card Ygood ≤ Fintype.card Y :=
    Fintype.card_le_of_injective (fun y : Ygood => y.1) Subtype.val_injective
  have hYCard : Fintype.card Y = Fintype.card RType * Fintype.card U := by
    rw [Fintype.card_congr eY, Fintype.card_prod]
  have hRCard : Fintype.card RType =
      (Fintype.card Fq) ^ (v - (v + p - 1) / p) := by
    calc
      Fintype.card RType = R.ncard := Set.fintypeCard_eq_ncard R
      _ = (Fintype.card Fq) ^ (v - (v + p - 1) / p) := by
        rw [show R = {y | y ∈ Set.range
          (fun b : B => Polynomial.derivative (b : Polynomial Fq))} by
            ext y
            rfl]
        exact s3f6a_derivative_range_card (Fq := Fq) p v hp
  have hUCard : Fintype.card U = (Fintype.card Fq) ^ (v * (l - 1)) := by
    calc
      Fintype.card U = Fintype.card B ^ (l - 1) := by simp [U, Fintype.card_fun]
      _ = Fintype.card (Fin v → Fq) ^ (l - 1) := by
        rw [Fintype.card_congr (Polynomial.degreeLTEquiv Fq v).toEquiv]
      _ = (Fintype.card Fq) ^ (v * (l - 1)) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul]
  have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hcardBound : A.ncard ≤
      ((Fintype.card Fq) ^ (v - (v + p - 1) / p) *
        (Fintype.card Fq) ^ (v * (l - 1))) * G.totalDegree := by
    calc
      A.ncard ≤ AllFactors.ncard := hAtoAll
      _ ≤ Fintype.card Ygood * G.totalDegree := hAllBound
      _ ≤ Fintype.card Y * G.totalDegree := Nat.mul_le_mul_right _ hYgoodCard
      _ = _ := by rw [hYCard, hRCard, hUCard]
  have hceil_le : (v + p - 1) / p ≤ v := by
    have hpPrime : Nat.Prime p := Fact.out
    have hp0 : 0 < p := hpPrime.pos
    rw [Nat.div_le_iff_le_mul_add_pred hp0]
    have hp1 : 1 ≤ p := hpPrime.one_le
    have hmul : v ≤ p * v := by nlinarith
    omega
  have hexp : v - (v + p - 1) / p + v * (l - 1) =
      l * v - (v + p - 1) / p := by
    have hsum : v + v * (l - 1) = l * v := by
      have hl1 : 1 ≤ l := Nat.succ_le_iff.mpr hl
      have hle : v ≤ l * v := by
        calc
          v = 1 * v := by simp
          _ ≤ l * v := Nat.mul_le_mul_right v hl1
      calc
        v + v * (l - 1) = v + (v * l - v) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        _ = l * v := by rw [Nat.mul_comm v l]; omega
    have hmove : v - (v + p - 1) / p + v * (l - 1) =
        (v + v * (l - 1)) - (v + p - 1) / p := by omega
    rw [hmove, hsum]
  calc
    A.ncard ≤
        ((Fintype.card Fq) ^ (v - (v + p - 1) / p) *
          (Fintype.card Fq) ^ (v * (l - 1))) * G.totalDegree := hcardBound
    _ = G.totalDegree * (Fintype.card Fq) ^
        (l * v - (v + p - 1) / p) := by
      rw [← pow_add, hexp]
      ring

end CarlitzAxSchanuel
