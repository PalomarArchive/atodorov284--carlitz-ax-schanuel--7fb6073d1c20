module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.Count

@[expose] public section

set_option warningAsError false

/-!
# Exceptional-grid contribution to the uniform bad-factor count

Counts monic degree-`v` polynomials (via the coefficient table `c: Fin v → Fin l → Fq`)
for which the evaluated conjugate polynomial `evalConj l G g` is identically zero. The bound is
the exceptional term of `s3f6a_bad_factor_count`:
`C * q^(l * v - v + ceil(v / p))`.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

private theorem s3f6a_splitAtZero_natDegree_le {K : Type*} [Field K]
    (l : ℕ) (hl : 0 < l) (F : MvPolynomial (Fin l) K) :
    (s3f6aSplitAtZero l hl F).natDegree ≤ F.totalDegree := by
  classical
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Fin ((l - 1) + 1) := (Fin.castOrderIso h.symm).toEquiv
  let F' := MvPolynomial.renameEquiv K q F
  let P' := MvPolynomial.finSuccEquiv K (l - 1) F'
  change P'.natDegree ≤ F.totalDegree
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hcoeff
  have hcoeff' : (P'.coeff i).totalDegree + i ≤ F'.totalDegree :=
    MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F' i hcoeff
  have hrename : F'.totalDegree = F.totalDegree := by
    exact MvPolynomial.totalDegree_renameEquiv q F
  omega

private theorem s3f6a_splitAtZero_coeff_totalDegree_le {K : Type*} [Field K]
    (l : ℕ) (hl : 0 < l) (F : MvPolynomial (Fin l) K) :
    ((s3f6aSplitAtZero l hl F).coeff
      (s3f6aSplitAtZero l hl F).natDegree).totalDegree ≤ F.totalDegree := by
  classical
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Fin ((l - 1) + 1) := (Fin.castOrderIso h.symm).toEquiv
  let F' := MvPolynomial.renameEquiv K q F
  let P' := MvPolynomial.finSuccEquiv K (l - 1) F'
  have hrename : F'.totalDegree = F.totalDegree :=
    MvPolynomial.totalDegree_renameEquiv q F
  change (P'.coeff P'.natDegree).totalDegree ≤ F.totalDegree
  by_cases hP : P' = 0
  · simp [hP]
  · have hcoeff : (P'.coeff P'.natDegree).totalDegree + P'.natDegree ≤ F'.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F' P'.natDegree
        (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hP)
    omega

noncomputable def s3f6aTablePairEquiv {v l : ℕ} (hl : 0 < l) :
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

private theorem s3f6aTablePairEquiv_coordinate_zero {v l : ℕ} (hl : 0 < l)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    s3f6aCoordinatePolynomial
      ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)) ⟨0, hl⟩ = b := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · rw [s3f6aCoordinatePolynomial_coeff _ _ n hn]
    have htable := s3f6a_tableProductEquiv_symm_zero (Fq := Fq) hl
      ((Polynomial.degreeLTEquiv Fq v) b) (fun j => Polynomial.degreeLTEquiv Fq v (u j))
      ⟨n, hn⟩
    simpa [s3f6aTablePairEquiv, Polynomial.degreeLTEquiv] using htable
  · have hv : v ≤ n := Nat.le_of_not_gt hn
    rw [s3f6aCoordinatePolynomial_coeff_eq_zero _ _ n hv]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp b.property) (by exact_mod_cast hv))).symm

private theorem s3f6aTablePairEquiv_coordinate_succ {v l : ℕ} (hl : 0 < l)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v)
    (j : Fin (l - 1)) :
    s3f6aCoordinatePolynomial
      ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u))
        (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ) = u j := by
  classical
  apply Polynomial.ext
  intro n
  by_cases hn : n < v
  · rw [s3f6aCoordinatePolynomial_coeff _ _ n hn]
    have htable := s3f6a_tableProductEquiv_symm_succ (Fq := Fq) hl
      ((Polynomial.degreeLTEquiv Fq v) b)
      (fun i => Polynomial.degreeLTEquiv Fq v (u i)) ⟨n, hn⟩ j
    simpa [s3f6aTablePairEquiv, Polynomial.degreeLTEquiv] using htable
  · have hv : v ≤ n := Nat.le_of_not_gt hn
    rw [s3f6aCoordinatePolynomial_coeff_eq_zero _ _ n hv]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (u j).property) (by exact_mod_cast hv))).symm

noncomputable def s3f6aDerivativeShift {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] {v l : ℕ} (hl : 0 < l) (hv : 0 < v)
    (e : Module.Basis (Fin l) Fq Fql)
    (u : Fin (l - 1) → Polynomial.degreeLT Fq v) : RatFunc Fql :=
  algebraMap (Polynomial Fql) (RatFunc Fql)
    (Polynomial.C (v : Fql) * Polynomial.X ^ (v - 1) +
      ∑ j : Fin (l - 1), Polynomial.C
          (e (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)) j.succ)) *
        Polynomial.map (algebraMap Fq Fql)
          (Polynomial.derivative (u j : Polynomial Fq)))

noncomputable def s3f6aEmbedPolynomial {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    (P : Polynomial Fq) : RatFunc Fql :=
  algebraMap (Polynomial Fql) (RatFunc Fql)
    (Polynomial.map (algebraMap Fq Fql) P)

private theorem s3f6aTablePairEquiv_derivative {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] {v l : ℕ} (hl : 0 < l) (hv : 0 < v)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    Polynomial.derivative (s3f6aMonicOfTable (Fq := Fq) e
        ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u))) =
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
          ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)) i))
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
            ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)) i))) =
        ∑ i : Fin l, term i by rfl, hsum]
  simp only [term, s3f6aTablePairEquiv_coordinate_zero, s3f6aTablePairEquiv_coordinate_succ,
    he0, Polynomial.C_1, one_mul]
  ring

private theorem s3f6aMappedMoore_apply {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] {l : ℕ} (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l) (e : Module.Basis (Fin l) Fq Fql)
    (he0 : e ⟨0, hl⟩ = 1) (x : Fin (l - 1) → RatFunc Fql) (i : Fin (l - 1)) :
    s3f6aMappedMooreEquiv (Fq := Fq) l hl hdeg e he0 x i =
      ∑ j : Fin (l - 1),
        algebraMap Fql (RatFunc Fql) (s3f2TwistDifferenceMatrix (Fq := Fq) l hl e i j) * x j := by
  classical
  let M := s3f2TwistDifferenceMatrix (Fq := Fq) l hl e
  let R : Matrix (Fin (l - 1)) (Fin (l - 1)) (RatFunc Fql) :=
    fun i j => algebraMap Fql (RatFunc Fql) (M i j)
  have hdetM : M.det ≠ 0 :=
    s3f2_twistDifferenceMatrix_det_ne_zero (Fq := Fq) l hl hdeg e he0
  have hdetR : R.det ≠ 0 := by
    intro hz
    apply hdetM
    have hdet_eq : R.det = algebraMap Fql (RatFunc Fql) M.det := by
      calc
        R.det = (M.map (algebraMap Fql (RatFunc Fql))).det := rfl
        _ = algebraMap Fql (RatFunc Fql) M.det := (RingHom.map_det _ _).symm
    have hz' : algebraMap Fql (RatFunc Fql) M.det = algebraMap Fql (RatFunc Fql) 0 := by
      simpa [hdet_eq] using hz
    exact (algebraMap Fql (RatFunc Fql)).injective hz'
  let b := Pi.basisFun (RatFunc Fql) (Fin (l - 1))
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdetR
  change (R.toLinearEquiv b hunit x) i = _
  rw [Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  simp [R, M, Matrix.mulVec, dotProduct]

private theorem s3f6aTablePair_moore_eval {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (hl : 0 < l) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v)
    (i : Fin (l - 1)) :
    s3f6aMappedMooreEquiv (Fq := Fq) l hl hdeg e he0
        (fun j => algebraMap (Polynomial Fql) (RatFunc Fql)
          (Polynomial.map (algebraMap Fq Fql) (u j : Polynomial Fq))) i =
      algebraMap (Polynomial Fql) (RatFunc Fql)
        (Polynomial.map (algebraMap Fql Fql)
          (frobTwistPoly (Fq := Fq) (i.1 + 1)
              (s3f6aMonicOfTable (Fq := Fq) e
                ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u))) -
            s3f6aMonicOfTable (Fq := Fq) e
              ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)))) := by
  classical
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin ((l - 1) + 1) ≃ Fin l := (Fin.castOrderIso h).toEquiv
  let c := (s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)
  let g := s3f6aMonicOfTable (Fq := Fq) e c
  rw [s3f6aMappedMoore_apply]
  dsimp [g, s3f6aMonicOfTable]
  simp only [Polynomial.map_id]
  rw [s3f6a_twist_difference]
  have hsum : (∑ k : Fin l,
      Polynomial.C ((e k) ^ (Fintype.card Fq ^ (i.1 + 1)) - e k) *
        Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c k)) =
      ∑ j : Fin (l - 1),
        Polynomial.C ((e (Fin.cast h j.succ) ^ (Fintype.card Fq ^ (i.1 + 1)) -
          e (Fin.cast h j.succ))) *
          Polynomial.map (algebraMap Fq Fql) (u j) := by
    let term : Fin l → Polynomial Fql := fun k =>
      Polynomial.C ((e k) ^ (Fintype.card Fq ^ (i.1 + 1)) - e k) *
        Polynomial.map (algebraMap Fq Fql) (s3f6aCoordinatePolynomial c k)
    have hzero : term ⟨0, hl⟩ = 0 := by simp [term, he0]
    calc
      _ = term ⟨0, hl⟩ + ∑ j : Fin (l - 1), term (Fin.cast h j.succ) := by
        calc
          _ = ∑ k : Fin ((l - 1) + 1), term (q k) := (Equiv.sum_comp q term).symm
          _ = term (q 0) + ∑ j : Fin (l - 1), term (q j.succ) := Fin.sum_univ_succ _
          _ = term ⟨0, hl⟩ + ∑ j : Fin (l - 1), term (Fin.cast h j.succ) := by
            have hq0 : q 0 = ⟨0, hl⟩ := by apply Fin.ext; rfl
            rw [hq0]
            congr 1
      _ = ∑ j : Fin (l - 1), term (Fin.cast h j.succ) := by rw [hzero, zero_add]
      _ = _ := by
        dsimp [term]
        apply Finset.sum_congr rfl
        intro j hj
        rw [s3f6aTablePairEquiv_coordinate_succ]
  rw [hsum]
  simp [c, g, s3f2TwistDifferenceMatrix, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_map, mul_comm]

private theorem s3f6aTablePair_block_coordinates {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (hl : 0 < l) (hv : 0 < v) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (b : Polynomial.degreeLT Fq v) (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    s3f6aBlockEquiv l hl
        (s3f6aMappedMooreEquiv (Fq := Fq) l hl hdeg e he0)
        (fun i => Fin.cases
          (s3f6aEmbedPolynomial (Fql := Fql) (Polynomial.derivative (b : Polynomial Fq)) +
            s3f6aDerivativeShift (Fq := Fq) hl hv e u)
          (fun j => s3f6aEmbedPolynomial (Fql := Fql) (u j : Polynomial Fq))
          ((Fin.castOrderIso
            (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv i)) =
      fun i => s3f6aEmbedPolynomial (Fql := Fql)
        (conjEntry (Fq := Fq) l
          (s3f6aMonicOfTable (Fq := Fq) e
            ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u))) i) := by
  classical
  let c := (s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)
  let g := s3f6aMonicOfTable (Fq := Fq) e c
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q : Fin l ≃ Fin ((l - 1) + 1) := (Fin.castOrderIso h.symm).toEquiv
  let db : Polynomial.degreeLT Fq v := ⟨Polynomial.derivative (b : Polynomial Fq), by
    rw [Polynomial.mem_degreeLT]
    by_cases hb : (b : Polynomial Fq) = 0
    · simp [hb, hv]
    · exact (Polynomial.degree_derivative_lt hb).trans (Polynomial.mem_degreeLT.mp b.property)⟩
  have hderiv := s3f6aTablePairEquiv_derivative (Fq := Fq) (Fql := Fql)
    hl hv e he0 b u
  have hmoore (j : Fin (l - 1)) :
      s3f6aMappedMooreEquiv (Fq := Fq) l hl hdeg e he0
          (fun k => s3f6aEmbedPolynomial (Fql := Fql) (u k : Polynomial Fq)) j =
        s3f6aEmbedPolynomial (Fql := Fql)
          (frobTwistPoly (Fq := Fq) (j.1 + 1) g - g) := by
    simpa [g, s3f6aEmbedPolynomial, Polynomial.map_id] using
      s3f6aTablePair_moore_eval (Fq := Fq) (Fql := Fql) hl hdeg e he0 b u j
  funext i
  let z := q i
  have hi : q.symm z = i := q.symm_apply_apply i
  rw [← hi]
  rcases Fin.eq_zero_or_eq_succ z with hz | ⟨j, hz⟩
  · rw [hz]
    have hidx : q.symm 0 = (⟨0, hl⟩ : Fin l) := by
      change Fin.cast h 0 = _
      apply Fin.ext
      rfl
    rw [hidx]
    rw [s3f6aBlockEquiv_zero]
    simp [db, s3f6aDerivativeShift, s3f6aEmbedPolynomial, g, c, conjEntry,
      hderiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    ring
  · rw [hz]
    have hidx : q.symm j.succ = Fin.cast h j.succ := by simp [q]
    rw [hidx]
    rw [s3f6aBlockEquiv_succ]
    simpa [s3f6aEmbedPolynomial, conjEntry, q, h] using hmoore j

private theorem s3f6a_embed_evalConj {Fql : Type*} [Field Fql] [Algebra Fq Fql]
    [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (l : ℕ) (G : MvPolynomial (Option (Fin l)) Fql) (g : Polynomial Fql) :
    algebraMap (Polynomial Fql) (RatFunc Fql) (evalConj (Fq := Fq) l G g) =
      MvPolynomial.aeval (fun i => s3f6aEmbedPolynomial (Fql := Fql)
        (conjEntry (Fq := Fq) l g i)) (s3f6aMapOptionPolynomial l G) := by
  let f : Option (Fin l) → Polynomial Fql := fun o =>
    match o with
    | none => Polynomial.X
    | some i => conjEntry (Fq := Fq) l g i
  let x : Fin l → RatFunc Fql := fun i =>
    s3f6aEmbedPolynomial (Fql := Fql) (conjEntry (Fq := Fq) l g i)
  have hopt := s3f6a_eval_optionEquivRight (l := l) (x := x) (G := G)
  have hleft : algebraMap (Polynomial Fql) (RatFunc Fql)
        (evalConj (Fq := Fq) l G g) =
      MvPolynomial.eval₂ (algebraMap Fql (RatFunc Fql))
        (fun o => o.elim RatFunc.X x) G := by
    rw [evalConj, MvPolynomial.aeval_def]
    have hvar : (fun o : Option (Fin l) =>
        match o with
        | none => (Polynomial.X : Polynomial Fql)
        | some i => conjEntry (Fq := Fq) l g i) = f := by
      funext o
      cases o <;> rfl
    change (algebraMap (Polynomial Fql) (RatFunc Fql))
      (MvPolynomial.eval₂ (algebraMap Fql (Polynomial Fql))
        (fun o : Option (Fin l) =>
          match o with
          | none => (Polynomial.X : Polynomial Fql)
          | some i => conjEntry (Fq := Fq) l g i) G) = _
    rw [hvar]
    rw [MvPolynomial.hom_eval₂ G (algebraMap Fql (Polynomial Fql))
      (algebraMap (Polynomial Fql) (RatFunc Fql)) f]
    congr 1
    funext o
    cases o with
    | none => simp [f]
    | some i => simp [f, x, s3f6aEmbedPolynomial]
  calc
    _ = MvPolynomial.eval₂ (algebraMap Fql (RatFunc Fql))
          (fun o => o.elim RatFunc.X x) G := hleft
    _ = MvPolynomial.aeval x (s3f6aMapOptionPolynomial l G) := hopt.symm

private theorem s3f6a_derivative_mem_degreeLT {v : ℕ} (b : Polynomial.degreeLT Fq v) :
    Polynomial.derivative (b : Polynomial Fq) ∈ Polynomial.degreeLT Fq v := by
  rw [Polynomial.mem_degreeLT]
  exact (Polynomial.degree_derivative_le.trans_lt (Polynomial.mem_degreeLT.mp b.2))

private theorem s3f6a_derivative_fiber_card_le (p v : ℕ) [Fact p.Prime]
    (hp : p = ringChar Fq) (y : Polynomial Fq)
    [Fintype {b : Polynomial.degreeLT Fq v //
      Polynomial.derivative (b : Polynomial Fq) = y}] :
    Fintype.card {b : Polynomial.degreeLT Fq v //
      Polynomial.derivative (b : Polynomial Fq) = y} ≤
        Fintype.card Fq ^ ((v + p - 1) / p) := by
  classical
  let B := Polynomial.degreeLT Fq v
  letI : Finite B := Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype B := Fintype.ofFinite _
  let B' := {b : B // Polynomial.derivative (b : Polynomial Fq) = y}
  let T : Finset B := Finset.univ.filter fun b =>
    Polynomial.derivative (b : Polynomial Fq) = y
  have hLower (z : Polynomial Fq) :
      z ∈ s3f4LowerPolynomialGrid (Fq := Fq) v ↔ z ∈ B := by
    rw [s3f4LowerPolynomialGrid]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩
      exact b.2
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  have hB' : Fintype.card B' = T.card := by
    rw [Fintype.card_subtype]
  have hT : T.card = (s3f4DerivativeFiber (Fq := Fq) v y).card := by
    have heq : s3f4DerivativeFiber (Fq := Fq) v y =
        Finset.image (fun b : B => (b : Polynomial Fq)) T := by
      ext z
      simp [s3f4DerivativeFiber, T, hLower, and_comm, and_left_comm]
    rw [heq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcard := s3f4_derivative_fiber_card (Fq := Fq) p v hp y
  change Fintype.card B' ≤ _
  rw [hB', hT]
  rcases hcard with hzero | hnonzero
  · omega
  · rw [hnonzero]

private theorem s3f6a_exceptional_parameter_eval_iff {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    {v l : ℕ} (hl : 0 < l) (hv : 0 < v) (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql) (b : Polynomial.degreeLT Fq v)
    (u : Fin (l - 1) → Polynomial.degreeLT Fq v) :
    evalConj (Fq := Fq) l G
        (s3f6aMonicOfTable (Fq := Fq) e
          ((s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u))) = 0 ↔
      MvPolynomial.eval
        (fun i : Fin l => Fin.cases
          (s3f6aEmbedPolynomial (Fql := Fql) (Polynomial.derivative (b : Polynomial Fq)) +
            s3f6aDerivativeShift (Fq := Fq) hl hv e u)
          (fun j => s3f6aEmbedPolynomial (Fql := Fql) (u j : Polynomial Fq))
          ((Fin.castOrderIso
            (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv i))
        (s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G) = 0 := by
  classical
  let c := (s3f6aTablePairEquiv (Fq := Fq) hl).symm (b, u)
  let g := s3f6aMonicOfTable (Fq := Fq) e c
  let x : Fin l → RatFunc Fql := fun i => Fin.cases
    (s3f6aEmbedPolynomial (Fql := Fql) (Polynomial.derivative (b : Polynomial Fq)) +
      s3f6aDerivativeShift (Fq := Fq) hl hv e u)
    (fun j => s3f6aEmbedPolynomial (Fql := Fql) (u j : Polynomial Fq))
    ((Fin.castOrderIso
      (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv i)
  have hcoords := s3f6aTablePair_block_coordinates (Fq := Fq) (Fql := Fql)
    hl hv hdeg e he0 b u
  have heval : algebraMap (Polynomial Fql) (RatFunc Fql) (evalConj (Fq := Fq) l G g) =
      MvPolynomial.aeval x
        (s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G) := by
    calc
      _ = MvPolynomial.aeval
          (fun i => s3f6aEmbedPolynomial (Fql := Fql)
            (conjEntry (Fq := Fq) l g i)) (s3f6aMapOptionPolynomial l G) :=
          s3f6a_embed_evalConj l G g
      _ = MvPolynomial.aeval
          (s3f6aBlockEquiv l hl (s3f6aMappedMooreEquiv (Fq := Fq) l hl hdeg e he0) x)
          (s3f6aMapOptionPolynomial l G) := by rw [← hcoords]
      _ = MvPolynomial.aeval x (s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G) :=
          (s3f6aCollisionTransform_eval (Fq := Fq) l hl hdeg e he0 G x).symm
  have heval' : algebraMap (Polynomial Fql) (RatFunc Fql) (evalConj (Fq := Fq) l G g) =
      MvPolynomial.eval x (s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G) := by
    simpa [MvPolynomial.aeval_def] using heval
  have hinj : Function.Injective (algebraMap (Polynomial Fql) (RatFunc Fql)) :=
    IsFractionRing.injective (Polynomial Fql) (RatFunc Fql)
  constructor
  · intro hz
    rw [← heval', hz]
    simp
  · intro hz
    apply hinj
    rw [heval', hz]
    simp

private theorem s3f6a_grid_shift_zero_pairs {Fql : Type*} [Field Fql]
    [Algebra Fq Fql] (l v : ℕ) (hl : 0 < l)
    (F : MvPolynomial (Fin l) (RatFunc Fql)) (hF : F ≠ 0)
    (shift : (Fin (l - 1) → Polynomial.degreeLT Fq v) → RatFunc Fql) :
    letI : Finite (Polynomial.degreeLT Fq v) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
    letI : Fintype (Polynomial.degreeLT Fq v) := Fintype.ofFinite _
    let B := Polynomial.degreeLT Fq v
    let U := Fin (l - 1) → B
    let x : (B × U) → Fin l → RatFunc Fql := fun z i =>
      Fin.cases
        (algebraMap (Polynomial Fql) (RatFunc Fql)
          (Polynomial.map (algebraMap Fq Fql) (z.1 : Polynomial Fq)) + shift z.2)
        (fun j => algebraMap (Polynomial Fql) (RatFunc Fql)
          (Polynomial.map (algebraMap Fq Fql) (z.2 j : Polynomial Fq)))
        ((Fin.castOrderIso
          (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv i)
    let Z := ({z : B × U | MvPolynomial.eval (x z) F = 0} : Set (B × U))
    Z.ncard ≤ 2 * F.totalDegree * (Fintype.card Fq) ^ (v * (l - 1)) := by
  classical
  letI : Finite (Polynomial.degreeLT Fq v) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype (Polynomial.degreeLT Fq v) := Fintype.ofFinite _
  let B := Polynomial.degreeLT Fq v
  let U := Fin (l - 1) → B
  let q := (Fin.castOrderIso
    (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv
  let h : (l - 1) + 1 = l := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)
  let q' : Fin l ≃ Fin ((l - 1) + 1) := (Fin.castOrderIso h.symm).toEquiv
  let P := s3f6aSplitAtZero l hl F
  let A := P.coeff P.natDegree
  let embed (b : B) : RatFunc Fql :=
    algebraMap (Polynomial Fql) (RatFunc Fql)
      (Polynomial.map (algebraMap Fq Fql) (b : Polynomial Fq))
  let ueval (u : U) : Fin (l - 1) → RatFunc Fql := fun j => embed (u j)
  let evalPoly (u : U) : Polynomial (RatFunc Fql) :=
    Polynomial.map (MvPolynomial.eval₂Hom (RingHom.id (RatFunc Fql)) (ueval u)) P
  let first (b : B) (u : U) : RatFunc Fql := embed b + shift u
  let vec (b : B) (u : U) : Fin l → RatFunc Fql := fun i =>
    Fin.cases (first b u) (ueval u) (q i)
  let Zfin : Finset (B × U) := Finset.univ.filter fun z =>
    MvPolynomial.eval (vec z.1 z.2) F = 0
  let bad : Finset U := Finset.univ.filter fun u =>
    MvPolynomial.eval (ueval u) A = 0
  let S : Finset (RatFunc Fql) := s3f3PolynomialGrid (Fq := Fq) v
  let badGrid : Set (Fin (l - 1) → RatFunc Fql) :=
    {u | (∀ j, u j ∈ S) ∧ MvPolynomial.eval u A = 0}
  let badImage : Finset (Fin (l - 1) → RatFunc Fql) := bad.image ueval
  have hbadGridFinite : badGrid.Finite := by
    apply (Set.Finite.pi fun _ => Finset.finite_toSet S).subset
    intro u hu
    exact Set.mem_univ_pi.mpr hu.1
  have hEmbed : Function.Injective embed := by
    intro b c hbc
    apply Subtype.ext
    apply Polynomial.map_injective (algebraMap Fq Fql) (algebraMap Fq Fql).injective
    exact IsFractionRing.injective (Polynomial Fql) (RatFunc Fql) hbc
  have huEval : Function.Injective ueval := by
    intro u w huw
    funext j
    exact hEmbed (congrFun huw j)
  have hcardB : Fintype.card B = Fintype.card Fq ^ v := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv Fq v).toEquiv]
    simp
  have hcardU : Fintype.card U = (Fintype.card Fq) ^ (v * (l - 1)) := by
    simp [U, hcardB, pow_mul]
  have hP : P ≠ 0 := by
    intro hzero
    apply hF
    apply (MvPolynomial.renameEquiv (RatFunc Fql) q').injective
    apply (MvPolynomial.finSuccEquiv (RatFunc Fql) (l - 1)).injective
    simpa [P, s3f6aSplitAtZero, q'] using hzero
  have hA : A ≠ 0 := by
    change P.coeff P.natDegree ≠ 0
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hPDeg : P.natDegree ≤ F.totalDegree :=
    s3f6a_splitAtZero_natDegree_le l hl F
  have hADeg : A.totalDegree ≤ F.totalDegree :=
    s3f6a_splitAtZero_coeff_totalDegree_le l hl F
  have hGrid (b : B) : embed b ∈ S := by
    simp [S, s3f3PolynomialGrid, embed]
  have hbadImage_in : (badImage : Set (Fin (l - 1) → RatFunc Fql)) ⊆ badGrid := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    refine ⟨fun j => hGrid (w j), ?_⟩
    exact (Finset.mem_filter.mp hw).2
  have hbadImageCard : badImage.card = bad.card :=
    Finset.card_image_of_injective bad huEval
  have hgridBound := s3f3_grid_vanishing_bound (Fq := Fq) l v A hA
  have hgridBound' :
      (badGrid.ncard : ℚ≥0) / ((Fintype.card Fq : ℚ≥0) ^ v) ^ (l - 1) ≤
        (F.totalDegree : ℚ≥0) / (Fintype.card Fq : ℚ≥0) ^ v := by
    have hADeg' : (A.totalDegree : ℚ≥0) ≤ (F.totalDegree : ℚ≥0) := by
      exact_mod_cast hADeg
    have hgridBoundDeg := hgridBound.trans
      (div_le_div_of_nonneg_right hADeg' (by positivity))
    simpa [badGrid, S] using hgridBoundDeg
  have hbadBoundQ : (bad.card : ℚ≥0) /
      ((Fintype.card Fq : ℚ≥0) ^ v) ^ (l - 1) ≤
        (F.totalDegree : ℚ≥0) / (Fintype.card Fq : ℚ≥0) ^ v := by
    have hmono : (badImage : Set (Fin (l - 1) → RatFunc Fql)).ncard ≤ badGrid.ncard :=
      Set.ncard_le_ncard hbadImage_in hbadGridFinite
    have hcardCast : (bad.card : ℚ≥0) ≤ (badGrid.ncard : ℚ≥0) := by
      have hbadNat : bad.card ≤ badGrid.ncard := by
        calc
          bad.card = (badImage : Set (Fin (l - 1) → RatFunc Fql)).ncard := by
            rw [Set.ncard_coe_finset, hbadImageCard]
          _ ≤ badGrid.ncard := hmono
      exact_mod_cast hbadNat
    exact (div_le_div_of_nonneg_right hcardCast (by positivity)).trans hgridBound'
  have hbadBoundNat : bad.card * Fintype.card Fq ^ v ≤
      F.totalDegree * Fintype.card Fq ^ (v * (l - 1)) := by
    have hcross := (div_le_div_iff₀ (by positivity) (by positivity)).mp hbadBoundQ
    have hcrossNat : bad.card * Fintype.card Fq ^ v ≤
        F.totalDegree * (Fintype.card Fq ^ v) ^ (l - 1) := by
      exact_mod_cast hcross
    simpa [pow_mul] using hcrossNat
  have hEvalRename (b : B) (u : U) :
      MvPolynomial.eval (Fin.cases (first b u) (ueval u))
          (MvPolynomial.renameEquiv (RatFunc Fql) q' F) =
        MvPolynomial.eval (vec b u) F := by
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
    congr 1
  have hEval (b : B) (u : U) : MvPolynomial.eval (vec b u) F =
      Polynomial.eval (first b u) (evalPoly u) := by
    rw [← hEvalRename]
    have hs := s3f6a_eval_finSucc (l - 1) (first b u) (ueval u)
      (MvPolynomial.rename q' F)
    simpa [evalPoly, P, s3f6aSplitAtZero, q'] using hs
  let Fiber (u : U) := {b : B // MvPolynomial.eval (vec b u) F = 0}
  let Zsub := {z : B × U // MvPolynomial.eval (vec z.1 z.2) F = 0}
  let sigmaEquiv : (Σ u : U, Fiber u) ≃ Zsub := {
    toFun := fun z => ⟨(z.2.1, z.1), z.2.2⟩
    invFun := fun z => ⟨z.1.2, ⟨z.1.1, z.2⟩⟩
    left_inv := by intro z; cases z; rfl
    right_inv := by intro z; cases z; rfl }
  have hZcard : Zfin.card = Fintype.card Zsub := by
    simp [Zfin, Zsub, Fintype.card_subtype]
  have hZsum : Zfin.card = ∑ u : U, Fintype.card (Fiber u) := by
    rw [hZcard, ← Fintype.card_congr sigmaEquiv, Fintype.card_sigma]
  have hFiberBad (u : U) (hu : MvPolynomial.eval (ueval u) A = 0) :
      Fintype.card (Fiber u) ≤ Fintype.card B := by
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hFiberGood (u : U) (hu : MvPolynomial.eval (ueval u) A ≠ 0) :
      Fintype.card (Fiber u) ≤ F.totalDegree := by
    have hPu : evalPoly u ≠ 0 := by
      intro hzero
      apply hu
      have hc := congrArg (fun P : Polynomial (RatFunc Fql) => P.coeff P.natDegree) hzero
      have hcoeff : (Polynomial.map
          (MvPolynomial.eval₂Hom (RingHom.id (RatFunc Fql)) (ueval u)) P).coeff P.natDegree = 0 := by
        simpa [evalPoly] using congrArg
          (fun Q : Polynomial (RatFunc Fql) => Q.coeff P.natDegree) hzero
      have hAeval : MvPolynomial.eval (ueval u) A = 0 := by
        rw [Polynomial.coeff_map] at hcoeff
        change MvPolynomial.eval (ueval u) (P.coeff P.natDegree) = 0
        change MvPolynomial.eval (ueval u) (P.coeff P.natDegree) = 0 at hcoeff
        simpa [A] using hcoeff
      exact hAeval
    let roots : Finset (RatFunc Fql) := (evalPoly u).roots.toFinset
    have hrootset (z : RatFunc Fql) : z ∈ roots ↔ (evalPoly u).eval z = 0 := by
      simp [roots, Polynomial.mem_roots hPu, Polynomial.IsRoot]
    have hroots : roots.card ≤ (evalPoly u).natDegree := by
      have hrootset : ({z : RatFunc Fql | (evalPoly u).eval z = 0} : Set (RatFunc Fql)) =
          (roots : Set (RatFunc Fql)) := by
        ext z
        simp [roots, Polynomial.mem_roots hPu, Polynomial.IsRoot]
      have hrootBound := s3f4_exceptional_values_le (evalPoly u) hPu
      rw [hrootset, Set.ncard_coe_finset] at hrootBound
      exact hrootBound
    have hfiberInj : Function.Injective (fun b : Fiber u =>
        (⟨first b.1 u, (hrootset _).2 (by
          have hb := hEval b.1 u
          simpa [hEval] using b.2)⟩ : {z : RatFunc Fql // z ∈ roots})) := by
      intro b c heq
      apply Subtype.ext
      have hsum := congrArg Subtype.val heq
      dsimp [first] at hsum
      apply hEmbed
      exact add_right_cancel hsum
    have hcardRoots : Fintype.card {z : RatFunc Fql // z ∈ roots} = roots.card := by
      simp [roots]
    have hle := Fintype.card_le_of_injective
      (fun b : Fiber u => (⟨first b.1 u, by
        have hb := hEval b.1 u
        have hroot : (evalPoly u).eval (first b.1 u) = 0 := by simpa [hEval] using b.2
        exact (hrootset _).2 hroot⟩ : {z : RatFunc Fql // z ∈ roots}))
      hfiberInj
    have hdegree : (evalPoly u).natDegree ≤ P.natDegree := by
      dsimp [evalPoly]
      exact Polynomial.natDegree_map_le
    calc
      Fintype.card (Fiber u) ≤ Fintype.card {z : RatFunc Fql // z ∈ roots} := hle
      _ = roots.card := hcardRoots
      _ ≤ (evalPoly u).natDegree := hroots
      _ ≤ P.natDegree := hdegree
      _ ≤ F.totalDegree := hPDeg
  have hFiberBound (u : U) : Fintype.card (Fiber u) ≤
      (if MvPolynomial.eval (ueval u) A = 0 then Fintype.card B else 0) + F.totalDegree := by
    by_cases hu : MvPolynomial.eval (ueval u) A = 0
    · simp only [if_pos hu]
      exact (hFiberBad u hu).trans (Nat.le_add_right _ _)
    · simp [hu, hFiberGood u hu]
  have hsumBound : (∑ u : U, Fintype.card (Fiber u)) ≤
      bad.card * Fintype.card B + Fintype.card U * F.totalDegree := by
    calc
      _ ≤ ∑ u : U,
          ((if MvPolynomial.eval (ueval u) A = 0 then Fintype.card B else 0) +
            F.totalDegree) := Finset.sum_le_sum fun u _ => hFiberBound u
      _ = bad.card * Fintype.card B + Fintype.card U * F.totalDegree := by
        rw [Finset.sum_add_distrib]
        have hsumBad :
            (∑ u : U, if MvPolynomial.eval (ueval u) A = 0 then Fintype.card B else 0) =
              bad.card * Fintype.card B := by
          rw [← Finset.sum_filter]
          simp [bad, mul_comm]
        have hsumConst : (∑ _u : U, F.totalDegree) = Fintype.card U * F.totalDegree := by
          rw [Finset.sum_const]
          simp [mul_comm]
        rw [hsumBad, hsumConst]
  have hZfinBound : Zfin.card ≤
      2 * F.totalDegree * Fintype.card U := by
    rw [hZsum]
    have hsum := hsumBound
    have hbad' : bad.card * Fintype.card B ≤ F.totalDegree * Fintype.card U := by
      calc
        bad.card * Fintype.card B = bad.card * Fintype.card Fq ^ v := by rw [hcardB]
        _ ≤ F.totalDegree * Fintype.card Fq ^ (v * (l - 1)) := hbadBoundNat
        _ = F.totalDegree * Fintype.card U := by rw [hcardU]
    calc
      (∑ u : U, Fintype.card (Fiber u)) ≤
          bad.card * Fintype.card B + Fintype.card U * F.totalDegree := hsum
      _ ≤ F.totalDegree * Fintype.card U + F.totalDegree * Fintype.card U := by
        nlinarith [hbad']
      _ = 2 * F.totalDegree * Fintype.card U := by ring
  let x : (B × U) → Fin l → RatFunc Fql := fun z i =>
    Fin.cases (embed z.1 + shift z.2) (ueval z.2) (q i)
  let Z : Set (B × U) := {z | MvPolynomial.eval (x z) F = 0}
  have hZset : Z = (Zfin : Set (B × U)) := by
    ext z
    simp [Z, Zfin, vec, x, first]
  change Z.ncard ≤ 2 * F.totalDegree * Fintype.card Fq ^ (v * (l - 1))
  rw [hZset, Set.ncard_coe_finset]
  simpa [hcardU] using hZfinBound

/-- Zero-evaluated monic degree-`v` polynomials: the number of coefficient tables
`c` with `evalConj l G (s3f6aMonicOfTable e c) = 0` is bounded by
`C * q^(l * v - v + ceil(v / p))` with `C` independent of `v`. -/
theorem s3f6a_exceptional_contribution {Fql : Type*} [Field Fql] [Fintype Fql]
    [Algebra Fq Fql] [FiniteDimensional Fq Fql] [Algebra.IsAlgebraic Fq Fql]
    (p l : ℕ) [Fact p.Prime] (hp : p = ringChar Fq) (hl : 0 < l)
    (hdeg : Module.finrank Fq Fql = l)
    (e : Module.Basis (Fin l) Fq Fql) (he0 : e ⟨0, hl⟩ = 1)
    (G : MvPolynomial (Option (Fin l)) Fql) (hG : G ≠ 0) :
    ∃ C : ℕ, ∀ v : ℕ, 0 < v →
      ({c : Fin v → Fin l → Fq |
          evalConj (Fq := Fq) l G
            (s3f6aMonicOfTable (Fq := Fq) e c) = 0} :
        Set (Fin v → Fin l → Fq)).ncard ≤
        C * (Fintype.card Fq) ^ (l * v - v + (v + p - 1) / p) := by
  classical
  let F := s3f6aCollisionTransform (Fq := Fq) l hl hdeg e he0 G
  have hF : F ≠ 0 := s3f6aCollisionTransform_ne_zero (Fq := Fq) l hl hdeg e he0 G hG
  refine ⟨2 * F.totalDegree, ?_⟩
  intro v hv
  let B := Polynomial.degreeLT Fq v
  let U := Fin (l - 1) → B
  let D := B × U
  let pairE := s3f6aTablePairEquiv (Fq := Fq) (v := v) hl
  letI : Finite B := Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq v).symm.toEquiv
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype U := inferInstance
  letI : Fintype D := inferInstance
  let shift : U → RatFunc Fql := s3f6aDerivativeShift (Fq := Fq) hl hv e
  let qfin := (Fin.castOrderIso
    (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)).symm).toEquiv
  let evalVec : D → Fin l → RatFunc Fql := fun z i => Fin.cases
    (algebraMap (Polynomial Fql) (RatFunc Fql)
      (Polynomial.map (algebraMap Fq Fql) (z.1 : Polynomial Fq)) + shift z.2)
    (fun j => algebraMap (Polynomial Fql) (RatFunc Fql)
      (Polynomial.map (algebraMap Fq Fql) (z.2 j : Polynomial Fq)))
    (qfin i)
  let derivMap : D → D := fun z =>
    (⟨Polynomial.derivative (z.1 : Polynomial Fq),
      s3f6a_derivative_mem_degreeLT z.1⟩, z.2)
  let T : Set D := {z | MvPolynomial.eval (evalVec z) F = 0}
  let Pre : Set D := {z | derivMap z ∈ T}
  let A : Set (Fin v → Fin l → Fq) := {c |
    evalConj (Fq := Fq) l G (s3f6aMonicOfTable (Fq := Fq) e c) = 0}
  let A' : Set D := {z |
    evalConj (Fq := Fq) l G
      (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm z)) = 0}
  have hGood (z : D) : z ∈ A' ↔ z ∈ Pre := by
    rcases z with ⟨b, u⟩
    simpa [A', Pre, T, derivMap, evalVec, shift, qfin, B, U, D,
      s3f6aEmbedPolynomial] using
      (s3f6a_exceptional_parameter_eval_iff (Fq := Fq) (Fql := Fql)
        hl hv hdeg e he0 G b u)
  have hAequiv : A ≃ A' := by
    refine {
      toFun := fun c => ⟨pairE c.1, ?_⟩
      invFun := fun z => ⟨pairE.symm z.1, ?_⟩
      left_inv := by intro c; apply Subtype.ext; exact pairE.symm_apply_apply c.1
      right_inv := by intro z; apply Subtype.ext; exact pairE.apply_symm_apply z.1 }
    · change evalConj (Fq := Fq) l G
        (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm (pairE c.1))) = 0
      have hc : evalConj (Fq := Fq) l G
          (s3f6aMonicOfTable (Fq := Fq) e c.1) = 0 := c.property
      simpa using hc
    · change evalConj (Fq := Fq) l G
        (s3f6aMonicOfTable (Fq := Fq) e (pairE.symm z.1)) = 0
      exact z.property
  have hAcard : A.ncard = A'.ncard := Set.ncard_congr' hAequiv
  have hA'Pre : A' = Pre := by
    ext z
    exact hGood z
  have hgrid := s3f6a_grid_shift_zero_pairs (Fq := Fq) (Fql := Fql)
    l v hl F hF shift
  have hTcard : Fintype.card T ≤
      2 * F.totalDegree * (Fintype.card Fq) ^ (v * (l - 1)) := by
    calc
      Fintype.card T = T.ncard := Set.fintypeCard_eq_ncard T
      _ ≤ 2 * F.totalDegree * (Fintype.card Fq) ^ (v * (l - 1)) := hgrid
  let phiPre : Pre → T := fun z => ⟨derivMap z.1, z.2⟩
  let Fiber (y : T) := {z : Pre // phiPre z = y}
  have hPrecard : Fintype.card Pre = ∑ y : T, Fintype.card (Fiber y) := by
    have hcard : Fintype.card (Σ y : T, Fiber y) = Fintype.card Pre :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv phiPre)
    rw [Fintype.card_sigma] at hcard
    exact hcard.symm
  have hFiber (y : T) : Fintype.card (Fiber y) ≤
      (Fintype.card Fq) ^ ((v + p - 1) / p) := by
    let derivFiber : Fiber y → {b : B // Polynomial.derivative (b : Polynomial Fq) =
        (y.1.1 : Polynomial Fq)} := fun z => ⟨z.1.1.1, by
          have h := congrArg (fun d : D => (d.1 : Polynomial Fq))
            (congrArg Subtype.val z.2)
          simpa [phiPre, derivMap] using h⟩
    have hinj : Function.Injective derivFiber := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val hab
      · have ha := congrArg (fun d : D => d.2) (congrArg Subtype.val a.2)
        have hb := congrArg (fun d : D => d.2) (congrArg Subtype.val b.2)
        exact ha.trans hb.symm
    calc
      Fintype.card (Fiber y) ≤
          Fintype.card {b : B // Polynomial.derivative (b : Polynomial Fq) =
            (y.1.1 : Polynomial Fq)} := Fintype.card_le_of_injective derivFiber hinj
      _ ≤ (Fintype.card Fq) ^ ((v + p - 1) / p) :=
        s3f6a_derivative_fiber_card_le (Fq := Fq) p v hp (y.1.1 : Polynomial Fq)
  have hsum : (∑ y : T, Fintype.card (Fiber y)) ≤
      Fintype.card T * (Fintype.card Fq) ^ ((v + p - 1) / p) := by
    calc
      _ ≤ ∑ _y : T, (Fintype.card Fq) ^ ((v + p - 1) / p) :=
        Finset.sum_le_sum fun y _ => hFiber y
      _ = Fintype.card T * (Fintype.card Fq) ^ ((v + p - 1) / p) := by simp
  have hPrebound : Fintype.card Pre ≤
      (2 * F.totalDegree * (Fintype.card Fq) ^ (v * (l - 1))) *
        (Fintype.card Fq) ^ ((v + p - 1) / p) := by
    calc
      Fintype.card Pre = ∑ y : T, Fintype.card (Fiber y) := hPrecard
      _ ≤ Fintype.card T * (Fintype.card Fq) ^ ((v + p - 1) / p) := hsum
      _ ≤ _ := Nat.mul_le_mul_right _ hTcard
  have hsource : A.ncard = Fintype.card Pre := by
    rw [hAcard, hA'Pre, ← Set.fintypeCard_eq_ncard]
  rw [hsource]
  have hexp : v * (l - 1) + (v + p - 1) / p =
      l * v - v + (v + p - 1) / p := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm v l]
  calc
    Fintype.card Pre ≤
        (2 * F.totalDegree * (Fintype.card Fq) ^ (v * (l - 1))) *
          (Fintype.card Fq) ^ ((v + p - 1) / p) := hPrebound
    _ = (2 * F.totalDegree) * (Fintype.card Fq) ^
        (l * v - v + (v + p - 1) / p) := by
      calc
        _ = (2 * F.totalDegree) *
            ((Fintype.card Fq) ^ (v * (l - 1)) *
              (Fintype.card Fq) ^ ((v + p - 1) / p)) := by ring
        _ = _ := by rw [← pow_add, hexp]

end CarlitzAxSchanuel
