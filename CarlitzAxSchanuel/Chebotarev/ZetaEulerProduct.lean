module

public import CarlitzAxSchanuel.Chebotarev.ZetaRationality
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.NumberTheory.Divisors

public section

namespace CarlitzAxSchanuel.Chebotarev

open TauCeti AlgebraicGeometry PowerSeries

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

@[expose] noncomputable def placeCount (d : ℕ) : ℕ :=
  {P : Place k F | P.degree = d}.ncard

@[expose] noncomputable def logDerivCoeffNat (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * placeCount (k := k) (F := F) d

@[expose] noncomputable def eulerLogDeriv : PowerSeries ℚ :=
  PowerSeries.mk fun n => (logDerivCoeffNat (k := k) (F := F) n : ℚ)

abbrev EffDiv (n : ℕ) :=
  {D : Divisor k F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}

lemma finite_effDiv (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    Finite (EffDiv (k := k) (F := F) n) := by
  have h : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.Finite :=
    (Divisor.finite_setOf_nonneg_degree_le hF n).subset (by
      intro D hD
      exact ⟨hD.1, le_of_eq hD.2⟩)
  exact h.to_subtype

lemma degree_nsmul_ofPoint (P : Place k F) (k : ℕ) :
    Divisor.degree ((k : ℕ) • WeilDivisor.ofPoint P) = (k : ℤ) * (P.degree : ℤ) := by
  rw [map_nsmul, Divisor.degree_ofPoint]
  simp


lemma effectiveDivisorCount_eq_natCard (m : ℕ) :
    effectiveDivisorCount k F m = Nat.card (EffDiv (k := k) (F := F) m) := by
  rw [effectiveDivisorCount_def, Set.ncard_ofPred]

lemma point_mul_degree_le_degree {D : Divisor k F} (hD : 0 ≤ D) (P : Place k F) :
    WeilDivisor.coeff D P * (P.degree : ℤ) ≤ Divisor.degree D := by
  rcases eq_or_ne (WeilDivisor.coeff D P) 0 with h | h
  · rw [h, zero_mul]
    exact Divisor.degree_nonneg hD
  · rw [Divisor.degree_eq_sum_support]
    exact Finset.single_le_sum
      (fun Q _ => mul_nonneg (WeilDivisor.coeff_le_coeff hD Q) (Int.natCast_nonneg _))
      (WeilDivisor.mem_support_iff.mpr h)

lemma sum_nat_eq_sum_card_le {α : Type*} [Fintype α] (b : α → ℕ) {N : ℕ}
    (hb : ∀ x, b x ≤ N) :
    ∑ x : α, b x =
      ∑ c ∈ Finset.range N, Fintype.card {x : α // c + 1 ≤ b x} := by
  calc
    ∑ x : α, b x =
        ∑ x : α, ∑ c ∈ Finset.range N, (if c + 1 ≤ b x then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
      have hfilter : (Finset.range N).filter (fun c => c + 1 ≤ b x) = Finset.range (b x) := by
        have hx := hb x
        ext c
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilter, Finset.card_range]
    _ = ∑ c ∈ Finset.range N, ∑ x : α, (if c + 1 ≤ b x then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ c ∈ Finset.range N, Fintype.card {x : α // c + 1 ≤ b x} := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.card_filter (p := fun x => c + 1 ≤ b x) (s := Finset.univ)]
      rw [Fintype.card_subtype]

noncomputable def subPointEquiv (P : Place k F) (c n : ℕ)
    (hcn : c * P.degree ≤ n) :
    {B : EffDiv (k := k) (F := F) n // c ≤ (B.1.coeff P).toNat} ≃
      EffDiv (k := k) (F := F) (n - c * P.degree) := by
  let L : Divisor k F := (c : ℕ) • WeilDivisor.ofPoint P
  have hLcoeff_self : WeilDivisor.coeff L P = (c : ℤ) := by
    simp [L, WeilDivisor.coeff_nsmul]
  have hLcoeff_ne (Q : Place k F) (hQ : Q ≠ P) : WeilDivisor.coeff L Q = 0 := by
    simp [L, hQ]
  have hLdeg : Divisor.degree L = (c : ℤ) * (P.degree : ℤ) := degree_nsmul_ofPoint P c
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro B
    let D : Divisor k F := B.1.1 - L
    have hnonneg : 0 ≤ D := by
      rw [WeilDivisor.nonneg_iff]
      intro Q
      rw [show D = B.1.1 - L from rfl, WeilDivisor.coeff_sub]
      by_cases hQ : Q = P
      · subst hQ
        rw [hLcoeff_self]
        have hle : c ≤ (B.1.1.coeff Q).toNat := B.2
        have hc : 0 ≤ B.1.1.coeff Q := WeilDivisor.coeff_le_coeff B.1.2.1 Q
        have hto : ((B.1.1.coeff Q).toNat : ℤ) = B.1.1.coeff Q :=
          Int.toNat_of_nonneg hc
        have hcast : (c : ℤ) ≤ B.1.1.coeff Q := by
          rw [← hto]
          exact_mod_cast hle
        omega
      · rw [hLcoeff_ne Q hQ, sub_zero]
        exact WeilDivisor.coeff_le_coeff B.1.2.1 Q
    have hdeg : Divisor.degree D = ((n - c * P.degree : ℕ) : ℤ) := by
      rw [show D = B.1.1 - L from rfl, map_sub, hLdeg, B.1.2.2]
      rw [Nat.cast_sub hcn, Nat.cast_mul]
    exact ⟨D, hnonneg, hdeg⟩
  · intro A
    let D : Divisor k F := A.1 + L
    have hnonneg : 0 ≤ D := by
      rw [WeilDivisor.nonneg_iff]
      intro Q
      rw [show D = A.1 + L from rfl, WeilDivisor.coeff_add]
      have ha : 0 ≤ A.1.coeff Q := WeilDivisor.coeff_le_coeff A.2.1 Q
      have hl : 0 ≤ L.coeff Q := by
        by_cases hQ : Q = P
        · subst hQ; rw [hLcoeff_self]; positivity
        · rw [hLcoeff_ne Q hQ]
      omega
    have hdeg : Divisor.degree D = (n : ℤ) := by
      rw [show D = A.1 + L from rfl, map_add, hLdeg, A.2.2]
      rw [Nat.cast_sub hcn, Nat.cast_mul]
      ring
    refine ⟨⟨D, hnonneg, hdeg⟩, ?_⟩
    have hcoeff : WeilDivisor.coeff D P = A.1.coeff P + (c : ℤ) := by
      rw [show D = A.1 + L from rfl, WeilDivisor.coeff_add, hLcoeff_self]
    have hnonnegP : 0 ≤ D.coeff P := WeilDivisor.coeff_le_coeff hnonneg P
    have hA : 0 ≤ A.1.coeff P := WeilDivisor.coeff_le_coeff A.2.1 P
    have hcast : (c : ℤ) ≤ D.coeff P := by omega
    exact (Int.le_toNat hnonnegP).mpr hcast
  · intro B
    apply Subtype.ext
    apply Subtype.ext
    change (B.1.1 - L) + L = B.1.1
    exact sub_add_cancel _ _
  · intro A
    apply Subtype.ext
    change (A.1 + L) - L = A.1
    exact add_sub_cancel_right _ _

lemma natCard_subPoint_subtype
    (P : Place k F) (c n : ℕ) :
    Nat.card {B : EffDiv (k := k) (F := F) n // c + 1 ≤ (B.1.coeff P).toNat} =
      if (c + 1) * P.degree ≤ n then
        effectiveDivisorCount k F (n - (c + 1) * P.degree) else 0 := by
  classical
  by_cases h : (c + 1) * P.degree ≤ n
  · rw [ite_eq_left h, effectiveDivisorCount_eq_natCard]
    exact Nat.card_congr (subPointEquiv (k := k) (F := F) P (c + 1) n h)
  · rw [ite_eq_right h]
    have : IsEmpty {B : EffDiv (k := k) (F := F) n // c + 1 ≤ (B.1.coeff P).toNat} := by
      refine ⟨fun B => ?_⟩
      have hnonneg : 0 ≤ B.1.1.coeff P := WeilDivisor.coeff_le_coeff B.1.2.1 P
      have hB : ((c + 1 : ℕ) : ℤ) ≤ B.1.1.coeff P := by
        calc ((c + 1 : ℕ) : ℤ) ≤ ((B.1.1.coeff P).toNat : ℤ) := by exact_mod_cast B.2
          _ = B.1.1.coeff P := Int.toNat_of_nonneg hnonneg
      have hmul : ((c + 1 : ℕ) : ℤ) * (P.degree : ℤ) ≤
          B.1.1.coeff P * (P.degree : ℤ) :=
        mul_le_mul_of_nonneg_right hB (Int.natCast_nonneg _)
      have hdeg := point_mul_degree_le_degree B.1.2.1 P
      have hleInt : (((c + 1) * P.degree : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [Nat.cast_mul]
        calc ((c + 1 : ℕ) : ℤ) * (P.degree : ℤ)
            ≤ B.1.1.coeff P * (P.degree : ℤ) := hmul
          _ ≤ Divisor.degree B.1.1 := hdeg
          _ = (n : ℤ) := B.1.2.2
      exact h (by exact_mod_cast hleInt)
    exact Nat.card_of_isEmpty

lemma placeCount_eq_card_filter (hF : IsFunctionField k F) [Finite k]
    {d n : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    placeCount (k := k) (F := F) d =
      ((Place.finite_setOf_degree_le hF n).toFinset.filter (fun P => P.degree = d)).card := by
  have hdle : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
  have hfinD : {P : Place k F | P.degree = d}.Finite :=
    (Place.finite_setOf_degree_le hF d).subset (by
      intro P hP
      simp only [Set.mem_ofPred_eq] at hP ⊢
      omega)
  rw [placeCount, Set.ncard_eq_toFinset_card _ hfinD]
  congr 1
  ext P
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
  constructor
  · intro hP
    exact ⟨by rw [hP]; exact hdle, hP⟩
  · intro hP
    exact hP.2

theorem logDerivCoeffNat_eq_placeSum (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    logDerivCoeffNat (k := k) (F := F) n =
      ∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset,
        if P.degree ∣ n then P.degree else 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [logDerivCoeffNat, Nat.divisors_zero, Finset.sum_empty]
    symm
    rw [Finset.sum_eq_zero]
    intro P hP
    have hle : P.degree ≤ 0 := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hP
    have hpos := Place.one_le_degree_of_isFunctionField P hF
    omega
  · rw [logDerivCoeffNat]
    have hpoint : ∀ P ∈ (Place.finite_setOf_degree_le hF n).toFinset,
        (if P.degree ∣ n then P.degree else 0) =
          ∑ d ∈ n.divisors, if P.degree = d then d else 0 := by
      intro P _
      rw [Finset.sum_ite_eq (s := n.divisors) (a := P.degree) (b := fun d => d)]
      by_cases hdn : P.degree ∣ n
      · have hmem : P.degree ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩
        rw [ite_eq_left hmem, ite_eq_left hdn]
      · have hnot : P.degree ∉ n.divisors := fun h => hdn (Nat.dvd_of_mem_divisors h)
        rw [ite_eq_right hnot, ite_eq_right hdn]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, smul_eq_mul, ← placeCount_eq_card_filter hF hn hd, mul_comm]

lemma sum_dvd_eq (a : ℕ → ℕ) {d n : ℕ} (hd : 0 < d) :
    (∑ i ∈ Finset.range n, if d ∣ (n - i) then a i * d else 0) =
      ∑ c ∈ Finset.range n,
        if (c + 1) * d ≤ n then a (n - (c + 1) * d) * d else 0 := by
  classical
  rw [← Finset.sum_filter (p := fun i => d ∣ (n - i))
    (f := fun i => a i * d) (s := Finset.range n)]
  rw [← Finset.sum_filter (p := fun c => (c + 1) * d ≤ n)
    (f := fun c => a (n - (c + 1) * d) * d) (s := Finset.range n)]
  let s := (Finset.range n).filter (fun i => d ∣ (n - i))
  let t := (Finset.range n).filter (fun c => (c + 1) * d ≤ n)
  change ∑ i ∈ s, a i * d = ∑ c ∈ t, a (n - (c + 1) * d) * d
  refine Finset.sum_nbij' (fun i => (n - i) / d - 1)
    (fun c => n - (c + 1) * d) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hiN : i < n := Finset.mem_range.mp hi'.1
    have hdiv : d ∣ n - i := hi'.2
    have hpos : 0 < n - i := by omega
    have hkpos : 0 < (n - i) / d := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd
    have h_eq : (n - i) / d * d = n - i := Nat.div_mul_cancel hdiv
    have hk_le : (n - i) / d ≤ n := by
      calc (n - i) / d ≤ n - i := Nat.div_le_self _ _
        _ ≤ n := Nat.sub_le _ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hk1 : 1 ≤ (n - i) / d := hkpos
    rw [show ((n - i) / d - 1) + 1 = (n - i) / d from Nat.sub_add_cancel hk1, h_eq]
    exact Nat.sub_le n i
  · intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hcN : c < n := Finset.mem_range.mp hc'.1
    have hcle : (c + 1) * d ≤ n := hc'.2
    have hposprod : 0 < (c + 1) * d := Nat.mul_pos (Nat.succ_pos c) hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hsub : n - (n - (c + 1) * d) = (c + 1) * d := Nat.sub_sub_self hcle
    rw [hsub]
    exact ⟨c + 1, by rw [mul_comm]⟩
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hiN : i < n := Finset.mem_range.mp hi'.1
    have hdiv : d ∣ n - i := hi'.2
    have hpos : 0 < n - i := by omega
    have hkpos : 0 < (n - i) / d := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd
    have hk1 : 1 ≤ (n - i) / d := hkpos
    change n - (((n - i) / d - 1) + 1) * d = i
    rw [Nat.sub_add_cancel hk1, Nat.div_mul_cancel hdiv]
    omega
  · intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hcle : (c + 1) * d ≤ n := hc'.2
    change (n - (n - (c + 1) * d)) / d - 1 = c
    rw [Nat.sub_sub_self hcle, Nat.mul_div_cancel _ hd]
    omega
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hiN : i < n := Finset.mem_range.mp hi'.1
    have hdiv : d ∣ n - i := hi'.2
    have hpos : 0 < n - i := by omega
    have hkpos : 0 < (n - i) / d := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd
    have hk1 : 1 ≤ (n - i) / d := hkpos
    change a i * d = a (n - (((n - i) / d - 1) + 1) * d) * d
    rw [Nat.sub_add_cancel hk1, Nat.div_mul_cancel hdiv,
      Nat.sub_sub_self (by omega : i ≤ n)]

lemma degree_eq_sum_coeff_toNat {D : Divisor k F} (hD : 0 ≤ D) {n : ℕ}
    (hdeg : Divisor.degree D = (n : ℤ)) :
    n = ∑ P ∈ D.support, (WeilDivisor.coeff D P).toNat * P.degree := by
  have hsum : (n : ℤ) = ∑ P ∈ D.support,
      (((WeilDivisor.coeff D P).toNat * P.degree : ℕ) : ℤ) := by
    rw [← hdeg, Divisor.degree_eq_sum_support]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hc : 0 ≤ WeilDivisor.coeff D P := WeilDivisor.coeff_le_coeff hD P
    change WeilDivisor.coeff D P * (P.degree : ℤ) =
      (((WeilDivisor.coeff D P).toNat * P.degree : ℕ) : ℤ)
    rw [Nat.cast_mul, Int.toNat_of_nonneg hc]
  exact_mod_cast hsum

lemma placeSum_degree_le_eq (hF : IsFunctionField k F) [Finite k] {r n : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) :
    (∑ P ∈ (Place.finite_setOf_degree_le hF r).toFinset,
        if P.degree ∣ r then P.degree else 0) =
      ∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset,
        if P.degree ∣ r then P.degree else 0 := by
  refine Finset.sum_subset ?_ ?_
  · intro P hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
    omega
  · intro P hPn hPnotr
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPn hPnotr
    rw [ite_eq_right]
    intro hdiv
    exact hPnotr (Nat.le_of_dvd hr hdiv)

theorem nat_identity (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    n * effectiveDivisorCount k F n =
      ∑ i ∈ Finset.range n,
        effectiveDivisorCount k F i *
          logDerivCoeffNat (k := k) (F := F) (n - i) := by
  classical
  have hfin (m : ℕ) : Finite (EffDiv (k := k) (F := F) m) := finite_effDiv hF m
  let : ∀ m : ℕ, Fintype (EffDiv (k := k) (F := F) m) := fun m => Fintype.ofFinite _
  have hcard_eq (m : ℕ) :
      effectiveDivisorCount k F m =
        Fintype.card (EffDiv (k := k) (F := F) m) := by
    rw [effectiveDivisorCount_eq_natCard, Nat.card_eq_fintype_card]
  let S := (Place.finite_setOf_degree_le hF n).toFinset
  have hL : n * effectiveDivisorCount k F n =
      ∑ B : EffDiv (k := k) (F := F) n,
        ∑ P ∈ B.1.support, (WeilDivisor.coeff B.1 P).toNat * P.degree := by
    have hsum_const :
        (∑ _B : EffDiv (k := k) (F := F) n, n) =
          Fintype.card (EffDiv (k := k) (F := F) n) * n := by
      simp [Finset.sum_const, mul_comm]
    rw [hcard_eq n, mul_comm, ← hsum_const]
    refine Finset.sum_congr rfl fun B _ => ?_
    exact degree_eq_sum_coeff_toNat B.2.1 B.2.2
  have hsupport_to_S : ∀ B : EffDiv (k := k) (F := F) n,
      ∑ P ∈ B.1.support, (WeilDivisor.coeff B.1 P).toNat * P.degree =
        ∑ P ∈ S, (WeilDivisor.coeff B.1 P).toNat * P.degree := by
    intro B
    refine Finset.sum_subset ?_ ?_
    · intro P hP
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hne : WeilDivisor.coeff B.1 P ≠ 0 := WeilDivisor.mem_support_iff.mp hP
      have hle := Divisor.degree_le_degree_of_coeff_ne_zero B.2.1 hne
      rw [B.2.2] at hle
      exact_mod_cast hle
    · intro P _ hPnot
      have hzero : WeilDivisor.coeff B.1 P = 0 := by
        by_contra hne
        exact hPnot (WeilDivisor.mem_support_iff.mpr hne)
      rw [hzero]
      simp
  have hinner : ∀ P ∈ S,
      (∑ B : EffDiv (k := k) (F := F) n,
          (WeilDivisor.coeff B.1 P).toNat * P.degree) =
        ∑ c ∈ Finset.range n,
          (if (c + 1) * P.degree ≤ n then
            effectiveDivisorCount k F (n - (c + 1) * P.degree) else 0)
            * P.degree := by
    intro P _
    rw [← Finset.sum_mul]
    have hb : ∀ B : EffDiv (k := k) (F := F) n,
        (WeilDivisor.coeff B.1 P).toNat ≤ n := by
      intro B
      have hle : WeilDivisor.coeff B.1 P ≤ (n : ℤ) := by
        have h := Divisor.coeff_le_degree hF B.2.1 P
        rwa [B.2.2] at h
      exact Int.toNat_le.mpr hle
    rw [sum_nat_eq_sum_card_le (fun B : EffDiv (k := k) (F := F) n =>
      (WeilDivisor.coeff B.1 P).toNat) hb]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Nat.card_eq_fintype_card]
    rw [natCard_subPoint_subtype (k := k) (F := F) P c n]
  have hlogS : ∀ i ∈ Finset.range n,
      logDerivCoeffNat (k := k) (F := F) (n - i) =
        ∑ P ∈ S, if P.degree ∣ (n - i) then P.degree else 0 := by
    intro i hi
    have hiN : i < n := Finset.mem_range.mp hi
    have hr : 0 < n - i := by omega
    have hrn : n - i ≤ n := Nat.sub_le n i
    rw [logDerivCoeffNat_eq_placeSum hF (n - i)]
    exact placeSum_degree_le_eq hF hr hrn
  calc
    n * effectiveDivisorCount k F n
      = ∑ B : EffDiv (k := k) (F := F) n,
          ∑ P ∈ B.1.support, (WeilDivisor.coeff B.1 P).toNat * P.degree := hL
    _ = ∑ B : EffDiv (k := k) (F := F) n,
          ∑ P ∈ S, (WeilDivisor.coeff B.1 P).toNat * P.degree := by
        exact Finset.sum_congr rfl fun B _ => hsupport_to_S B
    _ = ∑ P ∈ S, ∑ B : EffDiv (k := k) (F := F) n,
          (WeilDivisor.coeff B.1 P).toNat * P.degree := by
        rw [Finset.sum_comm]
    _ = ∑ P ∈ S, ∑ c ∈ Finset.range n,
          (if (c + 1) * P.degree ≤ n then
            effectiveDivisorCount k F (n - (c + 1) * P.degree) else 0)
            * P.degree := by
        exact Finset.sum_congr rfl fun P hP => hinner P hP
    _ = ∑ P ∈ S, ∑ i ∈ Finset.range n,
          if P.degree ∣ (n - i) then
            effectiveDivisorCount k F i * P.degree else 0 := by
        refine Finset.sum_congr rfl fun P _ => ?_
        have hd : 0 < P.degree := Place.one_le_degree_of_isFunctionField P hF
        have hite : ∀ c ∈ Finset.range n,
            (if (c + 1) * P.degree ≤ n then
              effectiveDivisorCount k F (n - (c + 1) * P.degree) else 0)
                * P.degree =
              if (c + 1) * P.degree ≤ n then
                effectiveDivisorCount k F (n - (c + 1) * P.degree) * P.degree else 0 := by
          intro c _
          by_cases hc : (c + 1) * P.degree ≤ n
          · rw [ite_eq_left hc, ite_eq_left hc]
          · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
        rw [Finset.sum_congr rfl hite]
        rw [← sum_dvd_eq (fun i => effectiveDivisorCount k F i) hd]
    _ = ∑ P ∈ S, ∑ i ∈ Finset.range n,
          effectiveDivisorCount k F i *
            (if P.degree ∣ (n - i) then P.degree else 0) := by
        refine Finset.sum_congr rfl fun P _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hdiv : P.degree ∣ (n - i)
        · rw [ite_eq_left hdiv, ite_eq_left hdiv]
        · rw [ite_eq_right hdiv, ite_eq_right hdiv]
          simp
    _ = ∑ i ∈ Finset.range n,
          effectiveDivisorCount k F i *
            ∑ P ∈ S, if P.degree ∣ (n - i) then P.degree else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range n,
          effectiveDivisorCount k F i *
            logDerivCoeffNat (k := k) (F := F) (n - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hlogS i hi]

/-- The formal Euler product logarithmic derivative identity for the curve zeta function:
`X · Z'(X) = Z(X) · ∑_P deg(P) X^{deg P}/(1 - X^{deg P})`. -/
theorem X_mul_derivative_zetaSeries_eq (hF : IsFunctionField k F) [Finite k] :
    PowerSeries.X * PowerSeries.derivative (curveZetaSeries k F) =
      curveZetaSeries k F * eulerLogDeriv (k := k) (F := F) := by
  ext n
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mul]
      simp [eulerLogDeriv, logDerivCoeffNat, Nat.divisors_zero]
  | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ]
      simp only [coeff_curveZetaSeries, eulerLogDeriv, PowerSeries.coeff_mk]
      have hlast : (effectiveDivisorCount k F (m + 1) : ℚ) *
          (logDerivCoeffNat (k := k) (F := F) (m + 1 - (m + 1)) : ℚ) = 0 := by
        simp [logDerivCoeffNat, Nat.divisors_zero]
      rw [hlast, add_zero]
      have hid := nat_identity (k := k) (F := F) hF (m + 1)
      rw [mul_comm] at hid
      have hcast := congrArg (fun t : ℕ => (t : ℚ)) hid
      push_cast at hcast
      exact hcast

@[simp] theorem coeff_eulerLogDeriv (n : ℕ) :
    PowerSeries.coeff n (eulerLogDeriv (k := k) (F := F)) =
      (logDerivCoeffNat (k := k) (F := F) n : ℚ) :=
  PowerSeries.coeff_mk _ _

theorem effectiveDivisorCount_zero (hF : IsFunctionField k F) :
    effectiveDivisorCount k F 0 = 1 := by
  rw [effectiveDivisorCount_def]
  change {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (0 : ℤ)}.ncard = 1
  have hset : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (0 : ℤ)} = {0} := by
    ext D
    constructor
    · rintro ⟨h0, hdeg⟩
      exact (Divisor.degree_eq_zero_iff hF h0).mp hdeg
    · intro hD
      subst hD
      exact ⟨le_refl 0, by simp⟩
  rw [hset]
  simp

theorem constantCoeff_curveZetaSeries (hF : IsFunctionField k F) :
    PowerSeries.constantCoeff (curveZetaSeries k F) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_curveZetaSeries,
    effectiveDivisorCount_zero hF]
  simp

end CarlitzAxSchanuel.Chebotarev
