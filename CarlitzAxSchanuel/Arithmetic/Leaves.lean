module

public import CarlitzAxSchanuel.Defs
public import CarlitzAxSchanuel.Foundations.FactorialAlignment

@[expose] public section

set_option warningAsError false

/-!
# Factorial arithmetic and counting

Elementary arithmetic of Carlitz factorials and bracket polynomials, together with prime
counting estimates. Notation: `q = Fintype.card Fq`, `D = Carlitz.D`,
`T_h = θ^{q^h} = Carlitz.Tpow Fq h`, `K_j = Carlitz.K Fq j` (a polynomial over `Fq[θ]`),
and `[N] = θ^{q^N} − θ = Carlitz.bracket Fq N`.
-/

namespace CarlitzAxSchanuel.Arithmetic

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- L2.F1. `[N]` is squarefree (`N ≥ 1`), and a monic irreducible `π` divides it
iff `deg π ∣ N`. -/
theorem bracket_squarefree (N : ℕ) (hN : 1 ≤ N) : Squarefree (Carlitz.bracket Fq N) := by
  letI finiteFq : Finite Fq := Finite.of_fintype Fq
  obtain ⟨p, hpchar⟩ := CharP.exists Fq
  letI charFq : CharP Fq p := hpchar
  obtain ⟨m, _, hcard⟩ := FiniteField.card Fq p
  have hm : 0 < (m : ℕ) := m.2
  have hpos : 0 < (m : ℕ) * N := Nat.mul_pos hm hN
  have hp_dvd : p ∣ Fintype.card Fq ^ N := by
    rw [hcard, ← pow_mul]
    refine ⟨p ^ (m * N - 1), ?_⟩
    calc
      p ^ ((m : ℕ) * N) = p ^ ((m : ℕ) * N - 1 + 1) := by congr 1; omega
      _ = p ^ (m * N - 1) * p := by rw [pow_succ]
      _ = p * p ^ (m * N - 1) := by ring
  have hcast : ((Fintype.card Fq ^ N : ℕ) : Fq) = 0 :=
    (CharP.cast_eq_zero_iff Fq p _).2 hp_dvd
  have hqcast : ((Carlitz.q Fq ^ N : ℕ) : Fq) = 0 := by
    change ((Fintype.card Fq ^ N : ℕ) : Fq) = 0
    exact hcast
  have hder : Polynomial.derivative (Carlitz.bracket Fq N) = -1 := by
    simp only [Carlitz.bracket, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      hqcast, Polynomial.derivative_X]
    simp
  intro g hdiv
  have hgder : g ∣ Polynomial.derivative (Carlitz.bracket Fq N) := by
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, Polynomial.derivative_mul, Polynomial.derivative_mul]
    have hsum : g ∣ Polynomial.derivative g * g + g * Polynomial.derivative g :=
      dvd_add ⟨Polynomial.derivative g, by ring⟩ ⟨Polynomial.derivative g, by ring⟩
    apply dvd_add
    · exact dvd_mul_of_dvd_left hsum k
    · exact ⟨g * Polynomial.derivative k, by ring⟩
  rw [hder] at hgder
  exact isUnit_iff_dvd_one.mpr (by simpa using hgder)

theorem irreducible_dvd_bracket_iff (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic)
    (hi : Irreducible π) : π ∣ Carlitz.bracket Fq N ↔ π.natDegree ∣ N := by
  letI finiteFq : Finite Fq := Finite.of_fintype Fq
  have h := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := N)
  simpa [Carlitz.bracket, Carlitz.q, Nat.card_eq_fintype_card] using h.symm

/-- L2.F3. For `j < N`, a monic irreducible of degree `N` does not divide `D_j`. -/
theorem not_dvd_D_of_lt {N j : ℕ} (hj : j < N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) : ¬ π ∣ Carlitz.D (Fq := Fq) j := by
  induction j with
  | zero =>
      intro hdiv
      have hunit : IsUnit π := isUnit_iff_dvd_one.mpr (by simpa [Carlitz.D] using hdiv)
      exact hi.not_isUnit hunit
  | succ j ih =>
      rw [Carlitz.D_succ]
      intro hdiv
      rcases hi.prime.dvd_mul.mp hdiv with hbr | hpow
      · have hdeg := (irreducible_dvd_bracket_iff (j + 1) (by omega) hm hi).mp hbr
        rw [hd] at hdeg
        exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdeg
      · exact ih (by omega) (hi.prime.dvd_of_dvd_pow hpow)

/-- If a prime divides neither the second factor nor the squarefree first factor,
then its square cannot divide their product. -/
theorem not_sq_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R] {p a b : R}
    (hp : Prime p) (hpa : ¬ p ^ 2 ∣ a) (hpb : ¬ p ∣ b) : ¬ p ^ 2 ∣ a * b := by
  intro hab
  have hpab : p ∣ a * b := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hab
  rcases hp.dvd_mul.mp hpab with hpa' | hpb'
  · rcases hpa' with ⟨c, rfl⟩
    rcases hab with ⟨d, hd⟩
    have hcancel : c * b = p * d := by
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (c * b) = (p * c) * b := by ring
        _ = p ^ 2 * d := hd
        _ = p * (p * d) := by ring
    have hpc : p ∣ c := hp.dvd_mul.mp ⟨d, hcancel⟩ |>.resolve_right hpb
    rcases hpc with ⟨e, rfl⟩
    apply hpa
    exact ⟨e, by ring⟩
  · exact hpb hpb'

/-- L2.F2. A monic irreducible of degree `N ≥ 1` divides `D_N` exactly once. -/
theorem irreducible_dvd_D (N : ℕ) (hN : 1 ≤ N) {π : Fq[X]} (hm : π.Monic) (hi : Irreducible π)
    (hd : π.natDegree = N) : π ∣ Carlitz.D (Fq := Fq) N ∧ ¬ π ^ 2 ∣ Carlitz.D (Fq := Fq) N := by
  have hnd : π.natDegree ∣ N := by simpa [hd]
  have hbr : π ∣ Carlitz.bracket Fq N :=
    (irreducible_dvd_bracket_iff N hN hm hi).2 hnd
  have hNsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
  rw [← hNsucc, Carlitz.D_succ]
  rw [hNsucc]
  refine ⟨dvd_mul_of_dvd_left hbr _, ?_⟩
  have hA : ¬ π ∣ (Carlitz.D (Fq := Fq) (N - 1)) ^ Fintype.card Fq := by
    intro h
    apply not_dvd_D_of_lt (N := N) (j := N - 1) (by omega) hm hi hd
    exact hi.prime.dvd_of_dvd_pow h
  have hbr2 : ¬ π ^ 2 ∣ Carlitz.bracket Fq N := by
    intro h
    have hu := (bracket_squarefree N hN) π (by simpa [pow_two] using h)
    exact hi.not_isUnit hu
  exact not_sq_dvd_mul_of_not_dvd hi.prime hbr2 hA

/-- L2.F4. `D_{N+j} = D_N^{q^j} · K_j(T_{N+j})`. -/
theorem D_add (N j : ℕ) :
    Carlitz.D (Fq := Fq) (N + j) =
      Carlitz.D (Fq := Fq) N ^ (Fintype.card Fq ^ j) *
        (Carlitz.K Fq j).eval (Carlitz.Tpow Fq (N + j)) := by
  have h := Carlitz.D_factorial_identity (Fq := Fq) (N + j) j (Nat.le_add_left j N)
  have hsub : N + j - j = N := by omega
  rw [hsub] at h
  rw [h, Carlitz.eval_K]
  rfl

/-- L2.F5. `T_{N+j} − T_j = [N]^{q^j}`. -/
theorem Tpow_add_sub (N j : ℕ) :
    Carlitz.Tpow Fq (N + j) - Carlitz.Tpow Fq j = Carlitz.bracket Fq N ^ (Fintype.card Fq ^ j) := by
  have h := Carlitz.bracket_frobenius (Fq := Fq) N j
  simpa [Carlitz.Tpow, Carlitz.q] using h.symm

/-- L2.F6. `K_j(T_j) = D_j`. -/
theorem K_eval_Tpow (j : ℕ) : (Carlitz.K Fq j).eval (Carlitz.Tpow Fq j) = Carlitz.D (Fq := Fq) j := by
  rw [Carlitz.eval_K]
  have h := Carlitz.D_factorial_identity (Fq := Fq) j j (le_refl j)
  rw [Nat.sub_self, Carlitz.D_zero, one_pow, one_mul] at h
  exact h.symm

/-- Number of indices `i < N` divisible by a positive integer `p`. -/
lemma card_multiples_fin (N p : ℕ) (hp : 0 < p) :
    Fintype.card {i : Fin N // p ∣ (i : ℕ)} = (N + p - 1) / p := by
  classical
  let c := (N + p - 1) / p
  have hpc : p * c ≤ N + p - 1 := Nat.mul_div_le (N + p - 1) p
  have hNle : N ≤ p * c := by
    have hdm := Nat.div_add_mod (N + p - 1) p
    have hr := Nat.mod_lt (N + p - 1) hp
    change p * c + (N + p - 1) % p = N + p - 1 at hdm
    omega
  have hlt : ∀ k : Fin c, p * (k : ℕ) < N := by
    intro k
    have hk : (k : ℕ) + 1 ≤ c := Nat.succ_le_of_lt k.isLt
    have h1 : p * ((k : ℕ) + 1) ≤ p * c := Nat.mul_le_mul_left p hk
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  let f : Fin c → {i : Fin N // p ∣ (i : ℕ)} := fun k =>
    ⟨⟨p * (k : ℕ), hlt k⟩, ⟨(k : ℕ), rfl⟩⟩
  let g : {i : Fin N // p ∣ (i : ℕ)} → Fin c := fun i =>
    ⟨(i.1 : ℕ) / p, by
      by_contra hnot
      have hc_le : c ≤ (i.1 : ℕ) / p := Nat.le_of_not_lt hnot
      have hmul : p * c ≤ p * ((i.1 : ℕ) / p) := Nat.mul_le_mul_left p hc_le
      have hdiv : p * ((i.1 : ℕ) / p) = (i.1 : ℕ) := Nat.mul_div_cancel' i.2
      have hltN : (i.1 : ℕ) < N := i.1.isLt
      omega⟩
  have hfg : ∀ i, f (g i) = i := by
    intro i
    apply Subtype.ext
    apply Fin.ext
    exact Nat.mul_div_cancel' i.2
  have hgf : ∀ k, g (f k) = k := by
    intro k
    apply Fin.ext
    exact Nat.mul_div_cancel_left (k : ℕ) hp
  have heq := Fintype.card_congr (Equiv.mk f g hgf hfg)
  simpa [c] using heq.symm

/-- Number of indices `i < N` not divisible by a positive integer `p`. -/
lemma card_not_multiples_fin (N p : ℕ) (hp : 0 < p) :
    Fintype.card {i : Fin N // ¬ p ∣ (i : ℕ)} = N - (N + p - 1) / p := by
  classical
  have h := Fintype.card_subtype_compl (α := Fin N) (fun i : Fin N => p ∣ (i : ℕ))
  simpa [Fintype.card_fin, card_multiples_fin N p hp] using h

/-- L2.C1. Derivatives of monic polynomials of degree `N`: each value is taken by at most
`q^{⌈N/p⌉}` of them (the coefficients in degrees divisible by `p` are free). -/
theorem card_monic_with_derivative_le (N : ℕ) (b : Fq[X]) :
    ({π : Fq[X] | π.Monic ∧ π.natDegree = N ∧ derivative π = b} : Set Fq[X]).ncard ≤
      Fintype.card Fq ^ ((N + ringChar Fq - 1) / ringChar Fq) := by
  classical
  let p := ringChar Fq
  have hp : 0 < p := (CharP.char_is_prime Fq p).pos
  let s : Set Fq[X] := {π : Fq[X] | π.Monic ∧ π.natDegree = N ∧ derivative π = b}
  let I := {i : Fin N // p ∣ (i : ℕ)}
  let φ : Fq[X] → (I → Fq) := fun π i => π.coeff (i : ℕ)
  have hinj : Set.InjOn φ s := by
    intro x hx y hy hφ
    have hder : derivative x = derivative y := by rw [hx.2.2, hy.2.2]
    apply Polynomial.ext
    intro n
    by_cases hn : n < N
    · by_cases hpdiv : p ∣ n
      · have h := congrFun hφ (⟨⟨n, hn⟩, hpdiv⟩ : I)
        exact h
      · have hpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => hpdiv (h0 ▸ dvd_zero p))
        have hcast : (n : Fq) ≠ 0 := by
          intro hzero
          exact hpdiv ((CharP.cast_eq_zero_iff Fq p n).mp hzero)
        have hcoeff := congrArg (fun q : Fq[X] => q.coeff (n - 1)) hder
        simp only [Polynomial.coeff_derivative] at hcoeff
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hpos
        have hcastn : ((n - 1 : ℕ) : Fq) + 1 = (n : Fq) := by
          have h := Nat.cast_add (R := Fq) (n - 1) 1
          rw [Nat.cast_one, hsub] at h
          exact h.symm
        rw [hsub, hcastn] at hcoeff
        exact mul_right_cancel₀ hcast hcoeff
    · by_cases hN : n = N
      · rw [hN]
        have hxN : x.coeff N = 1 := by
          have h := hx.1.coeff_natDegree
          rwa [hx.2.1] at h
        have hyN : y.coeff N = 1 := by
          have h := hy.1.coeff_natDegree
          rwa [hy.2.1] at h
        rw [hxN, hyN]
      · have hxn : x.natDegree < n := by rw [hx.2.1]; omega
        have hyn : y.natDegree < n := by rw [hy.2.1]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hxn,
          Polynomial.coeff_eq_zero_of_natDegree_lt hyn]
  have hle := Set.ncard_le_ncard_of_injOn φ (t := Set.univ)
    (fun a _ => Set.mem_univ _) hinj
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun] at hle
  rw [card_multiples_fin N p hp] at hle
  exact hle

/-- L2.C2. The derivatives of monic polynomials of degree `N` take at most `q^{N − ⌈N/p⌉}` values. -/
theorem card_derivative_image_le (N : ℕ) :
    ((fun π : Fq[X] => derivative π) ''
        {π : Fq[X] | π.Monic ∧ π.natDegree = N} : Set Fq[X]).ncard ≤
      Fintype.card Fq ^ (N - (N + ringChar Fq - 1) / ringChar Fq) := by
  classical
  let p := ringChar Fq
  have hp : 0 < p := (CharP.char_is_prime Fq p).pos
  let s : Set Fq[X] := {π : Fq[X] | π.Monic ∧ π.natDegree = N}
  let t : Set Fq[X] := derivative '' s
  let I := {i : Fin N // ¬ p ∣ (i : ℕ)}
  let φ : Fq[X] → (I → Fq) := fun π i => π.coeff (i : ℕ)
  have hdet : ∀ x ∈ s, ∀ y ∈ s, φ x = φ y → derivative x = derivative y := by
    intro x hx y hy hφ
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    have hcast : (↑j + 1 : Fq) = ((j + 1 : ℕ) : Fq) := by push_cast; ring
    rw [hcast]
    by_cases hpdiv : p ∣ (j + 1)
    · have hzero : ((j + 1 : ℕ) : Fq) = 0 :=
        (CharP.cast_eq_zero_iff Fq p (j + 1)).mpr hpdiv
      rw [hzero, mul_zero, mul_zero]
    · by_cases hlt : j + 1 < N
      · have h : x.coeff (j + 1) = y.coeff (j + 1) :=
          congrFun hφ (⟨⟨j + 1, hlt⟩, hpdiv⟩ : I)
        rw [h]
      · by_cases heq : j + 1 = N
        · have hxN : x.coeff N = 1 := by
            have h := hx.1.coeff_natDegree
            rwa [hx.2] at h
          have hyN : y.coeff N = 1 := by
            have h := hy.1.coeff_natDegree
            rwa [hy.2] at h
          rw [heq, hxN, hyN]
        · have hxn : x.natDegree < j + 1 := by rw [hx.2]; omega
          have hyn : y.natDegree < j + 1 := by rw [hy.2]; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hxn,
            Polynomial.coeff_eq_zero_of_natDegree_lt hyn]
  let ψ : Fq[X] → (I → Fq) := fun b =>
    if hb : b ∈ t then
      φ (Classical.choose (hb))
    else fun _ => 0
  have hinj : Set.InjOn ψ t := by
    intro b1 hb1 b2 hb2 hψ
    have hspec1 := Classical.choose_spec (hb1)
    have hspec2 := Classical.choose_spec (hb2)
    have hψ1 : ψ b1 = φ (Classical.choose (hb1)) := by
      simp [ψ, hb1]
    have hψ2 : ψ b2 = φ (Classical.choose (hb2)) := by
      simp [ψ, hb2]
    have hφeq : φ (Classical.choose (hb1)) =
        φ (Classical.choose (hb2)) := by
      rw [← hψ1, ← hψ2, hψ]
    have hder := hdet _ hspec1.1 _ hspec2.1 hφeq
    rw [← hspec1.2, ← hspec2.2]
    exact hder
  have hle := Set.ncard_le_ncard_of_injOn ψ (t := Set.univ)
    (fun a _ => Set.mem_univ _) hinj
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun] at hle
  rw [card_not_multiples_fin N p hp] at hle
  exact hle

/-- L2.C3. A nonzero polynomial has at most `deg f / N` monic irreducible divisors of degree `N ≥ 1`. -/
theorem card_irreducible_factors_le {f : Fq[X]} (hf : f ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧ π ∣ f} : Set Fq[X]).ncard ≤
      f.natDegree / N := by
  classical
  let S : Set Fq[X] := {π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧ π ∣ f}
  haveI : Fintype {g : Fq[X] // g.Monic ∧ g ∣ f} := Polynomial.fintypeSubtypeMonicDvd f hf
  have hSfin : S.Finite := by
    have hsub : S ⊆ (fun g : {g : Fq[X] // g.Monic ∧ g ∣ f} => (g : Fq[X])) ''
        Set.univ := by
      intro π hπ
      exact ⟨⟨π, hπ.1, hπ.2.2.2⟩, Set.mem_univ _, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  let t : Finset Fq[X] := hSfin.toFinset
  have htcard : t.card = S.ncard := (Set.ncard_eq_toFinset_card S hSfin).symm
  have hpair : (t : Set Fq[X]).Pairwise (fun x y => IsCoprime x y) := by
    intro x hx y hy hne
    have hxS := hSfin.mem_toFinset.mp hx
    have hyS := hSfin.mem_toFinset.mp hy
    rw [hxS.2.1.coprime_iff_not_dvd]
    intro hdvd
    rcases (hyS.2.1.dvd_iff).mp hdvd with hunit | hassoc
    · exact hxS.2.1.not_isUnit hunit
    · exact hne (Polynomial.eq_of_monic_of_associated hxS.1 hyS.1 hassoc.symm)
  have hprod_dvd : t.prod id ∣ f := by
    refine Finset.prod_dvd_of_coprime hpair ?_
    intro π hπ
    exact (hSfin.mem_toFinset.mp hπ).2.2.2
  have hprod_ne : t.prod id ≠ 0 := by
    intro h0
    rcases hprod_dvd with ⟨c, hc⟩
    rw [h0, zero_mul] at hc
    exact hf hc
  have hdeg : (t.prod id).natDegree = t.card * N := by
    have hmonic : ∀ π ∈ t, (id π : Fq[X]).Monic := by
      intro π hπ
      exact (hSfin.mem_toFinset.mp hπ).1
    rw [Polynomial.natDegree_prod_of_monic t id hmonic]
    have hsum : (∑ i ∈ t, (id i).natDegree) = ∑ i ∈ t, N := by
      apply Finset.sum_congr rfl
      intro π hπ
      exact (hSfin.mem_toFinset.mp hπ).2.2.1
    rw [hsum]
    simp [mul_comm]
  have hle : t.card * N ≤ f.natDegree := by
    rw [← hdeg]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hf
  rw [← htcard]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < N)).mpr hle

end CarlitzAxSchanuel.Arithmetic
