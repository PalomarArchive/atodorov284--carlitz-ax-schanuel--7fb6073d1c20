module

public import CarlitzAxSchanuel

@[expose] public section

/-!
# Frozen statements: consequences of the main theorems

Statements of the results of the paper beyond `carlitz_ax_schanuel` and
`carlitz_ax_schanuel_mixed`, frozen before their proofs. Every `sorry` below is an open
formalization task. This library is not imported by `CarlitzAxSchanuel`, so the main
development stays free of `sorry`. Numbering refers to `paper/notes/statements.md`.

* Theorem 1 as a special case of Theorem 2: `expRankSeries_one_zero`,
  `carlitz_ax_schanuel_of_mixed`.
* Rank-one remark: `scaledExp_functional_equation`, `carlitz_ax_schanuel_scaled`.
* Corollary 3 (intersections with translated graphs, formal form): `intersection_inequality`.
* Theorem 4(a), sharpness of the bound: `trdeg_graph_le`.
* Proposition 5: `phiPoly_endomorphisms`, `no_morphism_of_rank_ne`.
* Theorem 6 (inseparable restrictions): `inseparable_restriction`.
* Examples: `example_one_variable`, `example_frobenius_inputs`.

Still to be stated (they need more infrastructure): the algebraic subgroups `H_D` and the
graph-closure description of Theorem 4(a), Lemma 5' on sub-modules, and the analytic statements
over `ℂ_∞` (Corollary 3, analytic form; Theorem 4(b)).
-/

namespace CarlitzAxSchanuel

open Polynomial

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]

/-! ### Theorem 1 as a special case of Theorem 2 -/

/-- The rank-one series of order zero is the Carlitz exponential. -/
theorem expRankSeries_one_zero : expRankSeries (Fq := Fq) 1 0 = carlitzExp Fq := by
  sorry

/-- Theorem 1, to be derived from `carlitz_ax_schanuel_mixed` (one block, rank one, order
zero). Same statement as `carlitz_ax_schanuel`. -/
theorem carlitz_ax_schanuel_of_mixed
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (hx : LinearIndependent (RatFunc Fq) (x 𝔭))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸ 𝔭)) :
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n + h ∧
      AlgebraicIndependent C (fun i : s => graph (Fq := Fq) 𝔭 i.1) := by
  sorry

/-! ### Rank-one Drinfeld modules -/

variable (Fq) in
/-- The image of `θ` in `C`. -/
noncomputable def thetaC (C : Type*) [Field C] [Algebra (RatFunc Fq) C] : C :=
  algebraMap (RatFunc Fq) C RatFunc.X

/-- The scaled exponential `u⁻¹ e_C(u X)`, the exponential of the rank-one module
`θ + u^{q-1} τ`. -/
noncomputable def scaledExp (u : C) : PowerSeries C :=
  PowerSeries.mk fun m => u⁻¹ * u ^ m * algebraMap (RatFunc Fq) C (expCoeff Fq m)

/-- Functional equation: `f(θ X) = θ f(X) + u^{q-1} f(X)^q` for `f = u⁻¹ e_C(u X)`. -/
theorem scaledExp_functional_equation (u : C) (hu : u ≠ 0) :
    PowerSeries.rescale (thetaC Fq C) (scaledExp (Fq := Fq) u) =
      PowerSeries.C (thetaC Fq C) * scaledExp (Fq := Fq) u +
        PowerSeries.C (u ^ (Fintype.card Fq - 1)) * scaledExp (Fq := Fq) u ^ Fintype.card Fq := by
  sorry

/-- `u⁻¹ e_C(u X_i)` in `C⟦X₁,…,Xₙ⟧`. -/
noncomputable def scaledExpX (u : C) {n : ℕ} (i : Fin n) : MvPowerSeries (Fin n) C := fun m =>
  if m = Finsupp.single i (m i) then
    u⁻¹ * u ^ (m i) * algebraMap (RatFunc Fq) C (expCoeff Fq (m i))
  else 0

/-- Theorem 1 for every rank-one Drinfeld module `θ + c τ` (`c = u^{q-1}`). -/
theorem carlitz_ax_schanuel_scaled (u : C) (hu : u ≠ 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (hx : LinearIndependent (RatFunc Fq) (x 𝔭))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸ 𝔭)) :
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n + h ∧
      AlgebraicIndependent C (fun i : s =>
        match i.1 with
        | Sum.inl j => algebraMap _ (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) (x 𝔭 j)
        | Sum.inr j => algebraMap _ (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))
            (Ideal.Quotient.mk 𝔭 (scaledExpX (Fq := Fq) u j))) := by
  sorry

/-! ### Corollary 3: intersections with translated graphs -/

/-- Evaluation of a polynomial in the graph coordinates at the translated graph
`T ↦ (a + T, b + E(T))`, as a formal power series in `T`. -/
noncomputable def translatedGraphEval (B : Blocks) (a : Blocks.InputIdx B → C)
    (b : Blocks.OutputIdx B → C) :
    MvPolynomial (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) C →ₐ[C]
      MvPowerSeries (Fin B.totalInputs) C :=
  MvPolynomial.aeval fun
    | Sum.inl v => algebraMap C _ (a v) + MvPowerSeries.X (B.inputEquiv v)
    | Sum.inr o => algebraMap C _ (b o) +
        expXRank (Fq := Fq) C (B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B)) (B.rank o.1) o.2.1

/-- **Corollary 3.** Let `V` be given by an ideal `I` and let `𝔭` be a formal branch of `V`
meeting the translated graph through `(a, b)`. Then
`dim(branch) + ∑ (N_i + 1) dim D_i ≤ trdeg_C C[V]`, where `dim D_i` is the `k_{r_i}`-rank of
block `i` on the branch (the dimension of its smallest rational direction). For prime `I` the
right side is `dim V`. -/
theorem intersection_inequality (B : Blocks)
    (I : Ideal (MvPolynomial (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) C))
    (a : Blocks.InputIdx B → C) (b : Blocks.OutputIdx B → C)
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (hI : ∀ f ∈ I, translatedGraphEval (Fq := Fq) B a b f ∈ 𝔭)
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ((h + ∑ i : Fin B.num, B.weight i * blockRank (Fq := Fq) B 𝔭 i : ℕ) : Cardinal) ≤
      Algebra.trdeg C (MvPolynomial (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) C ⧸ I) := by
  sorry

/-! ### Theorem 4(a): the bound is sharp -/

/-- **Sharpness.** The outputs add at most `∑ (N_i + 1) ρ_i` to the transcendence degree of the
inputs. Together with `carlitz_ax_schanuel_mixed`, this gives equality for branches of algebraic
varieties (where the inputs have transcendence degree `dim S`). -/
theorem trdeg_graph_le (B : Blocks)
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime] :
    Algebra.trdeg C (Algebra.adjoin C (Set.range (graphBlock (Fq := Fq) B 𝔭))) ≤
      Algebra.trdeg C (Algebra.adjoin C
          (Set.range fun v : Blocks.InputIdx B => graphBlock (Fq := Fq) B 𝔭 (Sum.inl v))) +
        ((∑ i : Fin B.num, B.weight i * blockRank (Fq := Fq) B 𝔭 i : ℕ) : Cardinal) := by
  sorry

/-! ### Proposition 5: endomorphisms -/

/-- The subfield `𝔽_{q^r}` of `C`. -/
noncomputable def constField (C : Type*) [Field C] (q r : ℕ) : Subfield C :=
  Subfield.closure {y : C | y ^ (q ^ r) = y}

variable (Fq) in
/-- `φ^{(r)}_θ = θ X + X^{q^r}`. -/
noncomputable def phiTheta (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (r : ℕ) : C[X] :=
  Polynomial.C (thetaC Fq C) * X + X ^ (Fintype.card Fq ^ r)

variable (Fq) in
/-- `φ^{(r)}_a` for `a ∈ A_r = 𝔽_{q^r}[θ]`: substitute `φ^{(r)}_θ` (under composition) for `θ`. -/
noncomputable def phiPoly (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (r : ℕ)
    (a : (constField C (Fintype.card Fq) r)[X]) : C[X] :=
  a.sum fun i α => Polynomial.C (α : C) * (fun P => (phiTheta Fq C r).comp P)^[i] X

variable (Fq) in
/-- An `𝔽_q`-linear polynomial: only monomials `X^{q^j}` occur. -/
def IsFqLinear (H : C[X]) : Prop :=
  ∀ m ∈ H.support, ∃ j : ℕ, m = Fintype.card Fq ^ j

/-- **Proposition 5(i).** `End(φ^{(r)}) = A_r`: every `𝔽_q`-linear polynomial commuting with
`φ^{(r)}_θ` is `φ^{(r)}_a` for a unique `a ∈ 𝔽_{q^r}[θ]`. -/
theorem phiPoly_endomorphisms (r : ℕ) (hr : 0 < r) (H : C[X]) (hH : IsFqLinear Fq H)
    (hc : H.comp (phiTheta Fq C r) = (phiTheta Fq C r).comp H) :
    ∃! a : (constField C (Fintype.card Fq) r)[X], H = phiPoly Fq C r a := by
  sorry

/-- **Proposition 5(ii).** There is no nonzero morphism between `φ^{(r)}` and `φ^{(r')}` for
`r ≠ r'`. -/
theorem no_morphism_of_rank_ne (r r' : ℕ) (hr : 0 < r) (hr' : 0 < r') (hrr : r ≠ r')
    (H : C[X]) (hH : IsFqLinear Fq H)
    (hc : H.comp (phiTheta Fq C r) = (phiTheta Fq C r').comp H) : H = 0 := by
  sorry

/-! ### Theorem 6: inseparable restrictions -/

/-- `e_r(X_i^{a})` in `C⟦X₁,…,Xₙ⟧`: the rank-`r` exponential of order zero evaluated at a power
of a variable. -/
noncomputable def expXRankPow (C : Type*) [Field C] [Algebra (RatFunc Fq) C] {N : ℕ}
    (v : Fin N) (r a : ℕ) : MvPowerSeries (Fin N) C := fun m =>
  if m = Finsupp.single v (m v) ∧ a ∣ m v then
    algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r 0 (m v / a))
  else 0

/-- The `k_{r_i}`-rank of the `a`-th powers of the inputs of block `i`. -/
noncomputable def powBlockRank (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    [𝔭.IsPrime] (a : Blocks.InputIdx B → ℕ) (i : Fin B.num) : ℕ := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let k := kBlock (Fq := Fq) L (B.rank i)
  let v : Fin (B.width i) → L := fun ν => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩) ^ a ⟨i, ν⟩
  exact Module.finrank k (Submodule.span k (Set.range v))

/-- **Theorem 6.** Here the ambient embedding `θ ↦ t` of `k` into `C` plays the role of the
parameter `t` of the paper. If `F_v^{a_v} = e_{r}(X_v^{a_v})` with `a_v = p^{e_v}`, then the
inputs and the `F_v` satisfy the bound of Theorem 2 with the ranks of the `a_v`-th powers. -/
theorem inseparable_restriction (B : Blocks) (p : ℕ) [Fact p.Prime] [CharP C p]
    (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C)) [𝔭.IsPrime]
    (e : Blocks.InputIdx B → ℕ) (F : Blocks.InputIdx B → MvPowerSeries (Fin B.totalInputs) C)
    (hF : ∀ v, F v ^ (p ^ e v) =
      expXRankPow (Fq := Fq) C (B.inputEquiv v) (B.rank v.1) (p ^ e v))
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)) :
    ∃ s : Finset (Blocks.InputIdx B ⊕ Blocks.InputIdx B),
      s.card = h + ∑ i : Fin B.num, powBlockRank (Fq := Fq) B 𝔭 (fun v => p ^ e v) i ∧
      AlgebraicIndependent C (fun j : s =>
        match j.1 with
        | Sum.inl v => graphBlock (Fq := Fq) B 𝔭 (Sum.inl v)
        | Sum.inr v => algebraMap _ (FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭))
            (Ideal.Quotient.mk 𝔭 (F v))) := by
  sorry

/-! ### Examples -/

/-- **Example (i).** For finitely many pairs `(r, s)` with `r ≥ 1`, the series `e_r^{[s]}(T)`
are algebraically independent over `C(T)`: together with `T` they are algebraically independent
over `C` in `C⟦T⟧`. -/
theorem example_one_variable (P : Finset (ℕ × ℕ)) (hP : ∀ rs ∈ P, 0 < rs.1) :
    AlgebraicIndependent C (fun j : Option P =>
      match j with
      | none => (PowerSeries.X : PowerSeries C)
      | some rs => PowerSeries.map (algebraMap (RatFunc Fq) C)
          (expRankSeries (Fq := Fq) rs.1.1 rs.1.2)) := by
  sorry

/-- **Example (ii).** `T, e_C(T), e_C(T^p), …, e_C(T^{p^a})` are algebraically independent over
`C`, although the inputs `T^{p^j}` are algebraically dependent. -/
theorem example_frobenius_inputs (p : ℕ) [Fact p.Prime] [CharP Fq p] (a : ℕ) :
    AlgebraicIndependent C (fun j : Option (Fin (a + 1)) =>
      match j with
      | none => (PowerSeries.X : PowerSeries C)
      | some i => PowerSeries.mk fun m =>
          if p ^ (i : ℕ) ∣ m then algebraMap (RatFunc Fq) C (expCoeff Fq (m / p ^ (i : ℕ)))
          else 0) := by
  sorry

end CarlitzAxSchanuel
