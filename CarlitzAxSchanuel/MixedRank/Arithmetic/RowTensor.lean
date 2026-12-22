module

public import CarlitzAxSchanuel.MixedRank.Arithmetic.PairVanishes

@[expose] public section

set_option warningAsError false

/-!
# Row extraction over a rank block subfield

If pair tensors over `kBlock C r` vanish and one first-factor coordinate is nonzero, a linear
functional on `C` over that subfield extracts a nonzero row over `kBlock C r` annihilating the
second-factor matrix.
-/

namespace CarlitzAxSchanuel

open TensorProduct

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {r : ℕ}

noncomputable local instance kBlockAlgebra : Algebra (kBlock (Fq := Fq) C r) C :=
  Subfield.toAlgebra (kBlock (Fq := Fq) C r)

/-- A nonzero first factor in a family of vanishing pair tensors gives a nonzero row over
`kBlock C r` that annihilates the second factors. -/
theorem exists_kBlockRow_of_tensor {s n n' : ℕ}
    (U : ℕ → Fin s → Fin n → C) (R : ℕ → Fin n → Fin n' → C)
    (hU : ∃ i α ν, U i α ν ≠ 0)
    (hpair : ∀ i j α β,
      (∑ ν, U i α ν ⊗ₜ[kBlock (Fq := Fq) C r] R j ν β :
        C ⊗[kBlock (Fq := Fq) C r] C) = 0) :
    ∃ c : Fin n → kBlock (Fq := Fq) C r, c ≠ 0 ∧
      ∀ j β, ∑ ν,
        algebraMap (kBlock (Fq := Fq) C r) C (c ν) * R j ν β = 0 := by
  let k := kBlock (Fq := Fq) C r
  obtain ⟨i₀, α₀, ν₀, hne⟩ := hU
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k C, φ (U i₀ α₀ ν₀) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne ((Module.forall_dual_apply_eq_zero_iff k _).mp h)
  let f : C ⊗[k] C →ₗ[k] C :=
    (TensorProduct.lid k C).toLinearMap ∘ₗ φ.rTensor C
  have hf : ∀ a b : C, f (a ⊗ₜ[k] b) = φ a • b := by
    intro a b
    calc
      f (a ⊗ₜ[k] b) = (TensorProduct.lid k C) (φ a ⊗ₜ[k] b) := by
        change (TensorProduct.lid k C) ((φ.rTensor C) (a ⊗ₜ[k] b)) = _
        rw [LinearMap.rTensor_tmul]
      _ = φ a • b := TensorProduct.lid_tmul _ _
  refine ⟨fun ν => φ (U i₀ α₀ ν), ?_, ?_⟩
  · intro hzero
    exact hφ (by simpa using congrFun hzero ν₀)
  · intro j β
    have h := congrArg f (hpair i₀ j α₀ β)
    rw [map_sum, map_zero] at h
    rw [Finset.sum_congr rfl (fun ν _ => hf (U i₀ α₀ ν) (R j ν β))] at h
    simpa [Algebra.smul_def] using h

end CarlitzAxSchanuel
