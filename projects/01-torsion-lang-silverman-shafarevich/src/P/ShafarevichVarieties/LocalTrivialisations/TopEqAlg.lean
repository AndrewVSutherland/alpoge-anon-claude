import Mathlib
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.Hodge.hMap_17

theorem existsSubringIsIntegralElem {A B H : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup H] [Module ℂ H] (V : A → B → Prop) (f : B → H) {b₀ : B}
    (z : V 0 b₀) (lin : ∀ (a : ℂ) ξ μ finiteIndexInProof μ', V ξ μ → V finiteIndexInProof μ' → ∃ ν, V (a • ξ + finiteIndexInProof) ν ∧ f ν = a • f μ + f μ')
    (un : ∀ μ μ', V 0 μ → V 0 μ' → f μ = f μ') : ∃ θ : A →ₗ[ℂ] H, ∀ ξ μ, V ξ μ → θ ξ = f μ := by
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := lin (-1) _ _ _ _ z z
  rw [neg_one_smul, neg_add_cancel] at oneMemPow powBoundInProof
  let Γ : Submodule ℂ (A × H) :=
    { carrier := {p | ∃ μ, V p.1 μ ∧ f μ = p.2}
      zero_mem' := ⟨o, oneMemPow, powBoundInProof⟩
      add_mem' := fun ⟨μ, h, e⟩ ⟨μ', h', e'⟩ => by simpa [e, e'] using lin 1 _ _ _ _ h h'
      smul_mem' := fun a p ⟨μ, h, e⟩ => by simpa [e, powBoundInProof] using lin a _ _ _ _ h oneMemPow }
  obtain ⟨L, hL⟩ := (LinearMap.fst ℂ A H ∘ₗ Γ.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun ⟨p, μ, h, e⟩ q => Subtype.ext (Prod.ext q (e.symm.trans ((un _ _ ((show p.1 = 0 from q) ▸ h) oneMemPow).trans powBoundInProof))))
  exact ⟨LinearMap.snd ℂ A H ∘ₗ Γ.subtype ∘ₗ L, fun ξ μ h =>
    congrArg (fun p : Γ => p.1.2) (LinearMap.congr_fun hL ⟨(ξ, f μ), μ, h, rfl⟩)⟩

theorem topEqAlg (ι : Type) [Fintype ι] : Nonempty (EuclideanSpace ℂ ι →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have h := (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)).orthonormal.comp e he
  generalize _ ∘ e = w at h
  let v := EuclideanSpace.basisFun ι ℂ
  exact ⟨(v.toBasis.constr ℂ w).isometryOfOrthonormal (v := v.toBasis) v.orthonormal
    (by rwa [show v.toBasis.constr ℂ w ∘ v.toBasis = w from funext fun i => v.toBasis.constr_basis ℂ w i])⟩

end ProjectiveVarieties.Hodge.hMap_17
