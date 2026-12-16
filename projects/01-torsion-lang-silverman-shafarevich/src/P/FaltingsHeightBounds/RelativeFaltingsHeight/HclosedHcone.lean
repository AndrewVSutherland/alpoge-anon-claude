module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem mvPolynomialIff_5 {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔ ∀ z, eval₂ i (fun c => expInProof_2 M τ z c) P = 0 := by
  unfold idealMvPolynomial_3
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem evalIdentity_416 {g M : ℕ} (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ)
    (v : CharZeroDerivationRankGermData g M → ℂ) :
    eval v (aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval (fun c' => (ε (σ.symm c'))⁻¹ * v (σ.symm c')) P := by
  rw [aeval_def, algebraMap_eq]
  show eval v (eval₂ C _ P) = _
  rw [show eval v (eval₂ C (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval₂ ((eval v).comp C) ((eval v) ∘ fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P from
    MvPolynomial.eval₂_comp_left _ _ _ _]
  have hc : (eval v).comp C = RingHom.id ℂ := by ext a; simp
  rw [hc]
  congr 1
  funext c'
  simp

theorem hclosedHcone : MatrixMvPolynomialCondition_22 := by
  intro g M L _ i s φ τ τ' σ ε hε hInjectiveEqMvPolynomial hdefImpl hiff hclosed F _ _ ρ hcone p hp hkerImpl
  set p' : CharZeroDerivationRankGermData g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with algebraMapScaleRoots
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [algebraMapScaleRoots, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have hasCompactSupportInProof_6 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hInjectiveEqMvPolynomial
  have lenInProof_12 : ∀ P ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [mvPolynomialIff_5] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have hEvalIdentity_54 : ∀ z, eval (expInProof_52 M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, evalIdentity_416]
      have hvImpl : (fun c' => (ε (σ.symm c'))⁻¹ * expInProof_52 M τ' σ ε z (σ.symm c')) =
          fun c' => expInProof_2 M τ' z c' := by
        funext c'
        simp only [expInProof_52, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [hvImpl]
      exact hP z
    have hEvalIdentity_48 : eval p P₁ = eval p' P := by
      rw [hP₁, evalIdentity_416]
      have hvImpl : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [algebraMapScaleRoots, div_eq_mul_inv, mul_comm]
      rw [hvImpl]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have hConstRingHom_2 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have hRingHomEqBy_4 : P₂ ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := by
      rw [mvPolynomialIff_5]
      have := (hiff P₂).mpr (by rw [hConstRingHom_2]; exact hEvalIdentity_54)
      intro z
      exact this z
    rw [← hdefImpl] at hRingHomEqBy_4
    have hIdealMembership_6 : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M)) := by
      rw [← hConstRingHom_2]
      exact Ideal.mem_map_of_mem _ hRingHomEqBy_4
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, hasCompactSupportInProof_6, eval_map]
      exact hkerImpl Q (hcone ▸ hQ)
    have := hle hIdealMembership_6
    rw [RingHom.mem_ker, hEvalIdentity_48] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' lenInProof_12
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [algebraMapScaleRoots, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, expInProof_52]
  rw [h]
  ring

end Arithmetic.AbelianHeights
