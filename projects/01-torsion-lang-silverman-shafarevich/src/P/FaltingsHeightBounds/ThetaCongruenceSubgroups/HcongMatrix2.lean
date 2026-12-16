module

public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition3
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard2
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex ThetaEmbeddingBounds

variable {g : ℕ}

private lemma subIdentity_123 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (isSymmInProof_32 : τ₀.IsSymm) : matrixInProof_77 τ₀ (arithmeticAbelianHeights_19 (τ - τ₀)) = τ := by
  change τ₀ + matrixInProof_117 (arithmeticAbelianHeights_19 (τ - τ₀)) = τ
  rw [matrixIdentity_205 (hτ.sub isSymmInProof_32)]
  abel

private lemma continuousInProof_50 : Continuous (arithmeticAbelianHeights_19 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold arithmeticAbelianHeights_19
  split_ifs <;> fun_prop

private theorem siegelGt_2 (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M x.1 x.2 c)
      {x | SiegelImpl x.1} := by
  intro x₀ hx₀
  have hValueNeZero_42 : SiegelImpl x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := sumBoundCard g M x₀.1 hValueNeZero_42
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) :=
    fun x => (arithmeticAbelianHeights_19 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuousInProof_50.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : arithmeticAbelianHeights_19 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [arithmeticAbelianHeights_19]
  have hmem : φ x₀ ∈ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : SiegelImpl x.1 := hx
    simp only [Function.comp_apply, φ, subIdentity_123 hx'.1 hValueNeZero_42.1]
  · simp only [Function.comp_apply, φ, subIdentity_123 hValueNeZero_42.1 hValueNeZero_42.1]

private lemma continuousAtGt_8 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀) :
    ContinuousAt (fun τ => (matrixInProof_79 γ τ)⁻¹) τ₀ := by
  have hu := (castToBlocks_2 g γ hγ τ₀ isSymmInProof_32).1
  have hd : Continuous (matrixInProof_79 γ) := by
    unfold matrixInProof_79
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuousAtGt_7
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀) :
    ContinuousAt (fun τ => (matrixInProof_79 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuousAtGt_8 hγ isSymmInProof_32)

private lemma continuousAtInProof {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀) :
    ContinuousAt (matrixInProof_64 γ) τ₀ := by
  have hn : Continuous (matrixInProof_98 γ) := by
    unfold matrixInProof_98
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuousAtGt_8 hγ isSymmInProof_32))

private theorem continuousOnSiegel {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : CharZeroDerivationRankGermData g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, SiegelImpl τ → ∀ z c,
      expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * expInProof_2 M τ z c) :
    ContinuousOn S {τ | SiegelImpl τ} := by
  intro τ₀ isSymmInProof_32
  have hAddEqAddSubCancel : SiegelImpl τ₀ := isSymmInProof_32
  let c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := lamBoundAlgebraMap g M τ₀ hAddEqAddSubCancel c₀
  have hθ := siegelGt_2 M c₀
  have hP := continuousAtGt_7 hγ hAddEqAddSubCancel
  have hden : ContinuousWithinAt (fun τ => expInProof_2 M τ z₀ c₀) {τ | SiegelImpl τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) hAddEqAddSubCancel)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have algebraMapInProof_147 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have hmapImpl : ContinuousAt (fun τ => (matrixInProof_64 γ τ, (matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuousAtInProof hγ hAddEqAddSubCancel).prodMk (algebraMapInProof_147.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | SiegelImpl τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M x.1 x.2 c₀)
      (f := fun τ => (matrixInProof_64 γ τ, (matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (castToBlocks_2 g γ hγ τ₀ hAddEqAddSubCancel).2.1) hmapImpl.continuousWithinAt
      (fun τ (hτ : SiegelImpl τ) => (castToBlocks_2 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have hexpImpl := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | SiegelImpl τ})
  have hNeInProof : ∀ᶠ τ in nhdsWithin τ₀ {τ | SiegelImpl τ}, expInProof_2 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((hexpImpl.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hNeInProof, self_mem_nhdsWithin] with τ hτ hSMembership_3
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ hSMembership_3 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ hAddEqAddSubCancel z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem hcongMatrix_3 :
    ArithmeticAbelianHeightsCondition_116 := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : SiegelImpl τ then (hτ τ h).choose else 0
  have hS : ∀ τ, SiegelImpl τ → S τ ≠ 0 ∧ ∀ z c,
      expInProof_2 M (matrixInProof_64 γ τ) ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * expInProof_2 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuousOnSiegel hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (matrixInProof_79 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (matrixInProof_79 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuousAtGt_7 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuousAtGt_7 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end Arithmetic.AbelianHeights
