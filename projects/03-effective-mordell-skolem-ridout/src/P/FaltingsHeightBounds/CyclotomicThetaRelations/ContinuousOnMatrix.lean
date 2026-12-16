module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition7
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard2
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {g : ℕ}

private theorem siegelGt_3 (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => expInProof_2 M p.1 p.2 c)
      {p | SiegelImpl p.1} := by
  rintro ⟨τ₀, z₀⟩ isSymmInProof_32
  obtain ⟨ε, hε, -, hC⟩ := sumBoundCard g M τ₀ isSymmInProof_32
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : arithmeticAbelianHeights g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (arithmeticAbelianHeights_19 (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [arithmeticAbelianHeights_19, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (arithmeticAbelianHeights_19 (τ₀ - τ₀), z₀) = ((0 : arithmeticAbelianHeights g → ℂ), z₀) := by
    congr 1
    funext q
    simp [arithmeticAbelianHeights_19]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change expInProof_2 M p.1 p.2 c =
      expInProof_2 M (τ₀ + matrixInProof_117 (arithmeticAbelianHeights_19 (p.1 - τ₀))) p.2 c
    rw [matrixIdentity_205 (hp.1.sub isSymmInProof_32.1), add_sub_cancel]
  · change expInProof_2 M τ₀ z₀ c =
      expInProof_2 M (τ₀ + matrixInProof_117 (arithmeticAbelianHeights_19 (τ₀ - τ₀))) z₀ c
    rw [matrixIdentity_205 (isSymmInProof_32.1.sub isSymmInProof_32.1), add_sub_cancel]

theorem continuousOnMatrix : ContinuousOnMatrixCondition := by
  intro g M
  have hθ : ∀ c : CharZeroDerivationRankGermData g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => expInProof_2 M p.1 p.2.1 c)
      {p | SiegelImpl p.1} := fun c =>
    (siegelGt_3 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | SiegelImpl p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : CharZeroDerivationRankGermData g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => expInProof_2 M p.1 0 c)
      {p | SiegelImpl p.1} := fun c =>
    (siegelGt_3 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | SiegelImpl p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [elimInProof_13, expInProof_4, expInProof]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [elimInProof_13]

end Arithmetic.AbelianHeights
