module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition4

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma isHermitianInProof (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((τ + τᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private lemma addMembership_48 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ matrixInProof_141 g) (D : Matrix (Fin g) (Fin g) ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • D ∈ matrixInProof_141 g := by
  set A : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => ((τ + t • D) + (τ + t • D)ᵀ).map Complex.im
    with hA
  have hasCompactSupportInProof_5 : Continuous A := by
    refine Continuous.matrix_map ?_ Complex.continuous_im
    fun_prop
  have hQ : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((hasCompactSupportInProof_5.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      ∀ᶠ p : ℂ × (Fin g → ℝ) in 𝓝 ((0 : ℂ), x), 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h0 : 0 < x ⬝ᵥ (A 0 *ᵥ x) := by
      have := (show ((τ + τᵀ).map Complex.im).PosDef from hτ).dotProduct_mulVec_pos hx0
      simpa [hA] using this
    exact (isOpen_lt continuous_const hQ).mem_nhds h0
  have hallImpl := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (A t *ᵥ x)) hpos
  filter_upwards [hallImpl] with t ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitianInProof _)
    fun x hx => ?_
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := ht (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hn
  show 0 < star x ⬝ᵥ (A t *ᵥ x)
  rw [star_trivial]
  exact (mul_pos_iff_of_pos_left hinv).mp ((mul_pos_iff_of_pos_left hinv).mp hy)

theorem hconstMatrix : ArithmeticAbelianHeightsCondition_267 := by
  intro updateInProof_19 wittVector_118 finrankInProof_27 g M
  refine ⟨fun c => ?_, fun f => ?_⟩
  · have hconst : (fun τ => expInProof M τ c) = fun τ => evalDual M 1 τ c :=
      funext fun τ => (wittVector_118 g M τ c).1
    rw [hconst]
    exact ⟨(updateInProof_19 g M 1 c).1, (updateInProof_19 g M 1 c).2.1⟩
  · let F : Option (arithmeticAbelianHeights g) × Option (arithmeticAbelianHeights g) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
      fun st τ => st.2.elim (evalDual M 1 τ (f st.1))
        fun p => evalDual M (X p.1.1 * X p.1.2) τ (f st.1)
    have hDimEqBy : ∀ st, MatrixMatrixCondition_6 (F st) ∧ ContinuousOn (F st) (matrixInProof_141 g) := by
      rintro ⟨s, _ | p⟩
      · exact ⟨(updateInProof_19 g M 1 (f s)).1, (updateInProof_19 g M 1 (f s)).2.1⟩
      · exact ⟨(updateInProof_19 g M _ (f s)).1, (updateInProof_19 g M _ (f s)).2.1⟩
    obtain ⟨hH, hC⟩ := finrankInProof_27 g _ F hDimEqBy (mvPolynomialX _ _ ℂ).det
    have heq : ∀ τ ∈ matrixInProof_141 g,
        genFinsuppMembership M τ f = aeval (fun st => F st τ) (mvPolynomialX _ _ ℂ).det := by
      intro τ hτ
      rw [AlgHom.map_det, genFinsuppMembership]
      congr 1
      ext s (_ | p)
      · simp [F, mvPolynomialX, (wittVector_118 g M τ (f s)).1]
      · simp [F, mvPolynomialX, (wittVector_118 g M τ (f s)).2 hτ p]
    refine ⟨fun τ hτ D => ?_, hC.congr heq⟩
    refine (hH τ hτ D).congr_of_eventuallyEq ?_
    filter_upwards [addMembership_48 hτ D] with t ht using heq _ ht

end Arithmetic.AbelianHeights
