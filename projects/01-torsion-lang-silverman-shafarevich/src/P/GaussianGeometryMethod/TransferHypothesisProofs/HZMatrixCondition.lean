import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits modularFormCard
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)

namespace SubmoduleCondition_15

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem arithmeticAllDegreesForm_14 {τ : Type} (Z : τ → submoduleInProof_16) : subalgebraMvPolynomial Z Z 0 := by
  simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]

theorem elimGt_14 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCondition (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (inlInr_4 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4]

theorem elimGt_28 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCondition (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (inlInr_4 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4]

theorem matrixCondition_42 {A : SubmoduleMaskElimMaskData} (P : A.PrImpl) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries)
    (hw : MatrixCondition_2 P w) (hw' : MatrixCondition_2 P w') : MatrixCondition_2 P (inlInr_4 w w') := by
  unfold MatrixCondition_2 OrthonormalCondition at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ))
    (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]

end SubmoduleCondition_15

theorem hZMatrixCondition : HeightTransferCondition_17 := by
  intro finishInProof_4 finishInProof_3 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hZImpl hZ' h
    h' ht
  have hF := SubmoduleCondition_15.matrixCondition_42 P w w' h.1 h'.1
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → submoduleInProof_16), submoduleInProof_21 1 X = X :=
    fun X => funext fun _ => ResidueGeometry.ILeSqrtOfSqLeTheory.locEqZ_2 _
  have hl : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inl) a y e p := by
    have := (finishInProof_3 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hZImpl
      (by rw [existsMatrixPts]; exact SubmoduleCondition_15.arithmeticAllDegreesForm_14 Z) (SubmoduleCondition_15.elimGt_14 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inr) a' y' e' p := by
    have := (finishInProof_3 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [existsMatrixPts]; exact SubmoduleCondition_15.arithmeticAllDegreesForm_14 Z') (SubmoduleCondition_15.elimGt_28 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishInProof_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishInProof_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (finishInProof_3 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : inlInr_5 a (0 : σ' × Fin n → ℝ≥0) + inlInr_5 0 a' = inlInr_5 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [inlInr_5]
  rwa [hw] at hsum

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
