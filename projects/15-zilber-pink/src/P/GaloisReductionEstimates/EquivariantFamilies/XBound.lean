module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.SubmoduleMatrixGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L}

theorem xBound_6 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ pullInProof_22 hGt_16 xInProof_16 finiteSet_4 hMulIdentity_3 : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (pullInProof_22 α)]
    [∀ α, Fintype (hGt_16 α)] [∀ α, Fintype (xInProof_16 α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, MixedSampleSpace → Γ₁ α) (Y₀ : ∀ α, MixedSampleSpace → Γ₂ α) (X : ∀ α, MixedSampleSpace → pullInProof_22 α) (Y' : ∀ α, MixedSampleSpace → hGt_16 α)
    (Rx : ∀ α, MixedSampleSpace → xInProof_16 α) (C : ∀ α, MixedSampleSpace → finiteSet_4 α) (MvPolynomialCardCondition_5 : ∀ α, MixedSampleSpace → hMulIdentity_3 α) (G : MixedSampleSpace → Θ)
    (hU : IsUniformLocal (pairVariables (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, IsDeterminedBy (C α) (pairVariables (X'' α) (Y₀ α))) (indepInProof_40 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, IsUniformLocal (pairVariables (X α) (Y' α))) (hPowIdentity_30 : ∀ α, IsDeterminedBy (pairVariables (X α) (Y' α)) (pairVariables (X'' α) (Y₀ α)))
    (xInProof_14 : ∀ α, IsDeterminedBy (pairVariables (X'' α) (Y₀ α)) (pairVariables (X α) (Y' α))) (hEV : ∀ α, IsDeterminedBy (MvPolynomialCardCondition_5 α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (entropyFiltration h.W (pairVariables (X'' α) (C α))) (entropyFiltration h.W (pairVariables (MvPolynomialCardCondition_5 α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : IsPolarToInvariants y) (hy : IsFixedByStabilizer (fun ω α => X α ω) y) {o : ℝ} (hONonneg_2 : 0 ≤ o)
    (ho : ∀ α, -o ≤ conePairing y (entropyFiltration h.W (C α))) {r : h.W.M.F} (hr0 : IsPolarToInvariants r) (hr : IsFixedByStabilizer G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        radius y * (Fintype.card σ * s₀ * φ) ≤
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction h.W (fun α => pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) s ⊞₂ r)) := by
  haveI : h.W.IsDense := h.toExt.isDense
  set T : ∀ α, MixedSampleSpace → (Γ₁ α × Γ₂ α) × xInProof_16 α := fun α => pairVariables (pairVariables (X'' α) (Y₀ α)) (Rx α) with hTdef
  have hU' : IsUniformLocal (pairVariables (fun ω α => T α ω) G) := hU
  obtain ⟨hTuImpl, -, hIndepGt⟩ := indepIff.1 hU'
  obtain ⟨hPull, eReal_10⟩ := iffCardSubmoduleIndep.1 hTuImpl
  have overIndep_2 := indepCoord hU'
  have hIndepEqIndepIff_6 : ∀ α, Indep (pairVariables (X'' α) (Y₀ α)) (Rx α) := fun α => (indepIff.1 (hPull α)).2.2
  have mvPolynomialEval_2 : ∀ α, IsDeterminedBy (pairVariables (X'' α) (Y₀ α)) (T α) := fun α => ExportDependsOnTheory.submoduleInjective _ _
  have hSubmoduleInjectiveIdentity : ∀ α, IsDeterminedBy (Rx α) (T α) := fun α => ExportDependsOnTheory.submoduleInjective_2 _ _
  have hXEqSubmoduleInjective : ∀ α, IsDeterminedBy (X'' α) (T α) := fun α => zInProof_2 (ExportDependsOnTheory.submoduleInjective _ _) (mvPolynomialEval_2 α)
  have subalgebraMatrixGt : ∀ α, IsDeterminedBy (C α) (T α) := fun α => zInProof_2 (hC α) (mvPolynomialEval_2 α)
  have hXIdentity_13 : ∀ α, IsDeterminedBy (X α) (pairVariables (X'' α) (Y₀ α)) :=
    fun α => zInProof_2 (ExportDependsOnTheory.submoduleInjective _ _) (hPowIdentity_30 α)
  have hXIdentity_11 : ∀ α, IsDeterminedBy (Y' α) (pairVariables (X'' α) (Y₀ α)) :=
    fun α => zInProof_2 (ExportDependsOnTheory.submoduleInjective_2 _ _) (hPowIdentity_30 α)
  have xMembership_2 : ∀ α, IsDeterminedBy (X α) (T α) := fun α => zInProof_2 (hXIdentity_13 α) (mvPolynomialEval_2 α)
  have hSubmoduleMatrixEqBox : ∀ α, IsDeterminedBy (Y' α) (T α) := fun α => zInProof_2 (hXIdentity_11 α) (mvPolynomialEval_2 α)
  have hXMembershipIdentity : ∀ α, IsDeterminedBy (MvPolynomialCardCondition_5 α) (T α) := fun α => zInProof_2 (hEV α) (xMembership_2 α)
  have hXIdentity_12 : ∀ α, IsDeterminedBy (MvPolynomialCardCondition_5 α) (pairVariables (X'' α) (Y₀ α)) := fun α => zInProof_2 (hEV α) (hXIdentity_13 α)
  have hL : ∀ α, Loc (T α) := fun α => (hPull α).1
  have i₁ : ∀ α, Indep (C α) (pairVariables (X'' α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indepInProof_16 (indepInProof_40 α) ((overIndep_2 α).mono (zInProof (subalgebraMatrixGt α) (hXEqSubmoduleInjective α)) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))
  have hIndepEqIndepIff : ∀ α, Indep (X α) (Y' α) := fun α => (indepIff.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (pairVariables (X α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indepInProof_16 (hIndepEqIndepIff α).symm ((overIndep_2 α).mono (zInProof (hSubmoduleMatrixEqBox α) (xMembership_2 α)) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))
  have i₄ : ∀ α, Indep (Rx α)
      (pairVariables (pairVariables (X'' α) (Y₀ α)) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indepInProof_16 (hIndepEqIndepIff_6 α).symm ((overIndep_2 α).mono (zInProof (hSubmoduleInjectiveIdentity α) (mvPolynomialEval_2 α)) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))

  set a : σ → h.W.M.F := fun α => s α • entropyFiltration h.W (X'' α)
  set v : σ → h.W.M.F := fun α => s α • entropyFiltration h.W (MvPolynomialCardCondition_5 α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixConditionMembership_2 (hL α) (hXEqSubmoduleInjective α) (s α)
  have hvImpl : ∀ α, v α ∈ {z : h.W.M.F | IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixConditionMembership_2 (hL α) (hXMembershipIdentity α) (s α)
  have haVImpl : ∀ α, ResidueGeometry.IsFixedByStabilizer (X'' α) (a α) :=
    fun α => (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 ((hL α).rootSharpMordellConjecture (hXEqSubmoduleInjective α)))
  have hvX : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) (v α) :=
    fun α => ((submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 ((hL α).rootSharpMordellConjecture (hXMembershipIdentity α)))).mono (hEV α)
  have hValuationLtOne_3 : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (X'' α) (Y₀ α)) (v α) :=
    fun α => ((submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 ((hL α).rootSharpMordellConjecture (hXMembershipIdentity α)))).mono (hXIdentity_12 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x => (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ x ⊞₂ r)) with hψ
  have s₁ := ZeroFreeHalfPlane.Field.QuantitativeImpl.spanBound_7 hI p eReal_10 hIndepGt hr hr0 hy0 ha haVImpl i₁ subalgebraMatrixGt s
  have cellsInProof_27 : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * conePairing y (entropyFiltration h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * conePairing y (entropyFiltration h.W (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → h.W.M.F := fun α => a α ⊞₂ s α • entropyFiltration h.W (C α)
  set e : σ → h.W.M.F := fun α => v α ⊞₂ s α • entropyFiltration h.W (Y' α)
  have hac : ∀ α, ac α = s α • entropyFiltration h.W (pairVariables (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_40 α).symm).1, boxIdentity]
  have he : ∀ α, e α = s α • entropyFiltration h.W (pairVariables (MvPolynomialCardCondition_5 α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(entropyFiltration_pair_and_orthogonal_of_indep ((hIndepEqIndepIff α).mono (hEV α) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))).1, boxIdentity]
  have hK : ∀ α, SmulBoxSpanDisjointUnionRightData {z : h.W.M.F | IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} := fun α => ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixConditionSubmoduleMatrix_3 _
  have hInvZpow_2 : ∀ α, ac α ∈ {z : h.W.M.F | IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixConditionMembership_2 (hL α) (subalgebraMatrixGt α) (s α))
  have hem : ∀ α, e α ∈ {z : h.W.M.F | IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => (hK α).box _ (hvImpl α) _ (ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixConditionMembership_2 (hL α) (hSubmoduleMatrixEqBox α) (s α))
  have hSubmoduleMatrixMembership : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T α) z}) →
      (boxSum Finset.univ x ⊞₂ r).firstMoment = 0 := fun x hx => by
    rw [L2Filtration.addIdentity, ((ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixConditionSubmoduleMatrix_3 (h := h) (fun ω α => T α ω)).spanInProof (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω => congrFun hω β⟩)).1.eNNRealLeBall, hr0.eNNRealLeBall, add_zero]
  have hdist : dist (boxSum Finset.univ ac ⊞₂ r) (boxSum Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound_7 _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, RadialMetricAction.distIdentity]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := distHy (h.surjectiveIffValuation p) hy0.eNNRealLeBall hy0.eNNRealLeBall (hSubmoduleMatrixMembership ac hInvZpow_2) (hSubmoduleMatrixMembership e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ radius y := dist_nonneg
  have s₂' : ψ ac - radius y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := ZeroFreeHalfPlane.Field.QuantitativeImpl.spanBound_8 hI p eReal_10 hIndepGt hr hr0 hy0 hvImpl hvX (fun α => ExportDependsOnTheory.submoduleHASubmodule (hXY α)) i₃ hSubmoduleMatrixEqBox
    (fun α => ZeroFreeHalfPlane.Field.QuantitativeImpl.submoduleMatrixGt_2 hy xMembership_2 α (ExportDependsOnTheory.submoduleInjectiveSubmodule _)) s
  have s₄ := ZeroFreeHalfPlane.Field.QuantitativeImpl.spanBound_7 hI p eReal_10 hIndepGt hr hr0 hy0 hvImpl hValuationLtOne_3 i₄ hSubmoduleInjectiveIdentity s
  have hMatrixIdentity_53 : ∑ α, (s α : ℝ) * conePairing y (entropyFiltration h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfr := ZeroFreeHalfPlane.Field.QuantitativeImpl.submoduleMatrixGt_2 (h := h) (G := G) hy xMembership_2 α (hXIdentity_13 α)
    have hip := matrixIdentity_19 (W := h.W) (i₄ α).symm hfr
    rw [hip.2, mul_zero]
  have hend : (fun α => v α ⊞₂ s α • entropyFiltration h.W (Rx α)) =
      fun α => s α • entropyFiltration h.W (pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(entropyFiltration_pair_and_orthogonal_of_indep ((hIndepEqIndepIff_6 α).mono (hXIdentity_12 α) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))).1, boxIdentity]
  rw [hend, hMatrixIdentity_53, add_zero] at s₄
  have hXEqSpan : normLeBoundedContinuousFunction h.W X'' s = boxSum Finset.univ a := rfl
  have hXInProof_12 : normLeBoundedContinuousFunction h.W (fun α => pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) s =
      boxSum Finset.univ fun α => s α • entropyFiltration h.W (pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) := rfl
  rw [hXEqSpan, hXInProof_12]
  change ψ a - _ - _ ≤ ψ (fun α => s α • entropyFiltration h.W (pairVariables (MvPolynomialCardCondition_5 α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * conePairing y (entropyFiltration h.W (C α)) ≤ ψ ac := s₁
  have hXInProof_11 : ψ e ≤ ψ v := s₃
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
