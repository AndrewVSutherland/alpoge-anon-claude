module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.SubmoduleMatrixGt2

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {A : ArithmeticGaussianGeometry}

theorem xBound_6 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ pullInProof_22 hGt_16 xInProof_16 finiteSet_4 hMulIdentity_3 : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (pullInProof_22 α)]
    [∀ α, Fintype (hGt_16 α)] [∀ α, Fintype (xInProof_16 α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, MixedSampleSpace → Γ₁ α) (Y₀ : ∀ α, MixedSampleSpace → Γ₂ α) (X : ∀ α, MixedSampleSpace → pullInProof_22 α) (Y' : ∀ α, MixedSampleSpace → hGt_16 α)
    (Rx : ∀ α, MixedSampleSpace → xInProof_16 α) (C : ∀ α, MixedSampleSpace → finiteSet_4 α) (MvPolynomialCardCondition_5 : ∀ α, MixedSampleSpace → hMulIdentity_3 α) (G : MixedSampleSpace → Θ)
    (hU : IsUniformLocal (pairVariables (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, IsDeterminedBy (C α) (pairVariables (X'' α) (Y₀ α))) (indepInProof_40 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, IsUniformLocal (pairVariables (X α) (Y' α))) (hPowIdentity_30 : ∀ α, IsDeterminedBy (pairVariables (X α) (Y' α)) (pairVariables (X'' α) (Y₀ α)))
    (xInProof_14 : ∀ α, IsDeterminedBy (pairVariables (X'' α) (Y₀ α)) (pairVariables (X α) (Y' α))) (hEV : ∀ α, IsDeterminedBy (MvPolynomialCardCondition_5 α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (entropyFiltration A.toGaussianGeometry (pairVariables (X'' α) (C α)))
      (entropyFiltration A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Y' α))) ≤ φ)
    {y : A.M.F} (hy0 : y.firstMoment = 0) (hy : IsFixedByStabilizer (fun ω α => X α ω) y) {o : ℝ} (hONonneg_2 : 0 ≤ o)
    (ho : ∀ α, -o ≤ conePairing y (entropyFiltration A.toGaussianGeometry (C α))) {r : A.M.F} (hr0 : r.firstMoment = 0) (hr : IsFixedByStabilizer G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (normLeBoundedContinuousFunction A.toGaussianGeometry X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        radius y * (Fintype.card σ * s₀ * φ) ≤
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (normLeBoundedContinuousFunction A.toGaussianGeometry (fun α => pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) s ⊞₂ r)) := by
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

  set a : σ → A.M.F := fun α => s α • entropyFiltration A.toGaussianGeometry (X'' α)
  set v : σ → A.M.F := fun α => s α • entropyFiltration A.toGaussianGeometry (MvPolynomialCardCondition_5 α)
  have ha : ∀ α, a α ∈ {z : A.M.F | z.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => matrixConditionMembership_2 (hL α) (hXEqSubmoduleInjective α) (s α)
  have hvImpl : ∀ α, v α ∈ {z : A.M.F | z.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => matrixConditionMembership_2 (hL α) (hXMembershipIdentity α) (s α)
  have haVImpl : ∀ α, ResidueGeometry.IsFixedByStabilizer (X'' α) (a α) :=
    fun α => (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 ((hL α).rootSharpMordellConjecture (hXEqSubmoduleInjective α)))
  have hvX : ∀ α, ResidueGeometry.IsFixedByStabilizer (X α) (v α) :=
    fun α => ((submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 ((hL α).rootSharpMordellConjecture (hXMembershipIdentity α)))).mono (hEV α)
  have hValuationLtOne_3 : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (X'' α) (Y₀ α)) (v α) :=
    fun α => ((submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 ((hL α).rootSharpMordellConjecture (hXMembershipIdentity α)))).mono (hXIdentity_12 α)
  set ψ : (σ → A.M.F) → ℝ := fun x => (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ x ⊞₂ r)) with hψ
  have s₁ := spanBound_7 hI ℓ eReal_10 hIndepGt hr hr0 hy0 ha haVImpl i₁ subalgebraMatrixGt s
  have cellsInProof_27 : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * conePairing y (entropyFiltration A.toGaussianGeometry (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * conePairing y (entropyFiltration A.toGaussianGeometry (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → A.M.F := fun α => a α ⊞₂ s α • entropyFiltration A.toGaussianGeometry (C α)
  set e : σ → A.M.F := fun α => v α ⊞₂ s α • entropyFiltration A.toGaussianGeometry (Y' α)
  have hac : ∀ α, ac α = s α • entropyFiltration A.toGaussianGeometry (pairVariables (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_40 α).symm).1, boxIdentity]
  have he : ∀ α, e α = s α • entropyFiltration A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(entropyFiltration_pair_and_orthogonal_of_indep ((hIndepEqIndepIff α).mono (hEV α) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))).1, boxIdentity]
  have hK : ∀ α, SmulBoxSpanDisjointUnionRightData {z : A.M.F | z.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} := fun α => matrixConditionSubmoduleMatrix_3 _
  have hInvZpow_2 : ∀ α, ac α ∈ {z : A.M.F | z.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (matrixConditionMembership_2 (hL α) (subalgebraMatrixGt α) (s α))
  have hem : ∀ α, e α ∈ {z : A.M.F | z.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) z} :=
    fun α => (hK α).box _ (hvImpl α) _ (matrixConditionMembership_2 (hL α) (hSubmoduleMatrixEqBox α) (s α))
  have hSubmoduleMatrixMembership : ∀ x : σ → A.M.F, (∀ α, x α ∈ {z : A.M.F | z.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) z}) →
      (boxSum Finset.univ x ⊞₂ r).firstMoment = 0 := fun x hx => by
    rw [L2Filtration.addIdentity, (matrixConditionSubmoduleMatrix_3 (A := A) (fun ω α => T α ω)).spanInProof (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' h => congrFun h β⟩) |>.1, hr0, add_zero]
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
  have s₂ := distHy (A.pl ℓ) hy0 hy0 (hSubmoduleMatrixMembership ac hInvZpow_2) (hSubmoduleMatrixMembership e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ radius y := dist_nonneg
  have s₂' : ψ ac - radius y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := spanBound_8 hI ℓ eReal_10 hIndepGt hr hr0 hy0 hvImpl hvX (fun α => ExportDependsOnTheory.submoduleHASubmodule (hXY α)) i₃ hSubmoduleMatrixEqBox
    (fun α => submoduleMatrixGt_2 hy xMembership_2 α (ExportDependsOnTheory.submoduleInjectiveSubmodule _)) s
  have s₄ := spanBound_7 hI ℓ eReal_10 hIndepGt hr hr0 hy0 hvImpl hValuationLtOne_3 i₄ hSubmoduleInjectiveIdentity s
  have hMatrixIdentity_53 : ∑ α, (s α : ℝ) * conePairing y (entropyFiltration A.toGaussianGeometry (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [(matrixIdentity_19 (i₄ α).symm (submoduleMatrixGt_2 hy xMembership_2 α (hXIdentity_13 α))).2, mul_zero]
  have hend : (fun α => v α ⊞₂ s α • entropyFiltration A.toGaussianGeometry (Rx α)) =
      fun α => s α • entropyFiltration A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(entropyFiltration_pair_and_orthogonal_of_indep ((hIndepEqIndepIff_6 α).mono (hXIdentity_12 α) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))).1, boxIdentity]
  rw [hend, hMatrixIdentity_53, add_zero] at s₄
  have hXEqSpan : normLeBoundedContinuousFunction A.toGaussianGeometry X'' s = boxSum Finset.univ a := rfl
  have hXInProof_12 : normLeBoundedContinuousFunction A.toGaussianGeometry (fun α => pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) s =
      boxSum Finset.univ fun α => s α • entropyFiltration A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Rx α)) := rfl
  rw [hXEqSpan, hXInProof_12]
  change ψ a - _ - _ ≤ ψ (fun α => s α • entropyFiltration A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * conePairing y (entropyFiltration A.toGaussianGeometry (C α)) ≤ ψ ac := s₁
  have hXInProof_11 : ψ e ≤ ψ v := s₃
  linarith

end ZeroFreeHalfPlane
