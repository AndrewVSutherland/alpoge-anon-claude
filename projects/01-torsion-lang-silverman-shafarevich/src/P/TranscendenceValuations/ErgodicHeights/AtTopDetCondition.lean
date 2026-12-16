import P.TranscendenceValuations.ErgodicHeights.DimDimConditionCondition
import P.TranscendenceValuations.ErgodicHeights.IsSaturatedInjectiveIdentity
import P.TranscendenceValuations.ErgodicHeights.SubmoduleSublatticeSubCondition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.P
open MvPolynomial ValuationHeightToolkit DynamicalSetting ErgodicHeights.W
def SubringSubmoduleCondition_2 (P : ∀ {N d : ℕ}, MvPolynomialIsHomogeneousAlgebraic ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : submoduleInProof_6, W.V → Prop) : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y W O a b x, 2 ≤ d → IrredInlCondition Y → dim Y ≤ N →
  A.AevalValuationSubringCondition f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def MvPolynomialIsHomogeneousCondition_96 : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y W O a b x, 2 ≤ d → IrredInlCondition Y → A.AevalValuationSubringCondition f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.DimCondition_9 Y
def IsSaturatedCondition_2 : Prop := SubringSubmoduleCondition_2 fun f _ W _ => f.FamIsAlgebraicCondition → IsSaturatedIdealCondition (⊥ : W.F) ⊤
def IsSaturatedCondition_3 : Prop := SubringSubmoduleCondition_2 fun f _ W _ => f.MvPolynomialIsHomogeneousCondition_68 → SubalgebraInsertCondition_2 (⊥ : W.F) ⊤
def IsSaturatedCondition : Prop := SubringSubmoduleCondition_2 fun _ _ W O => ¬ IsSaturatedImpl O (⊥ : W.F) ⊤
def AtTopDetCondition : Prop := ∀ (A : ErgodicHeights.A.NumberFieldFinrankCondition_4) N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → IrredInlCondition Y → MvPolynomialEvalCondition_8 f.cardLeFinrank Y → ErgodicHeights.A.DistBoundValuationSubringCondition A f Y

theorem monicEqAlgebraMap (m : IsSaturatedInjectiveIdentity) (ex : A.NumberFieldHeightCondition) (wl : A.DynamicalSettingAevalCondition) (wo : A.DynamicalSettingSubmoduleCondition) (tr : MvPolynomialIsHomogeneousCondition_96) (valuationBound : IsSaturatedCondition_2) (zMod_10 : IsSaturatedCondition_3) (st : IsSaturatedCondition) (smImpl : AtTopDetCondition) : DimDimConditionCondition := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (smImpl A N d f Y hd y D) w)
    (valuationBound N d f Y W O a b x hd y n w g p) (zMod_10 N d f Y W O a b x hd y n w g u))

end ErgodicHeights.P
