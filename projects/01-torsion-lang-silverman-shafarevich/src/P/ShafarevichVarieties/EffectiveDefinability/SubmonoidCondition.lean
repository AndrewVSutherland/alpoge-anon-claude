import P.TranscendenceValuations.ConstructibleSets.UnpairAtTop
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.mvPolynomialDistBound
open MvPolynomial DynamicalSetting ErgodicHeights.A EffectiveDefinability.subalgebraInProof_5
def IsHomogeneousCondition (Γ : EncArrTopEncData) {N d : Γ.α → ℕ} (f : ∀ a, MvPolynomialIsHomogeneousAlgebraic ℂ (N a) (d a)) : Prop := PrimrecPredEncCondition Γ N ∧ PrimrecPredEncCondition Γ d ∧ TotalDegreeMatrixCondition (Γ.ixImpl fun a => Fin (N a + 1)) fun z => (f z.1).F z.2
def SubalgebraEndCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → SubalgebraEndCondition fun Γ ι _ _ => ∀ n, PrimrecPredEncCondition Γ n →
  (∀ Φ : Γ.α → ℕ → Prop, (∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ m, PrimrecPredEncCondition Δ m → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (m b)) → MatrixPderivGtNotAndCases Γ fun a => ∃ m ≤ n a, Φ a m) ∧
  (∀ (κ : Γ.α → Type) [∀ a, subalgebraEnd_2 (κ a)] [∀ a, Fintype (κ a)] (Φ : ∀ a, (κ a → valuationSubringInProof (ι a)) → Prop), PrimrecPrimrecRelCondition Γ κ →
    (∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ P : ∀ b, κ (σ b) → valuationSubringInProof (ι (σ b)), (TotalDegreeMatrixCondition (Δ.ixImpl fun b => κ (σ b)) fun z => P z.1 z.2) → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (P b)) →
      MatrixPderivGtNotAndCases Γ fun a => ∃ P : κ a → valuationSubringInProof (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P) ∧
  ∀ (U : ∀ a, Set (ι a → ℂ)) (Φ : ∀ a, Set (ι a → ℂ) → Prop), mvPolynomialInProof_2 Γ U → (∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ S : ∀ b, Set (ι (σ b) → ℂ), mvPolynomialInProof_2 Δ S → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (S b)) →
    MatrixPderivGtNotAndCases Γ fun a => ∃ S, CsImpl (n a) (U a) S ∧ Φ a S
def MatrixIsHomogeneousCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → (∀ Γ n F, PrimrecPredEncCondition Γ n → matrixInProof_24 Γ F → MatrixPderivGtNotAndCases Γ fun a => CardNatAbsCondition (n a) (F a)) ∧ (SubalgebraEndCondition fun Γ ι _ _ => ∀ n (P : ∀ a, valuationSubringInProof (ι a)), PrimrecPredEncCondition Γ n → TotalDegreeMatrixCondition Γ P →
    (MatrixPderivGtNotAndCases Γ fun a => P a = 0) ∧ (MatrixPderivGtNotAndCases Γ fun a => TotalDegreeCoeffCondition_4 (n a) (P a)) ∧ MatrixPderivGtNotAndCases Γ fun a => (P a).IsHomogeneous (n a)) ∧
  (∀ Γ n N (Z : ∀ a, Set (Pt (N a))), PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ N → mvPolynomialInProof_2 Γ Z → (MatrixPderivGtNotAndCases Γ fun a => SizedImpl (n a) (Z a)) ∧ mvPolynomialInProof_2 Γ fun a => isGaloisLeFinrank (n a) (Z a)) ∧
  ∀ k N (Y : Set (Pt N)), N ≤ k → SizedImpl k Y → CsImpl ((k + 2) ^ (k + 1)) {x | x ≠ 0} Y
def IsHomogeneousCondition_11 : Prop := SchemeBranchSmoothCurveIntegralData → ∀ (Γ : EncArrTopEncData) (N d : Γ.α → ℕ), (∀ Φ : ∀ a, MvPolynomialIsHomogeneousAlgebraic ℂ (N a) (d a) → Prop, PrimrecPredEncCondition Γ N → PrimrecPredEncCondition Γ d →
    (∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ f : ∀ b, MvPolynomialIsHomogeneousAlgebraic ℂ (N (σ b)) (d (σ b)), IsHomogeneousCondition Δ f → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (f b)) → MatrixPderivGtNotAndCases Γ fun a => ∃ f, Φ a f) ∧
  ∀ f : ∀ a, MvPolynomialIsHomogeneousAlgebraic ℂ (N a) (d a), IsHomogeneousCondition Γ f → (∀ Δ σ, EncPrimrecCondition Γ Δ σ → IsHomogeneousCondition Δ fun b => f (σ b)) ∧ ∀ n, PrimrecPredEncCondition Γ n →
    (∀ x, MatrixMvPolynomialCondition Γ x → MatrixMvPolynomialCondition Γ fun a => (f a).eNNRealIdentity^[n a] (x a)) ∧ (mvPolynomialInProof_2 Γ fun a => quantitativeComputable (f a) (n a)) ∧ (MatrixPderivGtNotAndCases Γ fun a => QuantitativeComputableCondition (n a) (f a)) ∧ MatrixPderivGtNotAndCases Γ fun a => MatrixZModCondition_4 (n a) (f a)
def MvPolynomialCondition_34 : Prop := SchemeBranchSmoothCurveIntegralData → (SubalgebraEndCondition fun Γ ι _ _ => ∀ n (U Z : ∀ a, Set (ι a → ℂ)), PrimrecPredEncCondition Γ n → mvPolynomialInProof_2 Γ U → mvPolynomialInProof_2 Γ Z → (MatrixPderivGtNotAndCases Γ fun a => CsImpl (n a) (U a) (Z a)) ∧ MatrixPderivGtNotAndCases Γ fun a => MvPolynomialEvalCondition_6 (n a) (Z a)) ∧
  ∀ Γ n N M, PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ N → PrimrecPredEncCondition Γ M → (∀ Z : ∀ a, Set (Pt (N a)), mvPolynomialInProof_2 Γ Z → MatrixPderivGtNotAndCases Γ fun a => subringInProof_9 (n a) (Z a)) ∧ (mvPolynomialInProof_2 Γ fun a => mvPolynomialLeCard ℂ (N a) (M a)) ∧
    ∀ Z : ∀ a, Set (valuationSubringTotalDegree (N a) (M a)), mvPolynomialInProof_2 Γ Z → MatrixPderivGtNotAndCases Γ fun a => ElimInlCondition (n a) (Z a)
def MvPolynomialSubringCondition_3 (Φ : ∀ (Γ : EncArrTopEncData) {N d : Γ.α → ℕ}, (∀ a, MvPolynomialIsHomogeneousAlgebraic ℂ (N a) (d a)) → (∀ a, Set (Pt (N a))) → (Γ.α → ℕ) → Prop) : Prop :=
  SchemeBranchSmoothCurveIntegralData → ∀ (Γ : EncArrTopEncData) (N d : Γ.α → ℕ) (f : ∀ a, MvPolynomialIsHomogeneousAlgebraic ℂ (N a) (d a)) Z n, IsHomogeneousCondition Γ f → mvPolynomialInProof_2 Γ Z → PrimrecPredEncCondition Γ n → Φ Γ f Z n
def SubringSubfieldCondition_4 : Prop := MvPolynomialSubringCondition_3 fun Γ _ _ f Z n => MatrixPderivGtNotAndCases Γ fun a => ValuationSubringUnivCondition (n a) (f a) (Z a)
def SubringSubfieldCondition_3 : Prop := MvPolynomialSubringCondition_3 fun Γ _ _ f Z n => (MatrixPderivGtNotAndCases Γ fun a => subringInProof_5 (n a) (f a) (Z a)) ∧ MatrixPderivGtNotAndCases Γ fun a => subfieldInProof_2 (n a) (f a) (Z a)
def SubmonoidCondition_12 : Prop := SchemeBranchSmoothCurveIntegralData → SubalgebraEndCondition fun Γ ι _ _ => ∀ n Λ (y : ∀ a, ι a → ℂ), PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ Λ → MatrixMvPolynomialCondition Γ y → MatrixPderivGtNotAndCases Γ fun a => AtTopHQCondition (n a) (Λ a) (y a)
def SubmonoidCondition_6 : Prop := SchemeBranchSmoothCurveIntegralData → submonoidInProof ∧ idealMvPowerSeries_3
end EffectiveDefinability.mvPolynomialDistBound
