import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer

noncomputable section

open MvPolynomial EffectiveDefinability.subalgebraInProof_5

namespace SmoothHypersurfaces.EffectiveFormImpl

def GroundNumberFieldCondition_2 : Prop := (∀ Γ P Q, MatrixPderivGtNotAndCases Γ P → MatrixPderivGtNotAndCases Γ Q → (MatrixPderivGtNotAndCases Γ fun a => P a ∨ Q a) ∧ MatrixPderivGtNotAndCases Γ fun a => P a → Q a) ∧
  (∀ Γ F G, matrixInProof_24 Γ F → matrixInProof_24 Γ G → (matrixInProof_24 Γ fun a => (F a)⁻¹) ∧ matrixInProof_24 Γ fun a => F a / G a) ∧
  (SubalgebraEndCondition fun Γ ι _ _ => (∀ P : ∀ a, ι a → Prop, (MatrixPderivGtNotAndCases (Γ.ixImpl ι) fun z => P z.1 z.2) → MatrixPderivGtNotAndCases Γ fun a => ∃ i, P a i) ∧
    ∀ P : ∀ a, (ι a → ℂ) → Prop, (MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => P z.1 z.2) → MatrixPderivGtNotAndCases Γ fun a => ∃ x, P a x) ∧
  ∀ (Γ : EncArrTopEncData) (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → ℂ), PrimrecPredEncCondition Γ p → MatrixMvPolynomialCondition Γ M →
    matrixInProof_24 Γ fun a => (Matrix.of fun i j => M a (i, j)).det

def MatrixValCondition : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (t : Γ.α → ℂ), PrimrecPredEncCondition Γ b → MatrixMvPolynomialCondition Γ y → matrixInProof_24 Γ t →
  (MatrixPderivGtNotAndCases Γ fun a => Val (b a) (y a) (t a)) ∧ (MatrixPderivGtNotAndCases Γ fun a => ValCondition (b a) (y a) (t a)) ∧ MatrixPderivGtNotAndCases Γ fun a => AlgImpl (b a) (y a) (t a)

def MatrixCondition_20 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ), PrimrecPredEncCondition Γ b → MatrixMvPolynomialCondition Γ y →
  (MatrixPderivGtNotAndCases Γ fun a => LeadInlCarrier (b a) (y a)) ∧ ∀ (t : Γ.α → ℂ) (v : ∀ a, ι a → ℂ), matrixInProof_24 Γ t → MatrixMvPolynomialCondition Γ v →
    MatrixPderivGtNotAndCases Γ fun a => SubmonoidMatrixSubmoduleIdealData (b a) (y a) (t a) (v a)

def SubalgebraEndCondition_4 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (κ : Γ.α → Type) [∀ a, subalgebraEnd_2 (κ a)] [∀ a, Fintype (κ a)] (b c : Γ.α → ℕ)
  (y : ∀ a, ι a → ℂ) (h h' : ∀ a, Fin (c a) → κ a → ℂ), PrimrecPrimrecRelCondition Γ κ → PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ c → MatrixMvPolynomialCondition Γ y →
  (MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) → (MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × κ a) => h' a q.1 q.2) →
    MatrixPderivGtNotAndCases Γ fun a => MvPolynomialSubmoduleSubgroupData (b a) (y a) (h a) (h' a)

def SmoothHypersurfacesEffectiveForm_2 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PrimrecPredEncCondition Γ E → PrimrecPredEncCondition Γ b →
  PrimrecPredEncCondition Γ p → MatrixMvPolynomialCondition Γ y → MatrixMvPolynomialCondition Γ τ → MatrixPderivGtNotAndCases Γ fun a => ValConditionCondition (E a) (b a) (y a) (τ a)

def ToLexCompletionConditionCondition : Prop := ∀ (Γ : EncArrTopEncData) (n d N : Γ.α → ℕ) (y : ∀ a, toLexInProof (n a) (d a) (N a) → ℂ), PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ d → PrimrecPredEncCondition Γ N → MatrixMvPolynomialCondition Γ y →
  (PrimrecPrimrecRelCondition Γ fun a => toLexInProof (n a) (d a) (N a)) ∧ (TotalDegreeMatrixCondition Γ fun a => submoduleSubfieldZMod_3 (y a)) ∧ MatrixPderivGtNotAndCases Γ fun a => CompletionCondition (y a)

def MvPolynomialCondition_21 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (E b n : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (F : ∀ a, MvPolynomial (Fin (n a)) ℂ),
  PrimrecPredEncCondition Γ E → PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ n → MatrixMvPolynomialCondition Γ y → TotalDegreeMatrixCondition Γ F → MatrixPderivGtNotAndCases Γ fun a => MatrixAlgCondition_2 (E a) (b a) (F a) (y a)

structure RingsPatchesGlobalData : Prop where
  LatticeSubmoduleCondition : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2
  IsNoetherianRingIsAlgebraicCondition : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MatrixValCondition
  valuationSubringInProof_4 : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MatrixCondition_20
  MatrixIntermediateFieldCondition_4 : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MatrixValCondition → SubalgebraEndCondition_4
  matrixCondition_7 : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MatrixValCondition → MatrixCondition_20 → SubalgebraEndCondition_4 → SmoothHypersurfacesEffectiveForm_2
  hMap_48 : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → ToLexCompletionConditionCondition
  hMap_9 : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MvPolynomialIsHomogeneousCondition_3 → MatrixValCondition → SmoothHypersurfacesEffectiveForm_2 → MvPolynomialCondition_21
  hMap_32 : EncArrCondition → SchemeBranchSmoothCurveIntegralData → PrimrecTopCondition → GroundNumberFieldCondition_2 → ToLexCompletionConditionCondition → MvPolynomialCondition_21 → SubMonotoneRelRelMapData → ComputableConditionCondition

theorem hyperbolicGtAck (logLeNatAbs : EncArrCondition) (k : SchemeBranchSmoothCurveIntegralData) (s : PrimrecTopCondition) (q : RingsPatchesGlobalData) (l : ConductorLevelGenConditionSearchData) (ce : TopIntSmulSubData) (ch : PrimrecNumberFieldCondition) (singleMembership : MvPolynomialIsHomogeneousCondition_6)
    (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (gi : ValuationSubringMvPolynomial_4) (eeImpl : SmoothHypersurfacesCondition) (ilImpl : CharZeroValuationSubringCondition) (sh : NumberFieldExpCondition) (normedFieldEqNorm : ValuationSubringMvPolynomial_5) (aevalLeMul : NumberFieldIsIntegralCondition)
    (ta : NumberFieldTraceCondition) : ComputableNumberFieldCondition_2 ∧ ComputableMvPolynomialCondition ∧ SzpiroImpl ∧ CountImpl :=
  have m := q.LatticeSubmoduleCondition k
  have v := q.IsNoetherianRingIsAlgebraicCondition k m
  have sz := l.C2Impl l.C1
  have starIdentity_2 := q.hMap_32 logLeNatAbs k s m (q.hMap_48 k m) (q.hMap_9 k m constantCoeffEqAdd v (q.matrixCondition_7 k m v (q.valuationSubringInProof_4 k m) (q.MatrixIntermediateFieldCondition_4 k m v)))
    (l.derivativeEqSubmodule constantCoeffEqAdd singleMembership sz l.fEqFinrank (l.evalNeEvalEval sz (l.matrixLeSubmodule l.C1) ce) l.xMemCard)
  have el := l.D2 l.C0 l.D1
  have ge := l.MatrixSubringIdentityCondition l.C0 l.D0Impl constantCoeffEqAdd sh l.fEqFinrank l.xMemCard starIdentity_2 ch el (l.MatrixIntermediateFieldCondition_2 constantCoeffEqAdd gi l.xMemCard) (l.submonoidCondition l.C0 l.D0Impl l.C1)
  have t3Impl := l.submonoidInProof_8 l.C0 l.D0Impl el constantCoeffEqAdd ilImpl
  have ltOfLeOfNeSubAddCancel := l.hMap_41 l.C0 constantCoeffEqAdd
  have powBoundInProof_10 := l.primrecInProof_3
  have measureInProof_2 := l.hMap_88 l.C0 l.D0Impl constantCoeffEqAdd ilImpl sh t3Impl normedFieldEqNorm ltOfLeOfNeSubAddCancel (l.hMap_93 l.C0 l.D0Impl ilImpl powBoundInProof_10 aevalLeMul ta) ge
  have sp := l.szpiro_3 l.C0 l.D0Impl eeImpl constantCoeffEqAdd gi ilImpl sh (l.hMap_117 l.C0 l.D0Impl) measureInProof_2
  ⟨l.hMap_79 l.C0 l.D0Impl constantCoeffEqAdd ilImpl sh measureInProof_2, l.hMap_56 l.C0 l.D0Impl constantCoeffEqAdd ilImpl t3Impl normedFieldEqNorm ltOfLeOfNeSubAddCancel powBoundInProof_10 measureInProof_2, sp, l.szpiroCount_2 l.C0 (l.hMap_42 sh) sp⟩

end SmoothHypersurfaces.EffectiveFormImpl
