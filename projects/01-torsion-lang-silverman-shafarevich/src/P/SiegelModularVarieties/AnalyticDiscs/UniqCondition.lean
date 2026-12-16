import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubmonoidNormalizer
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def DifferentiableOnBallCondition_2 : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def DifferentiableBoundCondition : Prop := ∀ (g k n : ℕ) (a b : AnalyticOnNhdBallMapsToKroneckerData g) (f : submoduleInProof_9 g → ℂ) (M : ℝ) (Z : Finset ℂ), a.subalgebraSubring → Differentiable ℂ f →
  BoundCondition InrInlCondition_2 k a b → (∀ w ∈ submoduleInProof_11 g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def UniqCondition_2 : Prop := BallEqvCondition → AevalIdentityArithmeticAction → EqvSymCondition → DifferentiableOnBallCondition_2 → DifferentiableBoundCondition
def uniqInProof {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def DifferentiableCondition_3 : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → uniqInProof a = uniqInProof a * (r₀ • 1 + r₁ • b) * uniqInProof b
def DifferentiableCondition : Prop := ∀ g, ∃ c : ℕ, ∀ y : DerivationConstLinOrdCases g ℝ, ∃ F : submoduleInProof_9 g → DerivationConstLinOrdCases g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ submoduleInProof_11 g, (Dd (castAddNatAdd w) (castAddNatAdd w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (castAddNatAdd w) →
    (Bd μ y → Bd (B ^ c * μ) (F w)) ∧ (Bd μ (F w) → Bd (B ^ c * μ) ((Dd (castAddNatAdd w) (castAddNatAdd w) ^ 2) y))
def CoefficientNormExpCondition_2 : Prop := coefficientNormImpl → AevalIdentityArithmeticAction → CoreConditionSpanInsertCondition → DifferentiableCondition_3 → DifferentiableCondition
def ExpCardCondition_5 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y Z : ℝ),
  TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (τ₀ false)) → Y ≤ Z → ∃ (v : DerivationConstLinOrdCases g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ Bd (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, LieValuationPrimesCondition_3 𝔥 (τ false) ∧ AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def FamSubmonoidCondition_2 : Prop := LieSubmoduleCondition → LieSubmoduleSubmoduleCondition_3 → BallEqvCondition → AevalIdentityArithmeticAction → LieSpanInsertCondition → ExpCardCondition_5
def FamSubmonoidCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 (A : Set G) (B η : ℝ) (v : DerivationConstLinOrdCases g ℤ),
  FamImpl ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → submoduleInProof_7 (ρ false) A B → Bd B v → ∀ τ ∈ 𝒯, Bd B (ofRealIdentity (τ false)) →
  Dd (ofRealIdentity (τ false)) (ofRealIdentity (τ false)) (spanInsert v) = 0 → η * B ^ c ≤ 1 → (∀ γ, SubGenBotBotMemCases A c γ →
    Bd η ((Dd (ofRealIdentity (arithmeticActionImpl (ρ false γ).1 (τ false))) (ofRealIdentity (arithmeticActionImpl (ρ false γ).1 (τ false))) ^ 2) (spanInsert v))) →
  ∀ τ' ∈ 𝒯, Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false)) (spanInsert v) = 0
def CoefficientNormExpCondition : Prop := coefficientNormImpl → TendstoFilterCondition → LinearIndependentCondition_3 → CoreConditionSpanInsertCondition → SubmonoidCondition → FamClosureCondition → FamSubmonoidCondition
def ExpLieCondition : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ),
  TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), LieValuationPrimesCondition_3 𝔥 (τ false) ∧
    MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, SubSubmoduleCondition 𝔥 (τ' false)
def ArithmeticActionCondition_4 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition_3 → AevalIdentityArithmeticAction → EqvSymCondition → LieSpanInsertCondition → DifferentiableBoundCondition → DifferentiableCondition → ExpCardCondition_5 → FamSubmonoidCondition → ExpLieCondition
def valuationStrictBound (α : Bool → submoduleAddSubmonoid g) (τ : Bool → Pt g) : Bool → Pt g := fun j => arithmeticActionImpl (α j).1 (τ j)
def ArithmeticActionCondition_6 : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → submoduleAddSubmonoid g),
    TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → TwoFamGenSymData c₀ (fun j => mulAutConj (α j) (ρ j)) (valuationStrictBound α '' 𝒯) A (a.map (submoduleInProof_13 (α false))) (valuationStrictBound α τ₀) (Y + 1)) ∧
  ∀ (α : submoduleAddSubmonoid g), ∀ τ ∈ pNeEval g, (∀ Y, MatrixDerivationCondition (arithmeticActionImpl α.1 τ) Y → MatrixDerivationCondition τ Y) ∧
    ∀ 𝔥, LieValuationPrimesCondition_3 𝔥 τ → ∃ lieInProof_140, numberFieldHeight (derivationInProof α.1) 𝔥 lieInProof_140 ∧ LieValuationPrimesCondition_3 lieInProof_140 (arithmeticActionImpl α.1 τ)
def ExpArithmeticActionCondition_2 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → TendstoFilterCondition → SymplecticGroupSubDepCondition → ComputableTrdegCondition → AevalIdentityArithmeticAction → EqvSymCondition → CoreConditionSpanInsertCondition → ArithmeticActionCondition_6
def ExpArithmeticActionCondition_3 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ) (α κ : submoduleAddSubmonoid g) b 𝔥 N v
  (K : ℕ), TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (arithmeticActionImpl α.1 (τ₀ false))) → ∀ s ∈ 𝒯, LieValuationPrimesCondition_3 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ pNeEval g → (fun j => cond j (arithmeticActionImpl κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (arithmeticActionImpl κ.1 b) → s true ≠ arithmeticActionImpl κ.1 (s false) →
  MatrixDerivationCondition (s false) (Y ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity →
    ∀ v' : DerivationConstLinOrdCases g ℤ, ArithmeticSubmoduleMatrixCondition K c fun γ =>
      Dv l (kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹))
def ExpCondition_24 : Prop := TendstoFilterCondition → LieSubmoduleSubmoduleCondition_3 → AevalIdentityArithmeticAction → CoreConditionSpanInsertCondition → SubmonoidCondition → LieSpanInsertCondition → IsHomogeneousAevalCondition → FamClosureCondition → R1Impl → SubfieldAddSubmonoidCondition → ExpLieCondition → ArithmeticActionCondition_6 → ExpArithmeticActionCondition_3
def ExpArithmeticActionCondition : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ) (α : submoduleAddSubmonoid g) (T : G) 𝔥 N v
  (K : ℕ), TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (arithmeticActionImpl α.1 (τ₀ false))) → ∀ s ∈ 𝒯, LieValuationPrimesCondition_3 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (arithmeticActionImpl (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ false T).1 - 1) →
  MatrixDerivationCondition (s false) (Y ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity →
    ArithmeticSubmoduleMatrixCondition K c fun γ => Dv l (kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1))
def UniqCondition_3 : Prop := TendstoFilterCondition → LieSubmoduleSubmoduleCondition_3 → AevalIdentityArithmeticAction → CoreConditionSpanInsertCondition → SubmonoidCondition → LieSpanInsertCondition → IsHomogeneousAevalCondition → R2Impl → SubfieldAddSubmonoidCondition → ExpLieCondition → ArithmeticActionCondition_6 → ExpArithmeticActionCondition
def UniqCondition : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → MapsToCondition → MvPolynomialSubgroupCondition_36 → ExpArithmeticActionCondition_3 → ExpArithmeticActionCondition → IdealMvPolynomialCondition_8

theorem movePush (j1Impl : SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (coreInProof_10 : SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition) (powBoundLeTrans : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (analyticOnNhdInProof_3 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4)
    (uniqInProof_5 : MapsToCondition) (evalEqZero_3 : MvPolynomialSubgroupCondition_3) (specialisesElim : ComputableTrdegCondition) (ha2Impl : BallEqvCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (ch : EqvSymCondition)
    (uniq : MvPolynomialSubgroupCondition_16) (lift : UniformBoundsCondition_3) (hl : subgroupInProof_24) (push : DimEvalCondition) (move : SubgroupMvPolynomialCondition_2) (metricStrictBound : SubsemiringDepCondition) (root : PolynomialDifferentiableCondition)
    (uniqInProof_4 : MvPolynomialIsPreconnectedCondition_3) (uniqInProof_3 : MvPolynomialIsPreconnectedCondition_2) (uniqInProof_2 : SubgroupMvPolynomialCondition_5) (isHomogeneousDvdCastRingHom : IdealConditionCondition_2) (intermediateFieldIdentity : StarRingEndNcardCondition) (two : MatrixConditionMulActionCondition) (smImpl : DetConditionSubIffCondition) (univEvalGt : IdealConditionMvPolynomialCondition_2)
    (short : MatrixConditionCondition_12) (ha3Impl : EqvSymCondition_2) (aevalIdentity : MatrixAnalyticOnNhdCondition) (mapsToIdentity : AnalyticOnNhdMapsToCondition_5) (prodEqOne : MvPolynomialSubgroupCondition_24) (colIdentity : SubmoduleMvPolynomialCondition_4) (isOpenMemTarget : PolynomialNatDegreeCondition_6)
    (sep : PolynomialNatDegreeCondition) (res : MvPolynomialExpCondition) (mvPolynomialNeZero_14 : MvPolynomialBallCondition_2) (ind : BallAlgebraicIndependentCondition) (bp : SymCondition_4) (submoduleCondition_4 : SubmoduleCondition_49) : MvPolynomialSubgroupCondition_36 :=
  have _ := j1Impl
  have finsuppAntidiagIffDegree := move hl push
  submoduleCondition_4 j2Impl hValuationSubringGtPowerSeries powBoundLeTrans specialisesElim (isHomogeneousDvdCastRingHom hValuationSubringGtPowerSeries analyticOnNhdInProof_2 (uniqInProof_4 coreInProof_10 metricStrictBound root finsuppAntidiagIffDegree) uniqInProof_3 (uniqInProof_2 hl metricStrictBound))
    (short j2Impl analyticOnNhdInProof_2 specialisesElim finsuppAntidiagIffDegree (two specialisesElim intermediateFieldIdentity) (smImpl specialisesElim) (univEvalGt j2Impl hValuationSubringGtPowerSeries uniq (lift analyticOnNhdInProof_3))) valuationEqOne_5 ch
    (prodEqOne j2Impl hValuationSubringGtPowerSeries valuationEqOne_5 (ha3Impl ha2Impl valuationEqOne_5) aevalIdentity (mapsToIdentity ha2Impl valuationEqOne_5)) (colIdentity j2Impl hValuationSubringGtPowerSeries analyticOnNhdInProof_3 uniq) (isOpenMemTarget j2Impl hValuationSubringGtPowerSeries ha2Impl valuationEqOne_5) ind
    (bp metricStrictBound sep res mvPolynomialNeZero_14) uniqInProof_5 evalEqZero_3

theorem addBoundPos (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (colLeSpan : ContainsSpecialLinearCardCondition)
    (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (uniqInProof_5 : MapsToCondition) (submoduleCondition_4 : MvPolynomialSubgroupCondition_36) (specialisesElim : ComputableTrdegCondition) (ha2Impl : BallEqvCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (ch : EqvSymCondition)
    (mvPolynomialAeval_4 : MvPolynomialSubmonoidCondition) (vanishingIdealEqIdeal : SubmonoidClosureCondition) (pos : LinearIndependentCondition_4) (gram : LinearIndependentCondition_3) (gp : CoreConditionSpanInsertCondition_2) (t1 : CoreConditionSpanInsertCondition) (aevalEqSpan : LinearMapBilinFormCondition) (idealIdentity_2 : LinearMapBilinFormCondition_2)
    (t2 : CoefficientNormLieCondition_2) (t3Impl : CoefficientNormLieCondition) (idealIdentityCard : FamClosureCondition_2) (proveClosedDistanceConstraints_2 : CoefficientNormCoreCondition) (r1 : CoefficientNormFamCondition_2) (r2 : CoefficientNormFamCondition) (en : CoefficientNormCondition) (algebraMapIdentity_3 : DifferentiableOnBallCondition_2)
    (prop : UniqCondition_2) (ops : DifferentiableCondition_3) (baseSuppIdentity : CoefficientNormExpCondition_2) (addBoundCard : FamSubmonoidCondition_2) (gramCard : CoefficientNormExpCondition) (genIdentity : ArithmeticActionCondition_4) (matrixEqArithmeticAction_2 : ExpArithmeticActionCondition_2)
    (wittVector_7 : ExpCondition_24) (valuationLtPow : UniqCondition_3) (aMemIntermediateField : UniqCondition) : IdealMvPolynomialCondition_8 :=
  have s := aevalEqSpan t1
  have hCLeMax := t2 l1 t1
  have hDLeMax := t3Impl l1 expLeNorm logLeMul addBound_3 t1 hCLeMax
  have cg := idealIdentityCard idealIdentity_2 hCLeMax hDLeMax
  have traceEqZero := proveClosedDistanceConstraints_2 l1 l2Impl t1
  have maxLeTotalMem := gp (pos mvPolynomialAeval_4 vanishingIdealEqIdeal) gram
  have e := en l1 l2Impl expLeNorm logLeMul addBound_3 dimInProof_3 dimInProof_2 dimInProof_5 mulVecLinArithmeticAction colLeSpan
  have n := genIdentity j2Impl logLeMul dimInProof_5 valuationEqOne_5 ch hDLeMax (prop ha2Impl valuationEqOne_5 ch algebraMapIdentity_3) (baseSuppIdentity l1 valuationEqOne_5 t1 ops) (addBoundCard addBound_3 dimInProof_5 ha2Impl valuationEqOne_5 hDLeMax)
    (gramCard l1 l2Impl gram t1 s traceEqZero)
  have m := matrixEqArithmeticAction_2 j2Impl hValuationSubringGtPowerSeries l2Impl mulVecLinArithmeticAction specialisesElim valuationEqOne_5 ch t1
  aMemIntermediateField j2Impl uniqInProof_5 submoduleCondition_4 (wittVector_7 l2Impl dimInProof_5 valuationEqOne_5 t1 s hDLeMax maxLeTotalMem traceEqZero (r1 l1 t1 s hDLeMax cg traceEqZero) e n m)
    (valuationLtPow l2Impl dimInProof_5 valuationEqOne_5 t1 s hDLeMax maxLeTotalMem (r2 l1 t1 s hDLeMax cg) e n m)
end SiegelModularVarieties.GaloisOrbitLemmas
