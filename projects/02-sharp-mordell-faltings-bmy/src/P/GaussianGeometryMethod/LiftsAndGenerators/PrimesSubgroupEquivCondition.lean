import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

structure LowMidMonoBotData {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) : Prop where
  low : ∀ c y, K.SubmoduleCondition_8 c y → c ≤ K.Q ^ 200 → K.S.SubmoduleCondition y
  mid : ∀ c y, K.SubmoduleCondition_8 c y → c ≤ K.Q ^ 10 → K.SubmoduleSubmoduleConditionCondition y
  submoduleCondition_6 : ∀ y, K.SubmoduleSubmoduleConditionCondition y → K.S.SubmoduleCondition y
  mono : ∀ c c' y, K.SubmoduleCondition_8 c y → c ≤ c' → K.SubmoduleCondition_8 c' y
  mv : ∀ (g : subgroupEquiv) y, A.RangeStepCondition y → A.D (g • y) = A.D y ∧ radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment ∧ (∀ c, K.SubmoduleCondition_8 c y → K.SubmoduleCondition_8 c (g • y)) ∧
    (K.SubmoduleSubmoduleConditionCondition_2 y → K.SubmoduleSubmoduleConditionCondition_2 (g • y)) ∧ (K.SubmoduleSubmoduleConditionCondition y → K.SubmoduleSubmoduleConditionCondition (g • y))
  box : ∀ c c' y y', K.SubmoduleCondition_8 c y → K.SubmoduleCondition_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmoduleCondition_8 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.SubmoduleCondition_8 c y → K.SubmoduleCondition_8 (N * c) ((N : ℝ≥0) • y)
  cardGt_2 : ∀ y, K.SubmoduleSubmoduleConditionCondition_2 y → K.SubmoduleCondition_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmoduleCondition_8 c y → A.SubGenBotBotMemCases (y.step l) ∧ -A.asIdealEqP (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.SubGenBotBotMemCases T → -A.asIdealEqP T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmoduleCondition_8 1 x →
    K.SubmoduleSubmoduleConditionCondition ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ∧ K.SubmoduleSubmoduleConditionCondition (x ⊞₂ (N : ℝ≥0) • L2Filtration.ofLatticeElement T)
  zero : K.SubmoduleCondition_8 0 0
def ArithmeticCondition_8 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → LowMidMonoBotData K

structure MonoSubgroupEquivLocBotData {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) : Prop where
  mono : ∀ a y e e' i i' c c', K.subsemiringMvPolynomial Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.subsemiringMvPolynomial Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → submoduleInProof_16) φ (w' : σ → 𝒜' → A.idealMvPowerSeries) (g : subgroupEquiv) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z') (i' * K.π) → TopBotCondition φ w w' → K.subsemiringMvPolynomial Z w a y e (i + i') c →
    K.subsemiringMvPolynomial Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.idealMvPowerSeries) (g : subgroupEquiv) a y e i c, (∀ α, Loc (Z α)) → subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) K.π →
    (∀ v, ψ (φ v) = v) → TopBotCondition ψ w w' → K.subsemiringMvPolynomial Z w a y e (i + 1) c → K.subsemiringMvPolynomial Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.subsemiringMvPolynomial Z w a y e i c → K.subsemiringMvPolynomial Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.subsemiringMvPolynomial Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.subsemiringMvPolynomial Z w a y e i c → K.subsemiringMvPolynomial Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt_2 : ∀ a y e i, K.SubmoduleSubmoduleConditionCondition_2 y → K.subsemiringMvPolynomial Z w a y e i 1 → K.subsemiringMvPolynomial Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, MatrixCondition_2 P w) → K.subsemiringMvPolynomial Z w 0 0 0 i 0
  mvPolynomialDvdAeval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) y e i m, SubmoduleLiftCondition top bot →
    (∀ β, c β = 0 ∨ ∀ l, subMembership (fun j => a (top β, j)) l ≤ subMembership (fun j => a (bot β, j)) l) →
    (K.subsemiringMvPolynomial Z (matrixInProof_31 top bot c w) a y e i m ↔ K.subsemiringMvPolynomial Z w a y e i m)
  levelInProof : ∀ a y e i c, K.subsemiringMvPolynomial Z w a y e i c → K.S.NatDegreeBoundedDegreeCondition_2 Z y e (i * K.π) (c * K.μ)
def ArithmeticCondition_7 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries), MonoSubgroupEquivLocBotData K Z w
structure FrameInjectiveIntBotData {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] : Prop where
  frame : ∀ P, MatrixCondition_2 P (K.mvPolynomialIffEval σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ), Function.Injective f →
    (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → TopBotCondition (fun v => v ∘ Prod.map f id) (K.mvPolynomialIffEval τ) (K.mvPolynomialIffEval σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → IntMetricSpaceMulActionDepClass.int γ = true →
    TopBotCondition (updateTopUpdate (updateTop α γ u)) (K.mvPolynomialIffEval σ) (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.idealMvPowerSeries)) (K.mvPolynomialIffEval σ))
  mvPolynomialDvdAeval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SubmoduleLiftCondition top bot →
    (∀ v, topBot_2 top bot (-c) (topBot_2 top bot c v) = v) ∧ ValuationSubringFintyCondition (topBot_2 top bot c) ∧
    ((∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) → ∀ e : B → A.idealMvPowerSeries,
      TopBotCondition (topBot_2 top bot c) (matrixInProof_31 top bot e (K.mvPolynomialIffEval σ)) (matrixInProof_31 top bot (fun β => e β + K.val (c β)) (K.mvPolynomialIffEval σ)))
def DepMatrixDepCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ], FrameInjectiveIntBotData K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), matrixDep_4 K dep 0 = K.mvPolynomialIffEval (matrixInProof_2 dep) ∧
    matrixDep_3 K dep 0 = id ∧ (∀ v, matrixDep_3 K dep (-z) (matrixDep_3 K dep z v) = v) ∧ TopBotCondition (matrixDep_3 K dep z) (matrixDep_4 K dep z') (matrixDep_4 K dep (z' + z)) ∧
    (∀ P, MatrixCondition_2 P (matrixDep_4 K dep z)) ∧ matrixDep_4 K dep z =
      matrixInProof_31 (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) (fun β => (β, true)) (fun β => K.val (z (G.FamElimInrDepNilData.submatrixIdentity β))) (K.mvPolynomialIffEval (matrixInProof_2 dep))
def SubmoduleLocCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ)
  (Z : σ × K.C → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.subsemiringMvPolynomial (Z ∘ Prod.map f id) (K.mvPolynomialIffEval τ) b y e i c → K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ) a y e i c
def DepCondition_10 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : matrixInProof_2 dep × K.C → submoduleInProof_16)
  (z z' : ι → K.C → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.FamElimInrDepNilData.submatrixIdentity β) = z' (G.FamElimInrDepNilData.submatrixIdentity β)) →
  K.subsemiringMvPolynomial F (matrixDep_4 K dep z) (ξ • G.wt dep s t) y e i m → K.subsemiringMvPolynomial F (matrixDep_4 K dep z') (ξ • G.wt dep s t) y e i m
def SubmoduleCardCondition_5 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → submoduleInProof_16) (z : 𝒜 → ℝ) (i : ℕ), LocMeasureCondition Z z 0 →
    (∀ α, K.realInProof_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.FamImpl Z (i * K.π) ∧ K.S.FamImpl Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → submoduleInProof_16) (z : σ → ℝ), LocMeasureCondition Z (K.filterInProof_4 z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.realInProof_2 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.FamImpl Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.realInProof_2 ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp (z α) →
      ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (updateTopUpdate (updateTop α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SubmoduleLiftCondition top bot → (∀ β, K.realInProof_2 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.realInProof_2) ≤ Real.exp (z (top β) - K.existsMvPolynomialAeval I)) →
      ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (topBot_2 top bot c) Z) (K.π / 4)
def FamDistCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → submoduleInProof_16)
  (w : σ → 𝒜 → A.idealMvPowerSeries) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.FamImpl Z ((10 : ℕ) * K.π) →
  K.subsemiringMvPolynomial Z w a y e i c → K.subsemiringMvPolynomial Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - valuationLtOne K.S a b| ≤ e + e' + 1 ∧
  |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment - singleIdentityLeD K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valuationLtOne K.S b 0 + e' * (valuationLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.shiftByNegFirstMoment - valuationLtOne K.S a 0| ≤ e ∧ |y.firstMoment| ≤ e ∧ valuationLtOne K.S a a = 0
def PrimesLocCondition : Prop := ∀ {X : Type} [MetricSpace X] [MulAction subgroupEquiv X] [IsIsometricSMul subgroupEquiv X] {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16)
  (pt : X), (∀ α, Loc (Z α)) → SubgroupEquivSubmoduleCondition Z pt id 0 0 ∧ (∀ φ p δ p' δ', SubgroupEquivSubmoduleCondition Z pt φ p δ → p ≤ p' → δ ≤ δ' → SubgroupEquivSubmoduleCondition Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SubgroupEquivSubmoduleCondition Z pt φ p δ → SubgroupEquivSubmoduleCondition Z pt φ' p' δ' → SubgroupEquivSubmoduleCondition Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : X), SubgroupEquivSubmoduleCondition Z pt φ p δ → SubgroupEquivSubmoduleCondition Z pt' φ p (δ + 2 * dist pt pt')
def StdSubmoduleCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → submoduleInProof_16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  LocMeasureCondition Z (K.filterInProof_4 z) 0 → (∀ α, K.CardNatAbsCondition (IntMetricSpaceMulActionDepClass.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SubmoduleSubmoduleConditionCondition_2 y ∧ K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ) a y (K.erImpl 60) 100 1 ∧ A.D y ≤ K.affineHeightImpl z a + K.erImpl 60 * K.lam * K.J
def SubmoduleSubgroupEquivCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → submoduleInProof_16)
  (w w' : σ → 𝒜 → A.idealMvPowerSeries) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → subgroupEquiv)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.SubmoduleSubmoduleConditionCondition_2 y → K.subsemiringMvPolynomial Z w a y (K.erImpl 60) 100 1 → (∀ P, MatrixCondition_2 P w') →
  (∀ v, subalgebraMvPolynomial (submoduleInProof_21 (g v) Z) (eNNRealIdentity (φ v) Z) K.π ∧
    TopBotCondition (φ v) w (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.idealMvPowerSeries)) w')) →
  ∃ C : A.MvPolynomialPolynomialConstBallData K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.idealMvPowerSeries, varLocalHeight s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.subsemiringMvPolynomial Z (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.ringHomBound s)
      (K.k * (2 * K.erImpl 60)) 99 2
def StdLogCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → submoduleInProof_16) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMeasureCondition Z (K.filterInProof_4 z) 0 → (∀ δ, K.realInProof_2 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  IntMetricSpaceMulActionDepClass.int γ = true → z γ + 2 * K.realInProof_2 ≤ z α → K.SubmoduleSubmoduleConditionCondition_2 y → K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ) a y (K.erImpl 60) 100 1 →
  SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.EvalGtNcardCondition K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.realInProof_2 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    SubgroupEquivSubmoduleCondition (X := A.X P.1) Z ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • y)) (updateTopUpdate (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.erImpl 59)
def SubmoduleSubgroupEquivCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → submoduleInProof_16) (Z : 𝒜 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset MixedAlphabetIndex)
  (w : σ → 𝒮 ⊕ 𝒜 → A.idealMvPowerSeries) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), LocMeasureCondition (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set MixedAlphabetIndex)) → (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) →
  (∀ P, MatrixCondition_2 P fun α => w α ∘ Sum.inr) → K.subsemiringMvPolynomial (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : subgroupEquiv) (Z' : 𝒜 → submoduleInProof_16) (I' : Finset MixedAlphabetIndex), DifferentiableOnIccCondition I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set MixedAlphabetIndex)) ∧ (∀ P, MatrixCondition_2 P fun α => inlElim w α ∘ Sum.inr) ∧
    LocMeasureCondition (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.subsemiringMvPolynomial (Sum.elim Z₀ (Sum.elim Z Z')) (inlElim w) (inlInr_5 a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    valuationLtOne K.S (inlInr_5 a a) 0 = √2 * valuationLtOne K.S a 0
def SubmoduleCardCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
  (Z : σ × K.C → submoduleInProof_16) (z : σ → ℝ) (I₀ I : Finset MixedAlphabetIndex) (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMeasureCondition Z (K.filterInProof_4 z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set MixedAlphabetIndex)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set MixedAlphabetIndex)) → K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ) a y (K.erImpl 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → subgroupEquiv), (∀ l, DifferentiableOnIccCondition I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.SubmoduleCondition_8 (K.Q ^ 43) (U l) ∧ radius (U l).shiftByNegFirstMoment ≤ √2 ^ l * valuationLtOne K.S a 0 + 2 ^ l * (2 * K.erImpl 60)

def PrimesSubCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), PrimesSubgroupEquivPolynomialData A C → 1 ≤ R → k ≤ R → A.RangeStepCondition x → BinaryForms.IsIntegerStepWithin x R → A.SubGenBotBotMemCases T → (A.natDegreeNeEval_2 q).integralIdentity Λ = 0 →
  (A.natDegreeNeEval_2 q).integralIdentity p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.shiftByNegFirstMoment + δ) →
  Real.log (q : ℕ) * (A.natDegreeNeEval_2 q).b x Λ + J * conePairing x.shiftByNegFirstMoment x.shiftByNegFirstMoment - δ * J * radius x.shiftByNegFirstMoment ≤ Real.log (q : ℕ) * (A.natDegreeNeEval_2 q).b x p →
  -A.logInProof_2 q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X → A.logInProof_2 q Λ x ≤ Y →
  k * A.polynomialInProof_2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.shiftByNegFirstMoment + k))
def PrimesSubgroupEquivCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} (C J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : subgroupEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), PrimesSubgroupEquivPolynomialData A C → A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases K → (A.natDegreeNeEval_2 q).integralIdentity p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.polynomialInProof_2 q p T ≤ J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + toFunFinsupp) →
  (∀ T, A.polynomialInProof_2 q Λ T + J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment - eL ≤ A.polynomialInProof_2 q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.boundConditionPrimesLog q S K ≤ J * c * RealValuedLattice.rel S K - A.polynomialInProof_2 q (g • Λ) S - A.polynomialInProof_2 q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
