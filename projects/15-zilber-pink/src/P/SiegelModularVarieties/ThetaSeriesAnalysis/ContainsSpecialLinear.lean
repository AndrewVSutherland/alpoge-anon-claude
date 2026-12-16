import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExtFderiv
import P.SiegelModularVarieties.ThetaCharacteristicMaps.SubMembershipMatrixCondition
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties Matrix Complex MvPolynomial
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg inrSubmodule)
open SiegelModularVarieties.N (MatrixDiagonalCondition polynomialIdentity)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition mulEqDiagonal)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ContainsSpecialLinearImpl (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => iteratedTower (E k R) (E k R)

def valuationLtOne (M : ℕ) (c : Fin g → toLexInProof g M) (τ : Pt g) : ℂ :=
  (of fun j a => inrSubmodule τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure ValuationCondition (g M b : ℕ) : Prop where
  low : iteratedTower 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  maxIdentity : MatrixZModCondition g M (univFilter_2 g M)
  overSpec : FromBlocksMetricCondition g M
  as : MetricBallCondition_5 g M
  red : (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixDiagonalCondition (arithmeticActionImpl γ.1 τ)) ∧ (∀ τ : Pt g, MatrixDiagonalCondition τ → MatrixIsSymmHermiteHermiteData (1 / polynomialIdentity g) τ) ∧ polynomialIdentity g ≤ b
  base : Base g M (1 / N.polynomialIdentity g) (univFilter_2 g M)
  decay : ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖spanBound M τ i‖) ∧ (∀ i, ‖spanBound M τ i‖ ≤ b) ∧
    ∀ T ∈ univFilter_2 g M, ‖∏ i ∈ T, spanBound M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : Pt g) (k : snocLast) [NumberField k] (c₀ : toLexInProof g M) (y : toLexInProof g M → k), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = matrixIdentity_3 M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  mvPolynomialDistinct_3 : ∀ c : Option (Option (matrixInProof_34 g)) → toLexInProof g M, ∃ P : MvPolynomial (Option (Option (matrixInProof_34 g))) ℤ, P ≠ 0 ∧ IntegralClosureBounds.submoduleInProof_10 P b (2 ^ b) ∧
    ∀ τ ∈ pNeEval g, ∀ s : ℂ, aeval (fun i => s * spanBound M τ (c i)) P = 0
  pMembership : ∀ (e : Fin g → toLexInProof g M) (c : Option (matrixInProof_34 g) → toLexInProof g M), ∃ P : MvPolynomial (Option (Option (matrixInProof_34 g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ pNeEval g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * valuationLtOne M e τ) fun i => s * spanBound M τ (c i)) P = 0
def SubMembershipValuationCondition : Prop := ∀ g M, 0 < M → subMembership g ∣ M → ValuationCondition g M (E 20 M)

def FlipConditionCondition (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔩 τ →
  MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N → ∃ v : DerivationConstLinOrdCases g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0
def SubMembershipUnivCondition (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ pNeEval g, IntermediateFieldFiniteDimensional ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), IntegralIdentityLogCondition 𝔥 τ ∧ minpolyIdentity 𝔥 τ = sd τ ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ N ≤ b * d ^ b
def UnivCastCondition (g M : ℕ) (𝔉 : Pt g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (Pt g)), 0 < e →
  MvPolynomialEvalCondition_9 Set.univ M δ V → ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → DerivationConstLinOrdCases g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ),
      MetricBallCondition τ ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ DifferentiableOnIccCondition (w t) (τ t)
def SequenceOfBlowupsSubmoduleCondition : Prop := ∀ g M 𝒯 (𝔉 : Pt g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), MatrixZModCondition g M 𝒯 → FromBlocksMetricCondition g M → MetricBallCondition_5 g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, 𝔉 (arithmeticActionImpl γ.1 τ)) → (∀ τ, 𝔉 τ → MatrixIsSymmHermiteHermiteData c τ) →
  FlipConditionCondition g c b → SubMembershipUnivCondition g M b → UnivCastCondition g M 𝔉 C →
    NumberFieldFinrankCondition_5 g M (fun δ e => (iteratedTower 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def ContainsSpecialLinearCondition_5 : Prop := ∀ g (c : ℝ) R, ContainsSpecialLinearImpl R → g ≤ R → 0 < c → c⁻¹ ≤ R → FlipConditionCondition g c (E 12 R)

def nonnegativeInProof (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def matrixInProof_43 (v : submoduleInProof_9 g) (i j : Fin g) : ℝ := (sym v i j).im
def mvPowerSeries (g : ℕ) : Set (submoduleInProof_9 g) := {v | (∀ i, 1 < nonnegativeInProof g * matrixInProof_43 v i i) ∧ (∀ i j, |matrixInProof_43 v i j| < nonnegativeInProof g * matrixInProof_43 v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, matrixInProof_43 v i i * m i ^ 2 < nonnegativeInProof g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def minAnalyticAt (v Δ : submoduleInProof_9 g) : ℝ := ∑ p : matrixInProof_34 g, ‖Δ p‖ / min (matrixInProof_43 v p.1.1 p.1.1) (matrixInProof_43 v p.1.2 p.1.2) ^ 2
def matrixInProof_24 (w : submoduleInProof_9 g → ℝ) (f : submoduleInProof_9 g → ℂ) : Prop :=
  ∀ v ∈ mvPowerSeries g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * minAnalyticAt v Δ
def valuationSubringInProof {ν : Type} (φ : ν → submoduleInProof_9 g → ℂ) (b : ℕ) (f : submoduleInProof_9 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ mvPowerSeries g, f v = eval (fun a => φ a v) P
structure SubmoduleMatrixCardSymData (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → submoduleInProof_9 g → ℂ) (ψ : submoduleInProof_9 g → submoduleInProof_9 g) (δ : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g)
    (G : submoduleInProof_9 g → matrixSymplecticGroup g ℂ) (s : submoduleInProof_9 g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  analyticAtGtPolynomial : ∀ a, AnalyticOnNhd ℂ (φ a) (mvPowerSeries g)
  small : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ mvPowerSeries g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  proveClosedDistanceConstraints : ∀ a k, valuationSubringInProof φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : submoduleInProof_9 g → matrixSymplecticGroup g ℂ, (∀ i j, valuationSubringInProof φ b fun v => Ω v i j) ∧
    ∀ v ∈ mvPowerSeries g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ mvPowerSeries g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  valuationLePow : ∀ i j, matrixInProof_24 (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : matrixSymplecticGroup g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (matrixInProof_34 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ mvPowerSeries g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  spanBound : ∀ c, ∃ a, ∀ v ∈ mvPowerSeries g, s v ≠ 0 ∧ φ a v = s v * spanBound M (sym v) c
def SubmoduleValuationConditionCondition_3 (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → submoduleInProof_9 g → ℂ), ∃ ψ δ G s, SubmoduleMatrixCardSymData M b φ ψ δ G s
def ValuationConditionSubmoduleCondition : Prop := ∀ g M b, ValuationCondition g M b → SubmoduleValuationConditionCondition_3 g M (E 2 b)
def SubmoduleCardCondition_13 (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 I)) (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition 14)
  (τ : (I → ℝ) → Pt g) (s : submoduleExt I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (MaxSynthPendingDepthDifferentiableTheory.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ pNeEval g ∧ s t ≠ 0) ∧
  (∀ p, MatrixDiagonalCondition p → p ∈ Set.range τ) ∧ (∀ i j, StdElimCondition L b fun t => τ t i j) ∧ ∀ c, StdElimCondition L b fun t => s t * spanBound M (τ t) c
def DifferentiableOnBallCondition_2 : Prop := ∀ g M b, iteratedTower 3 (g + 8) ≤ b → SubmoduleValuationConditionCondition_3 g M b → SubmoduleCardCondition_13 g M (E 1 b)
def AnalyticAtNhdsCondition : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def BinaryPolynomialTopCondition : Prop := ∀ g M b, 0 < M → iteratedTower 3 (g + 8) ≤ b → SubmoduleCardCondition_13 g M b →
  UnivCastCondition g M MatrixDiagonalCondition fun δ e => iteratedTower (16 * g ^ 4 + 27) (δ + e + b)

def ContainsSpecialLinearCardCondition_20 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), ContainsSpecialLinearImpl R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), ThetaFunctions.SubmoduleSpanCondition_19 (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ ThetaFunctions.MatrixCoreConditionCondition_3 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, ThetaFunctions.isAlgebraicIff x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, ThetaFunctions.isAlgebraicIff x ∈ 𝔫 → (∀ y, ThetaFunctions.isAlgebraicIff y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def MvPolynomialSubmoduleCondition_4 (g M b : ℕ) : Prop := ∀ c₀ : toLexInProof g M, ∃ 𝓔 : Finset (MvPolynomial (Option (toLexInProof g M)) ℤ),
  (∀ f ∈ 𝓔, IntegralClosureBounds.submoduleInProof_10 f b (2 ^ b)) ∧ (∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (toLexInProof g M) => o.elim (ex (1 / (8 * M ^ 2))) (matrixIdentity_3 M c₀ τ)) f = 0) ∧
  ∀ x : toLexInProof g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (toLexInProof g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, GaloisOrbitLemmas.CardSubalgebraCondition T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 ∧ matrixIdentity_3 M c₀ τ = x
def SubalgebraSubIffCondition (g M c : ℕ) : Prop := ∀ (τ : Pt g) k η, subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η →
  ∃ N, MumfordTateBounds.EncArrTopEncData τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def SubalgebraValuationPrimesCondition_2 (g M c : ℕ) : Prop := ∀ (τ : Pt g) k 𝔫 X, subalgebraInProof M k τ → valuationPrimes 𝔫 τ → 𝔫 ≤ subDep τ → 𝔫 ≠ ⊥ →
  MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X → ∃ (τ₁ : Pt g) (k₁ : snocLast), subalgebraInProof M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (subDep τ₁) < Module.finrank ℚ (subDep τ) ∧ ∀ N₁, MumfordTateBounds.EncArrTopEncData τ₁ N₁ → ∃ N, MumfordTateBounds.EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ c
def SubalgebraSubIffCondition_2 (g M c : ℕ) : Prop := ∀ (τ : Pt g) k N, subalgebraInProof M k τ → MumfordTateBounds.EncArrTopEncData τ N →
  DerivationMvPolynomialCondition M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    ThetaFunctions.SubmoduleSpanCondition_19 (mulEqDiagonal 𝔫) ∧ 𝔫 ≤ subDep τ ∧ SubSubmoduleCondition 𝔫 τ ∧ MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def ValuationConditionSubringCondition_2 : Prop := ∀ g M b, ValuationCondition g M b → SubalgebraSubIffCondition g M (E 30 b) ∧ SubalgebraValuationPrimesCondition_2 g M (E 30 b)
def ValuationConditionSubringCondition : Prop := ∀ g M b, ValuationCondition g M b → GaloisOrbitLemmas.subringInProof g M → MvPolynomialSubmoduleCondition_4 g M (E 8 b)
def ValuationConditionSubringCondition_3 (g M b : ℕ) : Prop := ValuationCondition g M b ∧ SubalgebraSubIffCondition g M b ∧ MvPolynomialSubmoduleCondition_4 g M b
def SubringValuationConditionCondition : Prop := ∀ g M b, GaloisOrbitLemmas.subringInProof g M → ValuationConditionSubringCondition_3 g M b → SubalgebraSubIffCondition_2 g M (E 40 b)
def ValuationConditionPolynomial : Prop := ∀ g M b, ValuationCondition g M b → ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData (1 / polynomialIdentity g) τ → subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η →
  ∀ i j, |ofRealIdentity τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def ContainsSpecialLinearCondition_3 : Prop := ∀ g M b, ContainsSpecialLinearImpl b → g ≤ b → 0 < M → M ≤ b → SubalgebraSubIffCondition g M b → SubalgebraValuationPrimesCondition_2 g M b → SubalgebraSubIffCondition_2 g M b → SubMembershipUnivCondition g M (E 3 b)
def HImageDisjointAckConditionCondition : Prop := SubMembershipValuationCondition → SequenceOfBlowupsSubmoduleCondition → ContainsSpecialLinearCondition_5 → ValuationConditionSubmoduleCondition → DifferentiableOnBallCondition_2 → BinaryPolynomialTopCondition → ValuationConditionSubringCondition_2 → ValuationConditionSubringCondition → SubringValuationConditionCondition → ContainsSpecialLinearCondition_3 → ComputableNumberFieldCondition

end SiegelOptimalBounds
