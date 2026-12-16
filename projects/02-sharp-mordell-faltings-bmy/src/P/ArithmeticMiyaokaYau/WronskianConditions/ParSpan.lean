import P.CurvesOverFunctionFields.LocalNodalReduction.Prods

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def ValuationMatrixCondition_2 : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def MatrixCastAddCondition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, mvPolynomialInProof_3 b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, mvPolynomialInProof_3 b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + valuationEqOne_2 (logHeightLeFinrank_2 β) b u r - valuationEqOne_2 (logHeightLeFinrank_2 β) b u 1)

def ValuationSubmoduleCondition_2 : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), PeriodPairMatrixPrimData b ν W →
    PeriodPairMatrixPrimData b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def ValuationMatrixCondition_4 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def ValuationSubmoduleCondition : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), PeriodPairMatrixPrimData b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def MvPolynomialTotalDegreeCondition_8 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def PrimesMatrixCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ tailGt X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.idealMvPowerSeries β) ∧ PeriodPairMatrixPrimData b (sSupInProof X n b) (X.R n 0) ∧
  gramEqDet (logHeightLeFinrank_2 b) (tailGt X b n) ⊆ tailGt X b n ∧ ∀ n', prodsImpl (tailGt X b n) (tailGt X b n') ⊆ tailGt X b (n + n')

def RangeBoundTopCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, ParTopCondition M (S.topInProof β) a ↔ ParTopCondition M β a) ∧ ParTopCondition M β 0 ∧
  (∀ a a', ParTopCondition M β a → ParTopCondition M β a' → ParTopCondition M β (a + a')) ∧ (∀ a ∈ M.idealMvPowerSeries β, ∀ a', ParTopCondition M β a' → ParTopCondition M β (a * a')) ∧
  (∀ a, ParTopCondition M β a → a ∈ M.idealMvPowerSeries β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.idealMvPowerSeries β, c • a ∈ M.idealMvPowerSeries β) ∧
  (∀ a ∈ M.idealMvPowerSeries β, ∀ a' ∈ M.idealMvPowerSeries β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.rangeBound → ∀ a ∈ M.idealMvPowerSeries β, ∀ a' ∈ M.idealMvPowerSeries β, M.red β.1 (M.par β * a + M.par (S.topInProof β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def CastMatrixCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.rangeBound, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.idealMvPowerSeries β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (ParTopCondition M β a ↔ b (l a) ≤ M.v (S.topInProof β).1 (M.par β))

def RangeBoundTopCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.rangeBound, ∀ h ∈ M.idealMvPowerSeries β, ∀ μ : Ω,
  M.v (S.topInProof β).1 h ≤ b μ → ∃ g ∈ M.idealMvPowerSeries β, ∃ a ∈ M.idealMvPowerSeries β, h = μ • g + M.par β * a

def PolynomialIdentityCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.idealMvPowerSeries β, M.gen X β * X.D a ∈ M.idealMvPowerSeries β ∧
  (β ∈ S.rangeBound → ParTopCondition M β (M.gen X β * X.D a))

def ValuationIdentityRedCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.idealMvPowerSeries β,
  (β.2.valuationIdentity (M.red β.1 a) = 1 → CosSinDistCondition β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.rangeBound → β.2.oneLeFinrank 2 (M.red β.1 a) → β.2.oneLeFinrank 2 (M.red β.1 (M.gen X β * X.D a)))

def TailGtRangeBoundCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ gramEqDet (logHeightLeFinrank_2 b) (tailGt_2 X b), φ ∈ tailGt X b 15 ∧ ∀ β ∈ S.rangeBound, ParTopCondition M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ tailGt X b 7, ∀ a' ∈ tailGt X b 7, ∀ β, (β.2.val (idealIdentity_6 X M 7 β a) ≠ 0 → β.2.valuationIdentity (idealIdentity_6 X M 7 β a') = 1 →
    CosSinDistCondition β (idealIdentity_6 X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.rangeBound → β.2.oneLeFinrank 2 (idealIdentity_6 X M 7 β a') → β.2.oneLeFinrank 2 (idealIdentity_6 X M 15 β (a * X.D a' - a' * X.D a)))

def TopIdentitySignIdentityCondition_3 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (E : Finset S.endInProof) (n : ℤ) (l : S.endInProof → L), S.GenusRangeBoundCondition →
  E ⊆ S.topIdentity → (∀ β ∈ E, S.signIdentity β ∉ E) → 2 ≤ n → ∃ y ∈ S.mvPowerSeries_2 n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def RangeBoundGenCondition : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (γ : S.endInProof) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.rangeBound → ∃ y ∈ S.mvPowerSeries_2 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.mvPowerSeries_2 n 0, γ.2.valuationIdentity (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.rangeBound, β ≠ γ → β.2.oneLeFinrank 2 (y β.1 * S.gen β ^ n))

def GenCondition_3 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (γ : S.endInProof) (n : ℤ), S.GenusRangeBoundCondition → 3 ≤ n →
  ∃ y ∈ S.mvPowerSeries_2 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def ValuationValuationSubringIsLocalData : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.endInProof, ∃ s ∈ tailGt X b n, γ.2.val (idealIdentity_6 X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.topIdentity, (∀ β ∈ E, S.signIdentity β ∉ E) → ∀ l : S.endInProof → L, ∃ s ∈ tailGt X b n,
    ∀ β ∈ E, β.2.val (idealIdentity_6 X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.endInProof, 0 < S.d γ.1 → ∃ s ∈ tailGt X b n, γ.2.valuationIdentity (idealIdentity_6 X M n γ s) = 1 ∧
    ∀ β ∈ S.rangeBound, β ≠ γ → β.2.oneLeFinrank 2 (idealIdentity_6 X M n β s))

def ValuationSubringMvPolynomial : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ n ≥ 2, ∀ E, SubDegLowFlagData S E → ∀ β ∈ E,
  ∃ g ∈ tailGt X b n, ∀ β' ∈ E, ParTopCondition M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def RangeBoundEtaleCoordinatesCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.rangeBound, logLeNatAbs (b μ) < M.lengthInProof β) → ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (T : Set S'.ι),
    ValuationEtaleCoordinatesSlopePar b M' ∧ ConstVarSaturationData M' T (logLeNatAbs (b μ))

def EtaleCoordinatesTopCondition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S)
  (M' : EtaleCoordinates Ω F S') (e : M'.RankMatrixCondition M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.topInProof β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.rangeBound ↔ e.up β ∈ S.rangeBound) ∧ ∀ i, S'.d i = S.d (e.ι i)

def EtaleCoordinatesCondition_10 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → ConstVarSaturationData M T (logLeNatAbs (b μ)) →
  ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (E : Finset S'.endInProof), ValuationEtaleCoordinatesSlopePar b M' ∧ PolynomialNatDegreeCondition_2 b M' E μ

def ElimExpCondition : Prop := FrameCondition_4 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genusImpl Ω F → ∀ η > (0 : ℝ),
  ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) (E : Finset S.endInProof) (μ : Ω), IdealMvPolynomialCutMoveData X b M ∧ PolynomialNatDegreeCondition_2 b M E μ ∧ logLeNatAbs (b μ) ≤ η

def CutOutInWeightGenCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.endInProof) (c : S.endInProof → Ω) (C : E → CutOutInWeightImpl L Ω F)
  (I : S.RingExpCharProveClosedDistance C) sp p, S.RangeBoundTopCondition_5 E → (∀ e : E, SubalgebraEndTopIntIdemData b M e.1 (c e.1) (C e)) → EtaleCoordinatesCutOutInWeightData M I sp p → ValuationEtaleCoordinatesSlopePar b (M.isIntegralAdjoin I sp p) →
    (∀ β, (M.isIntegralAdjoin I sp p).gen X (S.toLexIdentity C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.idealMvPowerSeries e.1,
      ParTopCondition (M.isIntegralAdjoin I sp p) (S.toLexIdentity C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ ParTopCondition M e.1 (a - algebraMap Ω F e₀)

def CutOutInWeightGenCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.endInProof) (c : S.endInProof → Ω) (C : E → CutOutInWeightImpl L Ω F)
  (I : S.RingExpCharProveClosedDistance C) sp p, S.RangeBoundTopCondition_5 E → (∀ e : E, SubalgebraEndTopIntIdemData b M e.1 (c e.1) (C e)) → EtaleCoordinatesCutOutInWeightData M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.idealMvPowerSeries e.1 → e.1.2.val (idealIdentity_6 X M n e.1 s) ≠ 0 →
      (S.placeInlInr C e l).2.val (idealIdentity_6 X (M.isIntegralAdjoin I sp p) n (S.placeInlInr C e l) s) ≠ 0

def EtaleCoordinatesTailGtCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.endInProof) (c : S.endInProof → Ω), ModelRangeBoundGenParData X b M P →
  S.RangeBoundTopCondition_5 P → (∀ β ∈ P, M.SubmoduleSubmoduleConditionCondition b β (c β)) → ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (P' : Finset S'.endInProof),
    ModelRangeBoundGenParData X b M' P' ∧ ∀ φ, φ ∈ sSupGen X b M' P' ↔ φ ∈ tailGt X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ ParTopCondition M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def TopIdentitySignIdentityCondition_2 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, M.lengthInProof (S.signIdentity β) < M.lengthInProof β →
  ∀ k, ∀ t ∈ tailGt X b k, ParTopCondition M β (t * M.gen X β ^ k) → (S.signIdentity β).2.valuationIdentity (idealIdentity_6 X M k (S.signIdentity β) t) = 1 →
    ∀ γ : S.endInProof, γ.1 = (S.topInProof β).1 →
      M.idealInProof Ω γ (t * M.gen X γ ^ k) = if γ = S.topInProof β then 1 else if γ = S.topInProof (S.signIdentity β) then -1 else 0

def TopIdentitySignIdentityCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ β ∈ S.topIdentity, M.lengthInProof (S.signIdentity β) < M.lengthInProof β →
  ∀ k, ∀ t ∈ tailGt X b k, ParTopCondition M β (t * M.gen X β ^ k) → (S.signIdentity β).2.valuationIdentity (idealIdentity_6 X M k (S.signIdentity β) t) = 1 →
    ∀ μ : Ω, M.lengthInProof (S.signIdentity β) = logLeNatAbs (b μ) →
      (∀ γ : S.endInProof, γ.1 = (S.topInProof β).1 → γ ≠ S.topInProof β → ∃ u ∈ M.idealMvPowerSeries γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.idealMvPowerSeries β, ∃ g ∈ M.idealMvPowerSeries β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.topInProof β) * μ • g

def IdealIdentityRangeBoundCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ Z : Finset S.endInProof, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ gramEqDet (logHeightLeFinrank_2 b) (tailGt_2 X b), (∀ γ ∈ Z, CosSinDistCondition γ (idealIdentity_6 X M 15 γ s)) ∧ ∀ β ∈ S.rangeBound, β ∉ Z → β.2.oneLeFinrank 2 (idealIdentity_6 X M 15 β s)

def IdealBirationalCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ E ⊆ S.topIdentity,
  ∃ s ∈ gramEqDet (logHeightLeFinrank_2 b) (tailGt_2 X b), ∃ t ∈ gramEqDet (logHeightLeFinrank_2 b) (tailGt_2 X b), BranchPointsPointsDimData X b M E 15 s t

def MatrixMvPolynomialCondition_5 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, PolynomialNatDegreeCondition_2 b M E μ → BranchPointsPointsDimData X b M E k s t →
  ∀ γ, ∀ a ∈ M.idealMvPowerSeries γ, (γ ∈ E ∨ S.topInProof γ ∈ E → ParTopCondition M γ a) → SmoothMatrixMembershipCondition X M γ k s t (μ • a)

def TailGtRangeBoundCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ k n, k + 2 ≤ n → ∀ s ∈ tailGt X b k,
  ∀ t ∈ tailGt X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.rangeBound, SmoothMatrixMembershipCondition X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, SmoothMatrixMembershipCondition X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ tailGt X b n, ∃ v ∈ tailGt X b n, μ • f = s * u + t * v

def Span : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, PolynomialNatDegreeCondition_2 b M E μ → ∀ f ∈ tailGt X b 32,
  (∀ β ∈ E, ParTopCondition M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ gramEqDet (logHeightLeFinrank_2 b) (prodsImpl (tailGt_2 X b) (tailGt X b 17))

def TailGtGenCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ E, SubDegLowFlagData S E → ∀ A ⊆ tailGt X b 2,
  ∀ φ ∈ tailGt X b 2, (∀ β ∈ E, ∃ a ∈ gramEqDet (logHeightLeFinrank_2 b) A, ParTopCondition M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ tailGt X b 30,
    ∃ f ∈ tailGt X b 32, (∀ β ∈ E, ParTopCondition M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ gramEqDet (logHeightLeFinrank_2 b) (prodsImpl A (tailGt X b 30))

def FinrankCondition_5 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, PolynomialNatDegreeCondition_2 b M E μ → ∀ A ⊆ tailGt X b 2, A.Finite →
  ∃ (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S') (P : Finset S'.endInProof), ModelRangeBoundGenParData X b M' P ∧ A ⊆ sSupGen X b M' P ∧
    ∀ φ ∈ sSupGen X b M' P, ∀ β ∈ E, ∃ a ∈ gramEqDet (logHeightLeFinrank_2 b) A, ParTopCondition M β ((μ • φ - a) * M.gen X β ^ 2)

def GenusTailGtCondition : Prop := FrameCondition_4 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genusImpl Ω F → ∀ A ⊆ tailGt X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof) (μ : Ω), ModelRangeBoundGenParData X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ logLeNatAbs (b μ) ≤ η ∧
    A ⊆ sSupGen X b M P ∧ ∀ φ ∈ sSupGen X b M P, ∀ g ∈ tailGt X b 30,
      μ • (φ * g) ∈ gramEqDet (logHeightLeFinrank_2 b) (prodsImpl (tailGt_2 X b) (tailGt X b 17) ∪ prodsImpl A (tailGt X b 30))

def RangeBoundExpLenCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.rangeBound,
  PeriodPairMatrixPrimData b (expLen b (sSupGen X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, expLen b (sSupGen X b M P) q ≤ 1 ↔ q ∈ sSupGen X b M P

def TailGtRangeCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, ModelRangeBoundGenParData X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ sSupGen X b M P) →
    (∀ q ∈ tailGt X b 2, κ • q ∈ gramEqDet (logHeightLeFinrank_2 b) (.range G)) → ∑ β ∈ P, M.lengthInProof β ≤ n * logLeNatAbs (b κ) + ∑ j, logLeNatAbs (b (c j))

def EtaleCoordinatesExpCondition : Prop := GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof) (θ : ℝ), 0 ≤ θ → ModelRangeBoundGenParData X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = evalEqZero X b (u a) η) → (∀ η ∈ sSupGen X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (expLen β (sSupGen X β M P)) (expLen β (sSupGen X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + valuationEqOne_2 (logHeightLeFinrank_2 β) b u r - valuationEqOne_2 (logHeightLeFinrank_2 β) b u 1

def UltrafilterTendstoAtTopRepData : Prop := GenusCondition_2 fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → CondSuccCondition (logHeightLeFinrank_2 β) X b w e δ →
    (∀ j, κ • e j ∈ tailGt X β w) ∧ ∀ q ∈ tailGt X β w, κ • q ∈ gramEqDet (logHeightLeFinrank_2 β) (.range e)

def AbsoluteValueIsNonarchimedean : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ tailGt X b w) ∧
    ∀ f ∈ tailGt X b w, κ • f ∈ gramEqDet (logHeightLeFinrank_2 b) (.range (G w))) → prodsImpl (tailGt X b 2) (tailGt X b 30) ⊆ tailGt X b 32 →
  φ ∈ tailGt X b 2 → (∀ f ∈ tailGt X b 30, μ • (φ * f) ∈ gramEqDet (logHeightLeFinrank_2 b) (prodsImpl (tailGt_2 X b) (tailGt X b 17) ∪
    prodsImpl (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (tailGt X b 30))) →
      (μ * κ ^ 4) • φ ∈ mulEqCol (logHeightLeFinrank_2 b) X 7 17 G q ν

def SpanConditionPointsCondition_6 : Prop := ValuationMatrixCondition_2
def SpanConditionPointsCondition : Prop := MatrixMvPolynomialCondition_23 → ValuationMatrixCondition_2 → MatrixCastAddCondition
def SpanConditionPointsCondition_4 : Prop := NormValuationMeanVData → ValuationSubmoduleCondition_2
def SpanConditionPointsCondition_2 : Prop := ValuationMatrixCondition_4
def SpanConditionPointsCondition_5 : Prop := NormValuationMeanVData → ValuationSubmoduleCondition_2 → ValuationMatrixCondition_4 → ValuationSubmoduleCondition
def ValuationConditionCondition_2 : Prop := MvPolynomialTotalDegreeCondition_8
def SpanConditionPointsCondition_3 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2
def SpanCondition_3 : Prop := BallEtaleSizedIteratesData → RangeBoundTopCondition
def PointsCondition_2 : Prop := BallEtaleSizedIteratesData → RangeBoundTopCondition → CastMatrixCondition
def ArithmeticLocCondition_3 : Prop := BallEtaleSizedIteratesData → RangeBoundTopCondition → RangeBoundTopCondition_2
def GenConditionCondition : Prop := BallEtaleSizedIteratesData → RangeBoundTopCondition → PolynomialIdentityCondition
def GenConditionCondition_7 : Prop := BallEtaleSizedIteratesData → ValuationIdentityRedCondition
def GenConditionCondition_2 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → PolynomialIdentityCondition → ValuationIdentityRedCondition → TailGtRangeBoundCondition_2
def GenConditionCondition_5 : Prop := BallEtaleSizedIteratesData → TopIdentitySignIdentityCondition_3
def GenConditionCondition_4 : Prop := BallEtaleSizedIteratesData → RangeBoundGenCondition
def GenConditionCondition_3 : Prop := BallEtaleSizedIteratesData → TopIdentitySignIdentityCondition_3 → RangeBoundGenCondition → GenCondition_3
def GenConditionCondition_6 : Prop := BallEtaleSizedIteratesData → TopIdentitySignIdentityCondition_3 → RangeBoundGenCondition → GenCondition_3 → ValuationValuationSubringIsLocalData
def IsAlgClosedToNatCondition : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → CastMatrixCondition → ValuationValuationSubringIsLocalData → ValuationSubringMvPolynomial
def ArithmeticConditionCondition_40 : Prop := BallEtaleSizedIteratesData → RangeBoundEtaleCoordinatesCondition
def ArithmeticConditionCondition_46 : Prop := GenusRangeBoundCondition_2 → EtaleCoordinatesTopCondition
def ArithmeticConditionCondition_63 : Prop := BallEtaleSizedIteratesData → EtaleCoordinatesTopCondition → EtaleCoordinatesCondition_10
def ArithmeticCondition_41 : Prop := BallEtaleSizedIteratesData → RangeBoundEtaleCoordinatesCondition → EtaleCoordinatesCondition_10 → ElimExpCondition
def ArithmeticLocCondition_11 : Prop := BallEtaleSizedIteratesData → RangeBoundTopCondition → CastMatrixCondition → CutOutInWeightGenCondition_2
def ArithmeticLocCondition_8 : Prop := BallEtaleSizedIteratesData → CutOutInWeightGenCondition
def ArithmeticLocCondition_6 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → CutOutInWeightGenCondition_2 → CutOutInWeightGenCondition → EtaleCoordinatesTailGtCondition
def LiftConditionCondition_13 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → TopIdentitySignIdentityCondition_2
def LiftConditionCondition_15 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → RangeBoundTopCondition_2 → TopIdentitySignIdentityCondition_2 → TopIdentitySignIdentityCondition
def LiftConditionCondition_16 : Prop := BallEtaleSizedIteratesData → MvPolynomialTotalDegreeCondition_8 → PrimesMatrixCondition_2 → RangeBoundTopCondition → TailGtRangeBoundCondition_2 → ValuationValuationSubringIsLocalData → IdealIdentityRangeBoundCondition
def FamQuantitativeCondition : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → TailGtRangeBoundCondition_2 → IdealIdentityRangeBoundCondition → IdealBirationalCondition
def LiftCondition_51 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → TopIdentitySignIdentityCondition → MatrixMvPolynomialCondition_5
def SpanFinrankConditionCondition_2 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → TailGtRangeBoundCondition
def FactorialConditionMonicCondition : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → IdealBirationalCondition → MatrixMvPolynomialCondition_5 → TailGtRangeBoundCondition → Span
def FinrankConditionSpanCondition : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → CastMatrixCondition → ValuationSubringMvPolynomial → TailGtGenCondition
def FinrankConditionCutOutInWeight_3 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → RangeBoundTopCondition → CastMatrixCondition → ValuationValuationSubringIsLocalData → EtaleCoordinatesTailGtCondition → FinrankCondition_5
def SpanFinrankConditionCondition : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → ElimExpCondition → Span → TailGtGenCondition → FinrankCondition_5 → GenusTailGtCondition
def ArithmeticLocCondition_5 : Prop := BallEtaleSizedIteratesData → ValuationSubmoduleCondition_2 → PrimesMatrixCondition_2 → CastMatrixCondition → RangeBoundExpLenCondition
def ArithmeticLocCondition_4 : Prop := BallEtaleSizedIteratesData → ValuationMatrixCondition_2 → PrimesMatrixCondition_2 → CastMatrixCondition → TailGtRangeCondition
def ArithmeticLocCondition_9 : Prop := BallEtaleSizedIteratesData → GenusConditionMatrixCondition
def ArithmeticLocCondition_12 : Prop := BallEtaleSizedIteratesData → MatrixCastAddCondition → ValuationSubmoduleCondition → RangeBoundExpLenCondition → GenusConditionMatrixCondition → EtaleCoordinatesExpCondition
def SubmoduleCoreCondition : Prop := BallEtaleSizedIteratesData → GenusConditionMatrixCondition → UltrafilterTendstoAtTopRepData
def ArithmeticLocCondition_2 : Prop := AbsoluteValueIsNonarchimedean
def ArithmeticLocCondition_7 : Prop := BallEtaleSizedIteratesData → ValuationValuationSubringIsLocalData → GenusConditionMatrixCondition → EtaleCoordinatesExpCondition → GenusConditionGenusCondition
def ArithmeticLocCondition_10 : Prop := BallEtaleSizedIteratesData → PrimesMatrixCondition_2 → GenusTailGtCondition → TailGtRangeCondition → EtaleCoordinatesExpCondition → UltrafilterTendstoAtTopRepData → AbsoluteValueIsNonarchimedean → OddGenusConditionCondition

end Arithmetic.Parshin.Loc
