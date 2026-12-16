import P.PureShimuraVarieties.LieLattices.Closed

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev idealMvPowerSeries_2 (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)
abbrev toLexInProof (g M : ℕ) := idealMvPowerSeries_2 g → Fin M
abbrev DerivationConstLinOrdCases (g : ℕ) (R : Type) := Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def polynomialMvPolynomial (τ : Pt g) (y : idealMvPowerSeries_2 g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def spanBound (M : ℕ) (τ : Pt g) (c : toLexInProof g M) : ℂ := polynomialMvPolynomial τ fun i => ((c i : ℕ) : ℚ) / M
def mvPolynomialIsHomogeneous_41 (K : Set ℂ) (M : ℕ) : Set (Pt g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (toLexInProof g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (spanBound M τ) P}
def univSubgroup (M : ℕ) : Set (Pt g → ℂ) := mvPolynomialIsHomogeneous_41 Set.univ M
def IdealIndRenameBindData {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def adjoinLeSubmodule (g M : ℕ) : Subgroup (submoduleAddSubmonoid g) :=
  Subgroup.closure {γ | ∀ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M (arithmeticActionImpl γ.1 τ))}
def fixedFieldMemIcc (Γ : Subgroup (submoduleAddSubmonoid g)) (X : Set (Pt g)) : Set (Pt g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = arithmeticActionImpl γ.1 τ'}
def PrimesPminLogPminData (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def matrixIdentity_3 (M : ℕ) (c₀ : toLexInProof g M) (τ : Pt g) (c : toLexInProof g M) : ℂ := spanBound M τ c / spanBound M τ c₀
def IntermediateFieldFiniteDimensional (F : Subfield ℂ) (M d : ℕ) (τ : Pt g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, matrixIdentity_3 M c₀ τ c ∈ L
def castToBlocks (α : matrixSymplecticGroup g ℚ) (τ : Pt g) : Pt g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def MatrixIsSymmHermiteHermiteData (c : ℝ) (τ : Pt g) : Prop :=
  τ ∈ pNeEval g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def ofRealIdentity (τ : Pt g) : matrixSymplecticGroup g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : matrixSymplecticGroup g ℚ) : matrixSymplecticGroup g ℝ := A.map (Rat.cast : ℚ → ℝ)
def derivationInProof (A : matrixSymplecticGroup g ℤ) : matrixSymplecticGroup g ℚ := A.map (Int.cast : ℤ → ℚ)
def SubringIsHomogeneousOneData {R : Type} [CommRing R] (A : matrixSymplecticGroup g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def MatrixMatrixCondition (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, SubringIsHomogeneousOneData A
abbrev submoduleInProof_2 (𝔩 : Lie g) : Submodule ℝ (matrixSymplecticGroup g ℝ) := submoduleInProof_81 (𝔩 : Set (matrixSymplecticGroup g ℚ))
def SubSubmoduleCondition (𝔩 : Lie g) (τ : Pt g) : Prop :=
  τ ∈ pNeEval g ∧ MatrixMatrixCondition 𝔩 ∧ ∀ A ∈ 𝔩, ofRealIdentity τ * toR A - toR A * ofRealIdentity τ ∈ submoduleInProof_2 𝔩
def normLeSingle (τ : Pt g) : Submodule ℝ (matrixSymplecticGroup g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (ofRealIdentity τ) + LinearMap.mulRight ℝ (ofRealIdentity τ))
def submoduleSubmodule (𝔩 : Lie g) (τ₀ : Pt g) : Set (Pt g) := {τ ∈ pNeEval g | ofRealIdentity τ - ofRealIdentity τ₀ ∈ submoduleInProof_2 𝔩}
def minpolyIdentity (𝔩 : Lie g) (τ : Pt g) : ℕ := Module.finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ) / 2
def valuationPrimes (𝔩 : Lie g) (τ : Pt g) : Prop := SubSubmoduleCondition 𝔩 τ ∧ ∀ lieInProof_138 : Lie g, submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 lieInProof_138 → 𝔩 ≤ lieInProof_138
def IntegralIdentityLogCondition (𝔥 : Lie g) (τ : Pt g) : Prop := τ ∈ pNeEval g ∧ MatrixMatrixCondition 𝔥 ∧ ofRealIdentity τ ∈ submoduleInProof_2 𝔥
def subDep (τ : Pt g) : Lie g := sInf {𝔥 | ofRealIdentity τ ∈ submoduleInProof_2 𝔥}
def sd (τ : Pt g) : ℕ := minpolyIdentity (subDep τ) τ
def MatrixSubmoduleCondition (U : Set (matrixSymplecticGroup g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : matrixSymplecticGroup g ℤ, ∃ B : matrixSymplecticGroup g ℤ, derivationInProof B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • derivationInProof A - derivationInProof B) * Y).trace = 0
def FiniteDimensionalStarCondition (τ : Pt g) : Prop := τ ∈ pNeEval g ∧ ∃ t : matrixSymplecticGroup g ℚ, SubringIsHomogeneousOneData t ∧
  ∀ A : matrixSymplecticGroup g ℚ, SubringIsHomogeneousOneData A → A * t = t * A → ofRealIdentity τ * toR A = toR A * ofRealIdentity τ

def CoreCondition (N : ℕ) (A B : matrixSymplecticGroup g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure SrcTgtCoreConditionToRData (σ : ℂ ≃+* ℂ) (τ τ' : Pt g) (u : ℕ → matrixSymplecticGroup g ℤ) : Prop where
  src : τ ∈ pNeEval g
  tgt : τ' ∈ pNeEval g
  zModIdentity : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    CoreCondition N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : idealMvPowerSeries_2 g → ℤ,
    σ (polynomialMvPolynomial τ fun i => (y i : ℚ) / N) = κ * polynomialMvPolynomial τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def SrcSubMembershipConstSrcData (u₁ lamSubmodule : ℕ → matrixSymplecticGroup g ℤ) (α β : matrixSymplecticGroup g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : matrixSymplecticGroup g ℤ), 0 < D ∧ derivationInProof A = (D : ℚ) • α ∧ derivationInProof B = (D : ℚ) • β ∧
    ∀ N, 0 < N → CoreCondition N (lamSubmodule N * A) (B * u₁ N)
def SupportMonomialCondition (u : ℕ → matrixSymplecticGroup g ℤ) (U U' : Set (matrixSymplecticGroup g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ U → ∃ B : matrixSymplecticGroup g ℤ, derivationInProof B ∈ U' ∧ CoreCondition N (u N * A) (B * u N)

def OpensDifferentiableAtToMulData {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def MvPolynomialMetricCondition {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def existsNeZeroInjective {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def MetricBallCondition (τ : ℂ → Pt g) : Prop :=
  OpensDifferentiableAtToMulData (existsNeZeroInjective τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ pNeEval g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def eNNRealIdentity {R : Type} [CommRing R] (v : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) : matrixSymplecticGroup g R :=
  Matrix.of fun i j => ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, v (i, j) q * Y q.1 q.2
def matrixInProof_36 (τ : Pt g) : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ := fromCols (1 : Pt g) (-τ)
def matrixInProof_37 (τ : Pt g) : Matrix (idealMvPowerSeries_2 g) (Fin g) ℂ := fromRows τ (1 : Pt g)
def DifferentiableOnIccCondition (v : DerivationConstLinOrdCases g ℂ) (τ : Pt g) : Prop := ∀ Y : matrixSymplecticGroup g ℂ,
  (matrixInProof_36 τ * Y * matrixInProof_37 τ = 0 → matrixInProof_36 τ * eNNRealIdentity v Y * matrixInProof_37 τ = 0) ∧
  (matrixInProof_36 τ * Y = 0 ∧ Y * matrixInProof_37 τ = 0 → matrixInProof_36 τ * eNNRealIdentity v Y = 0 ∧ eNNRealIdentity v Y * matrixInProof_37 τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (toLexInProof g M))) : Prop where
  differentiableAtGtTop : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => spanBound M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ pNeEval g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : submoduleAddSubmonoid g, ∃ (π : toLexInProof g M ≃ toLexInProof g M) (ζ : toLexInProof g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ pNeEval g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, spanBound M (arithmeticActionImpl γ.1 τ) (π i) = s * ζ i * spanBound M τ i
  aevalIdentity_3 : ∀ τ ∈ pNeEval g, ∃ T ∈ 𝒯, ∏ i ∈ T, spanBound M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, MatrixIsSymmHermiteHermiteData c τ → (∃ i, δ ≤ ‖spanBound M τ i‖) ∧ (∀ i, ‖spanBound M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, spanBound M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : toLexInProof g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (toLexInProof g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ pNeEval g, eval (spanBound M τ) P = 0) → eval x P = 0) → ∃ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) x
  sep : ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M τ') → ∃ γ ∈ adjoinLeSubmodule g M, τ' = arithmeticActionImpl γ.1 τ
  idealIdentity_2 : ∀ γ ∈ adjoinLeSubmodule g M, CoreCondition (2 * M) γ.1 1 ∨ CoreCondition (2 * M) γ.1 (-1)
  imm : ∀ τ ∈ pNeEval g, ∀ (Δ : Pt g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => spanBound M (τ + t • Δ) i) 0 = s * spanBound M τ i) → Δ = 0
def SubringBaseCondition : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def SubmoduleIsHomogeneousCondition : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)
def IdealMvPolynomialCondition_4 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def SequenceOfBlowupsCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (τ : ℂ → Pt g) (c₀ : toLexInProof g M), MetricBallCondition τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, spanBound M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ submoduleSubmodule 𝔩 (τ 0)) ∧
    ∀ a b, MvPolynomialMetricCondition a (existsNeZeroInjective τ) → MvPolynomialMetricCondition b (fun t => matrixIdentity_3 M c₀ (τ t)) → minpolyIdentity 𝔩 (τ 0) + 1 ≤ a + b
def TorCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ W : Set (Pt g), ClosedCondition (univSubgroup M) W →
  ∃ (B : Set (Pt g)) (h : Pt g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ univSubgroup M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) B) ∧
    (∀ M', ∀ f ∈ univSubgroup M', ∀ f' ∈ univSubgroup M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, valuationPrimes 𝔩 τ ∧ B ⊆ submoduleSubmodule 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → submoduleAddSubmonoid g),
      (∀ i, γ i ∈ adjoinLeSubmodule g M ∧ ∀ τ ∈ B, arithmeticActionImpl (γ i).1 τ ∈ B) ∧ ∀ Y : matrixSymplecticGroup g ℚ, SubringIsHomogeneousOneData Y →
        A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y)
def IsAlgClosedIdealCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (V : Set (Pt g)) (c ε : ℝ), ClosedImpl (univSubgroup M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → DerivationConstLinOrdCases g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ MatrixIsSymmHermiteHermiteData c p ∧ DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ),
      MetricBallCondition τ ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ DifferentiableOnIccCondition (w t) (τ t)
def LieMinpolyIdentityCondition_2 (F : Subfield ℂ) (M : ℕ) (V : Set (Pt g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, IntermediateFieldFiniteDimensional F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), IntegralIdentityLogCondition 𝔥 τ ∧ minpolyIdentity 𝔥 τ = sd τ ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ N ≤ c * d ^ κ
def ToRCondition : Prop := ∀ g, PrimesPminLogPminData fun M => LieMinpolyIdentityCondition_2 ⊥ M (pNeEval g)

def FromBlocksUCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ pNeEval g, ∃ τ' u, SrcTgtCoreConditionToRData σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def USymplecticGroupCondition : Prop := ∀ g σ (τ τ' τ'' : Pt g) u u'' (α : matrixSymplecticGroup g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  SrcTgtCoreConditionToRData σ τ τ' u → SrcTgtCoreConditionToRData σ (castToBlocks α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, SrcSubMembershipConstSrcData u u'' α β ∧ τ'' = castToBlocks β τ'
def CoreConditionToRCondition : Prop := ∀ g σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u →
  (∃ u', SrcTgtCoreConditionToRData σ.symm τ' τ u' ∧ ∀ N, 0 < N → CoreCondition N (u' N * u N) 1) ∧
  ∀ φ : matrixSymplecticGroup g ℚ, ofRealIdentity τ * toR φ = toR φ * ofRealIdentity τ → ∃ φ', SrcSubMembershipConstSrcData u u φ φ' ∧ ofRealIdentity τ' * toR φ' = toR φ' * ofRealIdentity τ'
def CoreConditionRingEquivCondition : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : Pt g) u u', SrcTgtCoreConditionToRData σ τ τ' u → SrcTgtCoreConditionToRData σ' τ' τ'' u' →
    SrcTgtCoreConditionToRData (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : submoduleAddSubmonoid g, ∀ τ ∈ pNeEval g, CoreCondition 4 γ.1 1 ∨ CoreCondition 4 γ.1 (-1) → SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) τ (arithmeticActionImpl γ.1 τ) fun _ => γ.1
def CharZeroFamCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (𝔩 : Lie g) τ, SubSubmoduleCondition 𝔩 τ →
  ClosedCondition (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) ∧ dim (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) = minpolyIdentity 𝔩 τ
def LieValuationPrimesCondition_2 : Prop := ∀ g σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, valuationPrimes 𝔩 τ → ∃ lieInProof_138 : Lie g, valuationPrimes lieInProof_138 τ' ∧ SupportMonomialCondition u 𝔩 lieInProof_138 ∧
    Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 ∧ minpolyIdentity lieInProof_138 τ' = minpolyIdentity 𝔩 τ ∧ (𝔩 ≤ subDep τ → lieInProof_138 ≤ subDep τ') ∧
    ∀ τ₁ ∈ submoduleSubmodule 𝔩 τ, ∃ τ₁' ∈ submoduleSubmodule lieInProof_138 τ', ∃ u₁, SrcTgtCoreConditionToRData σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : submoduleAddSubmonoid g,
      CoreCondition 4 γ.1 1 ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule lieInProof_138 τ' = submoduleSubmodule lieInProof_138 τ' ∧ CoreCondition N (u₁ N) (γ.1 * u N)
def LieDerivationCondition : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔩 τ →
  MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N → ∃ v : DerivationConstLinOrdCases g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0
def UnivSubgroupCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ClosedConditionArithmeticAction (univSubgroup M) (adjoinLeSubmodule g M) ∧ ClosedConditionCondition_2 (univSubgroup M) (adjoinLeSubmodule g M)

end SiegelModularVarieties
