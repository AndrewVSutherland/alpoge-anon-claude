import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleFieldHscalarCondition
import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GroundNumberFieldCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura PureShimura.Dt Matrix Complex Metric
open AutomorphicForms (StarCastGtCondition cardEqT)
open H (castSubsemiringDep valuationStrictBound SubalgebraEndFilterRelData)
open MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
def ContainsSpecialLinearPosDefCondition : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → ∀ Q : FlipCondition n ℝ, Q.PosDef → ∃ (P : memPts n) (χ : Fin n → ℝ), submoduleInProof_3 (1 / A 1 R) ((matrixInProof_33 P.1)ᵀ * Q * matrixInProof_33 P.1) χ
def aevalIdentityEqArithmeticAction : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → matrixInProof_33 Z = P' * B * P → submoduleInProof_3 (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def ContainsSpecialLinearCondition_21 : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), ContainsSpecialLinearImpl R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : Dt) (R b : ℕ)
def Bl : Set (MatrixMvPolynomialCondition D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def natDegreeNeEval_2 {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def TrdegGeneralTypeCondition (α : FlipCondition D.n ℚ) : Prop := D.subsemiringDep D α ∧ subalgebraInProof_3 b α
def ElimCardPtsCondition : Prop := elimCard b (· ∈ pts D.L) ∧ elimCard b (· ∈ D.X) ∧ elimCard b (StarCastGtCondition D) ∧ (elimCard b fun p : MatrixMvPolynomialCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => D.subringInProof_7 p.1 p.2.1 p.2.2) ∧
  (elimCard b fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (elimCard b fun p : FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.castGt p.1 p.2.1) ∧ elimCard b fun p : MatrixMvPolynomialCondition D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = cardEqT D p.1
def PtsNcardCondition : Prop := {z ∈ pts D.L | N.polynomialMvPolynomial D z = N.polynomialMvPolynomial D D.y₀}.ncard ≤ b
def MemPtsSubMembershipCondition_3 : Prop := (∀ y ∈ D.X, ∃ P, D.KillingFormToSubmoduleCondition P (1 / b) y) ∧ D.KillingFormToSubmoduleCondition 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.KillingFormToSubmoduleCondition P (1 / R) y → D.KillingFormToSubmoduleCondition P' (1 / R) y → subringMvPolynomial b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : memPts D.n → Fin b,
    ∀ P P' y y', D.KillingFormToSubmoduleCondition P (1 / R) y → D.KillingFormToSubmoduleCondition P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.subMembership M
def BallCondition_3 : Prop := (∀ y ∈ D.X, ‖y‖ * cardEqT D y ≤ b ∧ 1 ≤ natDegreeNeEval_2 b y * cardEqT D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, StarCastGtCondition D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def ComapIdentityCondition : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.summableGtExp y *ᵥ x)) ∧ (∀ i j, |D.summableGtExp y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.IsUnitCondition D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : MatrixMvPolynomialCondition D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ comapIdentity x‖
def HasDerivAtCondition (c : MatrixIsOpenConvexIsConnectedData D) : Prop := MvPolynomialMatrixCondition ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (natDegreeNeEval_2 b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ natDegreeNeEval_2 b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ natDegreeNeEval_2 b y * ‖x - y‖
def SubMembershipSummableCondition : Prop := (∃ c, HasDerivAtCondition D b c) ∧ ∀ c : MatrixIsOpenConvexIsConnectedData D, MvPolynomialMatrixCondition ℂ R c.B → HasDerivAtCondition D b c
def SubMembershipSummableCondition_2 : Prop := ∃ e ≤ b, ∃ u : D.subMembership 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.subMembership 3, cardEqT D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def MapsToBallCondition_2 : Prop := ∀ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def CardIsUnitCondition : Prop := ∃ 𝒮 : Finset (FlipCondition D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : FlipCondition D.n (PadicFrobenius.expAevalIdentity p)), p.Prime →
  Lie.IsUnitCondition D.L a → PadicFrobenius.IsUnitMvPolynomialCondition N a → ∃ P ∈ 𝒮, ∃ d α, matrixInProof_3.DenEqvCondition D D d α ∧ PadicFrobenius.IsUnitMvPolynomialCondition 1 (a⁻¹ * PadicFrobenius.matrixInProof_10 p (α * P))
def SubDepCondition : Prop := ∃ z ∈ Bl D b, MvPolynomialMatrixCondition ℝ b z ∧ D.aevalEqPolynomial (D.subDep z) = ⊥
def SubalgebraCondition_10 : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ Bl D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, TrdegGeneralTypeCondition D ((b * Q) ^ b) α ∧ ‖y - valuationStrictBound D α x‖ ≤ 1 / Q
variable {D}
structure CsImpl (a : D.IsCompactIndLinearIndependentYData) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = Bl D ρ
  grImpl : ∃ π : Fin 5 → FlipCondition D.n ℚ, (∀ i, subalgebraInProof_3 b (π i)) ∧ (∀ j, π 4 *ᵥ zeroLocusGt (a.N j) = zeroLocusGt (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.subsemiringDep D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure addSubgroupLam (a : D.IsCompactIndLinearIndependentYData) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.subringInProof_7 (a.subringExt z) x y ∧ ‖y‖ ≤ natDegreeNeEval_2 b z ∧
    ‖D.castGt (D.e2 (a.subringExt z)) x‖ ≤ natDegreeNeEval_2 b z ∧ 1 ≤ natDegreeNeEval_2 b z * ‖D.castGt (D.e2 (a.subringExt z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.subringInProof_7 (a.subringExt fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set → ‖arithmeticAction γ y‖ ≤ b * (1 + ‖y‖)
  isMaximalIffAlgebraMap : ∃ α, TrdegGeneralTypeCondition D b α ∧ ∀ y ∈ a.set, ‖valuationStrictBound D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, IsAlgebraicSubringCondition R (ν j)) → ∃ α, TrdegGeneralTypeCondition D b α ∧ ∀ z x y, D.subringInProof_7 (a.subringExt z) x y → D.subringInProof_7 (a.subringExt fun j => z j + ν j) x (valuationStrictBound D α y)
variable (D)
def ArithmeticActionSubMembership : Prop := ∀ y, mvPowerSeries D R y → ∃ a : D.IsCompactIndLinearIndependentYData, CsImpl b a ∧ y ∈ a.set
def ArithmeticActionSubMembership_2 : Prop := ∀ y, mvPowerSeries D R y → ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖arithmeticAction γ y‖)
def SubMembershipArithmeticAction_12 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ a : D.IsCompactIndLinearIndependentYData, CsImpl b a ∧ arithmeticAction γ y ∈ a.set
def SubringCondition_24 : Prop := ∀ a : D.IsCompactIndLinearIndependentYData, CsImpl R a → addSubgroupLam R b a
def SubringCondition_15 : Prop := ∀ k f (s : ℝ), D.subringInProof_4 3 k f → (∀ y ∈ Bl D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * natDegreeNeEval_2 b y ^ (k + 1)
def SubringCondition_16 : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.subringInProof_4 3 k f → ∀ x ∈ Bl D R,
  (∀ α, TrdegGeneralTypeCondition D b α → ‖valuationStrictBound D α x - x‖ ≤ 1 / R → ‖f (valuationStrictBound D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * natDegreeNeEval_2 b y
def SubringSubringExtCondition_2 : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.IsCompactIndLinearIndependentYData), CsImpl R a → D.subringInProof_4 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * natDegreeNeEval_2 R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.subringInProof_7 (a.subringExt fun j => I * t j) x y →
    ∃ α, TrdegGeneralTypeCondition D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (valuationStrictBound D α y)‖
variable {D} (C : D.BaseBaseIsAlgebraicYData)
abbrev mvPolynomialInProof_20 : MatrixMvPolynomialCondition D.n ℝ → ℝ := castSubsemiringDep D (C.θ 3) (C.𝒯 3)
def MvPolynomialIsHomogeneousCondition_77 : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ Bl D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ Bl D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def MvPolynomialCondition_36 : Prop := ∀ α, TrdegGeneralTypeCondition D R α → ∀ k ≤ R, GaloisActionOnPoints.BsImpl 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (valuationStrictBound D α y)‖ ^ 2 * cardEqT D (valuationStrictBound D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k)
def MvPolynomialSubMembershipCondition : Prop := ∀ α, TrdegGeneralTypeCondition D R α → ∀ y ∈ D.X, (mvPolynomialInProof_20 C (valuationStrictBound D α y) / b) ^ b ≤ mvPolynomialInProof_20 C y
def SubMembershipArithmeticAction_6 : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ natDegreeNeEval_2 b y ∧ 1 ≤ natDegreeNeEval_2 b y * ‖C.θ 3 y‖
def SubMembershipArithmeticAction_8 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ a : D.IsCompactIndLinearIndependentYData, CsImpl b a ∧ arithmeticAction γ y ∈ a.set ∧ mvPolynomialInProof_20 C y ≤ b * Real.exp (-(‖arithmeticAction γ y‖ / b))
def ExpMvPolynomialCondition_2 : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ mvPolynomialInProof_20 C y
def MvPolynomialFderivCondition : Prop := ∀ c : MatrixIsOpenConvexIsConnectedData D, MvPolynomialMatrixCondition ℂ R c.B → ∀ x ∈ Bl D R, ∀ t i₀, StarCastGtCondition D t → (∀ i, ‖SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (mvPolynomialInProof_20 C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def ExpMvPolynomialCondition : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ mvPolynomialInProof_20 C y → ∃ γ ∈ D.subMembership 3, ‖arithmeticAction γ y‖ ≤ b * (1 + Y)
def SubringSubMembershipCondition_3 : Prop := ∀ k, (∀ i, D.subringInProof_4 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3,
  mvPolynomialInProof_20 C y * ((1 + ‖arithmeticAction γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k)) ^ R ≤ b
def MvPolynomialCondition_30 : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, SubalgebraEndFilterRelData D q α ∧ mvPolynomialInProof_20 C y ≤ b * mvPolynomialInProof_20 C (valuationStrictBound D α y) ^ m
def MvPolynomialAnalyticOnNhdCondition_3 : Prop := ∀ c : MatrixIsOpenConvexIsConnectedData D, MvPolynomialMatrixCondition ℂ R c.B → ∀ x ∈ Bl D R, ∀ t r, StarCastGtCondition D t → r = (mvPolynomialInProof_20 C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def ValuationSubringIsTranscendenc (P : Dt → ℕ → ℕ → Prop) : Prop := ∀ D R b, mvPowerSeries_3 D R → F R ≤ b → P D R b
def FinrankConditionDimCondition (P : ∀ {D : Dt}, ℕ → ℕ → D.BaseBaseIsAlgebraicYData → Prop) : Prop := ValuationSubringIsTranscendenc F fun D R b => P R b (S.C D)
def IntermediateFieldCountableCondition := ValuationSubringIsTranscendenc F fun D _ => ElimCardPtsCondition D
def NumberFieldDifferentiableOnCondition := ValuationSubringIsTranscendenc F fun D _ => PtsNcardCondition D
def LieSubgroupCondition := ValuationSubringIsTranscendenc F MemPtsSubMembershipCondition_3
def MatrixIsHomogeneousCondition_2 := ValuationSubringIsTranscendenc F fun D _ => ComapIdentityCondition D
def sublatticeSub_2 := ValuationSubringIsTranscendenc F fun D R b => FlipConditionCondition D R b
def supportMonomial_19 := ValuationSubringIsTranscendenc F ArithmeticActionSubMembership
def supportMonomialSubalgebraCondition_3 := ValuationSubringIsTranscendenc F ArithmeticActionSubMembership_2
def BasisAevalIdentityCondition := ValuationSubringIsTranscendenc F fun D _ => BallCondition_3 D
def BasisDifferentiableCondition := ValuationSubringIsTranscendenc F SubMembershipSummableCondition
def supportMonomialSubalgebraCondition_2 := ValuationSubringIsTranscendenc F fun D _ => SubMembershipSummableCondition_2 D
def supportMonomialSubalgebraCondition := ValuationSubringIsTranscendenc F fun D _ => MapsToBallCondition_2 D
def supportMonomialSubalgebraCondition_4 := ValuationSubringIsTranscendenc F fun D _ => CardIsUnitCondition D
def FiniteDimensionalStarCondition := ValuationSubringIsTranscendenc F fun D _ => SubDepCondition D
def supportMonomial := ValuationSubringIsTranscendenc F SubalgebraCondition_10
def subringConditionYPairCondition_2 := ValuationSubringIsTranscendenc F fun D _ => SubMembershipArithmeticAction_12 D
def subringConditionYPairCondition := ValuationSubringIsTranscendenc F SubringCondition_24
def ForAllDataMatrixCondition_2 := ValuationSubringIsTranscendenc F fun D _ => SubringCondition_15 D
def EvalExpCondition := ValuationSubringIsTranscendenc F SubringCondition_16
def ContainsSpecialLinearCardCondition_2 := ValuationSubringIsTranscendenc F SubringSubringExtCondition_2
def IntermediateFieldGeneralType := FinrankConditionDimCondition F S MvPolynomialIsHomogeneousCondition_77
def YPairCondition := FinrankConditionDimCondition F S MvPolynomialCondition_36
def supportMonomial_2 := FinrankConditionDimCondition F S MvPolynomialSubMembershipCondition
def ForAllDataFrameCondition := FinrankConditionDimCondition F S fun _ => SubMembershipArithmeticAction_6
def LieFinrankCondition := FinrankConditionDimCondition F S fun _ => SubMembershipArithmeticAction_8
def IntermediateFieldFiniteDimensional_2 := FinrankConditionDimCondition F S fun _ => ExpMvPolynomialCondition_2
def CharZeroMvPolynomialCondition_3 := FinrankConditionDimCondition F S MvPolynomialFderivCondition
def ExpSpanBoundCondition := FinrankConditionDimCondition F S fun _ => ExpMvPolynomialCondition
def ballInProof_2 := FinrankConditionDimCondition F S SubringSubMembershipCondition_3
def TotalDegreeIdealCondition := FinrankConditionDimCondition F S MvPolynomialCondition_30
def ballInProof_4 := FinrankConditionDimCondition F S MvPolynomialAnalyticOnNhdCondition_3
theorem ValuationSubringIsTranscendenc.up {F F' P} (h : ValuationSubringIsTranscendenc F P) (l : ∀ R, F R ≤ F' R) : ValuationSubringIsTranscendenc F' P := fun D R b s k => h D R b s ((l R).trans k)

end PureShimuraBounds.SiegelSetBounds
