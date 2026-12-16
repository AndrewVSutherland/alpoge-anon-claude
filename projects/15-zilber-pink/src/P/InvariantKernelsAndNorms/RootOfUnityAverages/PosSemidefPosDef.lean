import P.InvariantKernelsAndNorms.RootOfUnityAverages.Matrix
import P.InvariantKernelsAndNorms.RootOfUnityAverages.IsUnitDetOfRightInverseMulVecMulVec
import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_47
open Matrix Complex MeasureTheory Metric PureShimura PureShimura.InvariantKernel
open W (idealEqLog matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData subgroupRingAut subgroupInProof_4 idealMvPolynomial_8 IsStarProjectionCondition PrimeMatrixCondition matrixInProof_7 TrdegOverCondition_2 existsFderivContDiff)
open AutomorphicForms (cardEqT)
open FixedLocusForms (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def ArithmeticSubmoduleMatrixCarrier (c : ℕ) (D : Dt) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
  1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c ∧ (∀ v, instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ c * instValuationSubringMax D y v) ∧
  (∀ T : ℝ, (∀ v, instValuationSubringMax D x v ≤ T * instValuationSubringMax D y v) → 0 ≤ T → derivLogDeriv D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (derivLogDeriv D y x) ∧ instValuationSubringMax D y y ≤ c ∧
  ∀ v w, instValuationSubringMax D y (ad D.L ℝ v *ᵥ w) ≤ instValuationSubringMax D y v * instValuationSubringMax D y w ∧ (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w) ^ 2 ≤ instValuationSubringMax D y v * instValuationSubringMax D y w
def MatrixConditionCondition (c : ℕ) (D : Dt) : Prop := ∀ t y, IsAlgebraicInlIdentityCondition D t y → ∃ d ≤ existsFderivContDiff D, (t = 1 → d = existsFderivContDiff D) ∧ ∃ β χ, HasDerivAtCondition c D t y (d := d) β χ
theorem ackBoundEqSum : PrimrecPrimrecRelCondition_2 = MatrixCondition_15 ArithmeticSubmoduleMatrixCarrier := rfl
theorem matrixConditionIdentity_2 : ValuationSubringOverCondition_3 = MatrixCondition_15 MatrixConditionCondition := rfl
def SubfieldExplicitInequalities (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : Dt, D.n ≤ n → ArithmeticSubmoduleMatrixCarrier c D ∧ MatrixConditionCondition c' D
def setoidSmul : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → SubfieldExplicitInequalities R n
def SubmoduleCardCondition_2 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def submoduleInProof_28 {n : ℕ} (Q A : FlipCondition n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def SubmoduleFiniteDimensionalCondition : Prop := ∀ n (Q : FlipCondition n ℝ) (K : Set (FlipCondition n ℝ)) (ρ ε : ℝ) (v : FlipCondition n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, submoduleInProof_28 Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, submoduleInProof_28 Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def FinrankSubringCondition : Prop := ∀ (D : Dt) ν (R : ℕ), SubgroupCondition_3 D ν → SubfieldExplicitInequalities R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : submoduleInProof_4 D.n => cardEqT D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * derivLogDeriv D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def matrixInProof_19 {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : FlipCondition n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def ComputableTrdegCondition : Prop := ∀ (D : Dt) y (t : Fin 2 → FlipCondition D.n ℝ) (η : ℝ) (R c : ℕ), SubfieldExplicitInequalities R D.n → (∀ i, IsAlgebraicInlIdentityCondition D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → matrixInProof_19 R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → FixedLocusForms.Std.matrixInProof_34 c η D y t
def TrdegGeneralTypeCondition_2 : Prop := AutomorphicForms.BasisAevalIdentityCondition → MonodromyFramework.BasisDifferentiableCondition → FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → SubmoduleAlgCondition → SubmoduleCardCondition_2 → SubmoduleFiniteDimensionalCondition → FinrankSubringCondition → ComputableTrdegCondition
def ContainsSpecialLinearDenCondition : Prop := ∀ n R (T : FlipCondition n ℚ), ContainsSpecialLinearImpl R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → matrixInProof_19 (A 1 R) T
def IsAlgClosedSubmoduleCondition : Prop := ∀ D₀ D ι N Y R (s : FlipCondition _ ℚ) (T : FlipCondition _ ℚ), PrimeMatrixCondition D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ TrdegOverCondition_2 D, ω * T = T * ω) → matrixInProof_19 R s →
  matrixInProof_19 R (matrixInProof_6 T)

section
variable (b : ℝ) (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (t P : FlipCondition D.n ℝ)
def idealAddSubmonoid : Prop := ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ instValuationSubringMax D y v ≤ 1 ∧ ∃ x ∈ W, instValuationSubringMax D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * instValuationSubringMax D y (ad D.L ℝ v *ᵥ x - z)
def idealMvPolynomial_6 : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def submoduleInProof_25 (R : ℕ) (D : Dt) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def SubmonoidClosureCondition (F : ℕ → ℕ) : Prop := ∀ (D : Dt) y t P R, ContainsSpecialLinearImpl R → submoduleInProof_25 R D → MvPolynomialMatrixCondition ℝ R y → MvPolynomialMatrixCondition ℝ R t → y ∈ D.X → idealMvPolynomial_6 D P →
  (∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', idealMvPolynomial_6 D P' ∧ idealAddSubmonoid (F R) D y t P'
def IsAlgClosedMvPolynomialCondition_3 : Prop := ∀ D₀ D ι N Y b y (s : FlipCondition _ ℚ) (t : FlipCondition _ ℚ) P, IsStarProjectionCondition D₀ → IsStarProjectionCondition D → PrimeMatrixCondition D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ TrdegOverCondition_2 D₀, ω * s = s * ω) → (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) → idealMvPolynomial_6 D₀ P → idealAddSubmonoid b D₀ y (matrixInProof_6 s) P →
    ∃ P', idealMvPolynomial_6 D P' ∧ idealAddSubmonoid b D (aevalIff_2 ι y) (matrixInProof_6 t) P'
def MatrixPosDefCondition_12 : Prop := ∀ n j (Q S : FlipCondition n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : MatrixMvPolynomialCondition j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * valuationLtOne Q B ^ 2 ≤ valuationLtOne (Q * S) B * valuationLtOne (Q * S⁻¹) B
def MapsToBallCondition : Prop := ∀ (D : Dt) (t P : FlipCondition D.n ℝ) (R c : ℕ) d β χ, SubfieldExplicitInequalities R D.n → IsAlgebraicInlIdentityCondition D t D.y₀ → idealMvPolynomial_6 D P → idealAddSubmonoid R D D.y₀ t P → c ≤ R → d ≤ R →
  HasDerivAtCondition c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * isKillingDistinct D.L ℝ * B = 0 → (∃ A : FlipCondition j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, valuationLtOne (D.summableGtExp (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * valuationLtOne (D.summableGtExp D.y₀) B ^ (-s : ℝ)
def IsFieldAdjoinCondition_2 : Prop := BallSubmoduleSubmoduleCondition → MatrixPosDefCondition_12 → MapsToBallCondition
def AbsNatAbsMaxNoIndexClass (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : FlipCondition n ℝ, Q.PosDef → ∃ (P : memPts n) (χ : Fin n → ℝ), Monotone χ ∧
  SiegelModularVarieties.submoduleInProof_3 c⁻¹ ((SiegelModularVarieties.matrixInProof_33 P.1)ᵀ * Q * SiegelModularVarieties.matrixInProof_33 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * lamBinEntropy Q j ∧
    lamBinEntropy Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : FlipCondition n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → lamBinEntropy Q' j ≤ T ^ j * lamBinEntropy Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        lamBinEntropy Q' j = valuationLtOne Q' ((SiegelModularVarieties.matrixInProof_33 P.1).submatrix id (Fin.castLE h)))
def ElimZeroCondition (c : ℕ) (D : Dt) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (TrdegOverCondition_2 D)) ∧ ∃ S : Set (FlipCondition D.n ℤ),
  (Submodule.span ℚ (SubgroupZModCondition.isAlgebraicIff '' S) : Set (FlipCondition D.n ℚ)) = TrdegOverCondition_2 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    instValuationSubringMax D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * instValuationSubringMax D y v
theorem detEq_2 : IdealInrInlCondition = ∀ n, ∃ c, AbsNatAbsMaxNoIndexClass c n := rfl
theorem detEq : IsFieldAdjoinCondition = ValuationSubringIsTranscendenc ElimZeroCondition := rfl
def PolynomialEvalCondition : Prop := ∀ (D : Dt) y (l P : FlipCondition D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, SubfieldExplicitInequalities R D.n → m ≤ R → AbsNatAbsMaxNoIndexClass m D.n → c' ≤ R → ElimZeroCondition c' D Y →
  IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ Y → IsAlgebraicInlIdentityCondition D l y → idealMvPolynomial_6 D P → idealAddSubmonoid R D y l P → X 4 R ≤ c → 0 < k → D.OpensDifferentiableAtToMulData f →
  (∀ x ∈ subgroupRingAut D l, idealEqLog D k f x ≤ 1) → ∀ x ∈ subgroupRingAut D l, SecNilIsNilpotentSecData D Z x →
    ∃ x' ∈ subgroupRingAut D l, SecNilIsNilpotentSecData D ((Y + 2) ^ c) x' ∧ idealEqLog D k f x ≤ (Y + Z + 2) ^ (c * k) * idealEqLog D k f x'
def NhdsCondition : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → IdealInrInlCondition → MapsToBallCondition → PolynomialEvalCondition
def FlipConditionCondition_4 : Prop := ∀ (D : Dt) b y t l P α, N.IsUnitCondition D α → l * α = α * t → idealMvPolynomial_6 D P → idealAddSubmonoid b D y t P →
  idealMvPolynomial_6 D (α * P * α⁻¹) ∧ idealAddSubmonoid b D (α *ᵥ y) l (α * P * α⁻¹)
def SubgroupRingAutCondition : Prop := ∀ (D : Dt) y (g g' : FlipCondition D.n ℝ), y ∈ D.X → N.IsUnitCondition D g → gᵀ * D.summableGtExp y = D.summableGtExp y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.summableGtExp y *ᵥ g *ᵥ v) → g ∈ subgroupInProof_4 D
def ValuationSubringPolynomialCondition (F : ℕ → ℕ) : Prop := ∀ (D : Dt) m (ρ : Fin D.n → FlipCondition m ℚ) ψ a y z t e R, ContainsSpecialLinearImpl R → submoduleInProof_25 R D → m ≤ R → MvPolynomialMatrixCondition ℝ R y →
  MvPolynomialMatrixCondition ℝ R (fun i => matrixInProof_6 (ρ i), matrixInProof_6 ψ, matrixInProof_6 a, fun i => matrixInProof_6 (t i), fun i => matrixInProof_6 (e i)) → CardSubMembershipCondition ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {matrixInProof_6 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → FlipCondition m ℝ), (∀ i, g i ∈ subgroupInProof_4 D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * instValuationSubringMax D y ((g i * matrixInProof_6 (t i) * (g i)⁻¹ - matrixInProof_6 (t i)) *ᵥ u) ≤ instValuationSubringMax D y u) →
    (A 0 * matrixInProof_6 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * matrixInProof_6 (e 1) * (A 1)⁻¹ * (A 0 * matrixInProof_6 (e 0) * (A 0)⁻¹ * p)).rank + 2

end PureShimuraBounds.submoduleInProof_47
