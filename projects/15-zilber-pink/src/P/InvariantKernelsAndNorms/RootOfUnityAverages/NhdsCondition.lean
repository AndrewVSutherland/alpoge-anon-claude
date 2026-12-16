import P.PureShimuraVarieties.LieLattices.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Metric

section
variable (D : Dt)
def derivLogDeriv (y x : MatrixMvPolynomialCondition D.n ℝ) : ℝ := instValuationSubringMax D y (x - y)
def matrixZMod (x y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := cardEqT D x * cardEqT D y / ‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ 2
def comapIffValuation (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := f x * D.castGt (kroneckerMapEqTrace D y) x ^ k / √(cardEqT D y ^ k)
def mvPolynomialInProof_22 (g : FlipCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := D.castGt (g.map ofReal) x
def IsAlgebraicInlIdentityCondition (t : FlipCondition D.n ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := StarCastGtCondition D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def DifferentiableOnMatrixCondition_2 (y : MatrixMvPolynomialCondition D.n ℝ) (A : Set (MatrixMvPolynomialCondition D.n ℝ)) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def MatrixCondition_15 (P : ℕ → Dt → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : Dt, D.n ≤ n → P c D

def FlipClosedCondition : Prop := ∀ (D₁ D : Dt) g, idealMvPolynomial_8 D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, instValuationSubringMax D (g *ᵥ y) (g *ᵥ v) = instValuationSubringMax D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.OpensDifferentiableAtToMulData f ↔ D₁.OpensDifferentiableAtToMulData fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.castGtDet, (fun x => (j x)⁻¹) ∈ D₁.castGtDet ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * cardEqT D (g *ᵥ x) = cardEqT D₁ x ∧ ∀ y ∈ D₁.X,
    D.castGt (kroneckerMapEqTrace D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.castGt (kroneckerMapEqTrace D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (StarCastGtCondition D h ↔ StarCastGtCondition D₁ h₁) ∧
      (h ∈ subgroupInProof_4 D ↔ h₁ ∈ subgroupInProof_4 D₁) ∧ (StarCastGtCondition D h → ∀ x ∈ D₁.X, mvPolynomialInProof_22 D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * mvPolynomialInProof_22 D₁ h₁ x)
def ModelClosedConditionCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, (∀ f, D.OpensDifferentiableAtToMulData f ↔ DifferentiableOnMatrixCondition_2 D y D.X f) ∧ D.castGt (kroneckerMapEqTrace D y) y = cardEqT D y ∧ (∀ x ∈ D.X,
  D.castGt (kroneckerMapEqTrace D y) x = star (D.castGt (kroneckerMapEqTrace D x) y) ∧ D.castGt (kroneckerMapEqTrace D y) x ≠ 0 ∧ derivLogDeriv D y x = derivLogDeriv D x y ∧ ∀ g, StarCastGtCondition D g →
    D.castGt (kroneckerMapEqTrace D (g *ᵥ y)) (g *ᵥ x) * mvPolynomialInProof_22 D g x * star (mvPolynomialInProof_22 D g y) = D.castGt (kroneckerMapEqTrace D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def IsHomogeneousAevalCondition : Prop := ∀ D : Dt, IsClosed (subgroupInProof_4 D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ subgroupInProof_4 D) ∧
  (∀ g ∈ subgroupInProof_4 D, StarCastGtCondition D g ∧ g⁻¹ ∈ subgroupInProof_4 D ∧ ∀ h ∈ subgroupInProof_4 D, g * h ∈ subgroupInProof_4 D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.IsUnitCondition D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ subgroupInProof_4 D | derivLogDeriv D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ subgroupInProof_4 D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, StarCastGtCondition D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, IsAlgebraicInlIdentityCondition D t y → ∀ O ∈ nhds (1 : FlipCondition D.n ℝ), ∀ᶠ l in nhds t, N.IsUnitCondition D l → l * l = 1 → ∃ u ∈ subgroupInProof_4 D ∩ O, l * u = u * t
def PrimrecPrimrecRelCondition_2 : Prop := MatrixCondition_15 fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
  1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c ∧ (∀ v, instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ c * instValuationSubringMax D y v) ∧
  (∀ T : ℝ, (∀ v, instValuationSubringMax D x v ≤ T * instValuationSubringMax D y v) → 0 ≤ T → derivLogDeriv D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (derivLogDeriv D y x) ∧ instValuationSubringMax D y y ≤ c ∧
  ∀ v w, instValuationSubringMax D y (ad D.L ℝ v *ᵥ w) ≤ instValuationSubringMax D y v * instValuationSubringMax D y w ∧ (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w) ^ 2 ≤ instValuationSubringMax D y v * instValuationSubringMax D y w
structure HasDerivAtCondition (c : ℕ) (D : Dt) (t : FlipCondition D.n ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] MatrixMvPolynomialCondition D.n ℂ)
    (χ : (Fin d → ℂ) → MatrixMvPolynomialCondition D.n ℝ) : Prop where
  mulMemLinearMap : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ subgroupRingAut D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * derivLogDeriv D (χ a) (χ b) ∧
    derivLogDeriv D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  gEqInl : χ 0 = y ∧ ∀ x ∈ subgroupRingAut D t, c * derivLogDeriv D y x < 1 → x ∈ χ '' ball 0 1
  topInProof : ∀ a ∈ ball 0 1, χ (-a) = N.polynomialMvPolynomial D y *ᵥ χ a
def ValuationSubringOverCondition_3 : Prop := MatrixCondition_15 fun c D => ∀ t y, IsAlgebraicInlIdentityCondition D t y → ∃ d ≤ existsFderivContDiff D, (t = 1 → d = existsFderivContDiff D) ∧ ∃ β χ, HasDerivAtCondition c D t y (d := d) β χ
def PosDefCardCondition : Prop := ∀ n (Q : FlipCondition n ℝ) (R : ℝ) (s : Finset (MatrixMvPolynomialCondition n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def MatrixConditionMatrixCondition_4 : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → AnalyticOnNhdSubringCondition
def matrixCondition_8 : Prop := MatrixCondition_15 fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (MatrixMvPolynomialCondition D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ derivLogDeriv D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivLogDeriv D y y') →
    ∑ y ∈ s, √(matrixZMod D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def MatrixConditionMemPtsCondition : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → PosDefCardCondition → matrixCondition_8
def MemPtsSubMembershipCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ (M Z : ℕ) y, SecNilIsNilpotentSecData D Z y → (∃ P : memPts D.n, ∀ i, instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.subMembership M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * derivLogDeriv D y (arithmeticAction γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + derivLogDeriv D y (arithmeticAction γ y)) ^ c
def MatrixConditionConeCondition : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → matrixCondition_8 → MemPtsSubMembershipCondition → ConeCondition

abbrev submoduleInProof_4 (n : ℕ) := Fin n → Fin n → ℝ
def SubgroupCondition_3 (D : Dt) (ν : Measure (submoduleInProof_4 D.n)) : Prop := ν (subgroupInProof_4 D)ᶜ = 0 ∧ (∀ h ∈ subgroupInProof_4 D, ν.map (fun g => (h * of g : FlipCondition D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | derivLogDeriv D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | derivLogDeriv D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def SubmoduleAlgCondition : Prop := IsHomogeneousAevalCondition → ∀ D, ∃ ν, SubgroupCondition_3 D ν
def FinrankSubringCondition : Prop := ∀ D ν, SubgroupCondition_3 D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : submoduleInProof_4 D.n => cardEqT D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * derivLogDeriv D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def BallDifferentiableOnCondition_2 : Prop := ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → PosDefCardCondition → FinrankSubringCondition
def SubmoduleCardCondition_2 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def artinLSeriesFilter (D : Dt) (t : Fin 2 → FlipCondition D.n ℝ) : Prop := (∀ i, IsAlgebraicInlIdentityCondition D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def NhdsSubgroupCondition : Prop := ∀ D t, artinLSeriesFilter D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → FlipCondition D.n ℝ), (∀ i, u i ∈ subgroupInProof_4 D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' subgroupRingAut D (t i)) ∧ derivLogDeriv D D.y₀ x ≤ C * ∑ i, derivLogDeriv D D.y₀ (u i *ᵥ D.y₀)
def SubringSubmoduleCondition_2 (D : Dt) (t : Fin 2 → FlipCondition D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → FlipCondition D.n ℝ) → (ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) → MatrixMvPolynomialCondition D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), IntermediateFieldLargePosCoeMkData D t Ω η (1 / k) s l K →
    (∀ a, D.OpensDifferentiableAtToMulData (f a) ∧ ∀ y ∈ subgroupRingAut D (l a), idealEqLog D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, submoduleResidueField D r x y → x ∈ Ω) → P l f y
def NhdsCondition_3 : Prop := ∀ D t η, artinLSeriesFilter D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, SubringSubmoduleCondition_2 D t η k (fun l f y => ∀ a b,
  ∀ x ∈ subgroupRingAut D (l a), ∀ x' ∈ subgroupRingAut D (l b), k ^ 2 * derivLogDeriv D y x ≤ C → k ^ 2 * derivLogDeriv D y x' ≤ C →
    ‖comapIffValuation D k (f a) y x - comapIffValuation D k (f b) y x'‖ ≤ ε) 0
def NhdsConditionCondition : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → NhdsSubgroupCondition → NhdsCondition_3
def CharZeroIsAlgClosedCondition_15 : Prop := ∀ D t η, artinLSeriesFilter D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, SubringSubmoduleCondition_2 D t η k (fun l f y => ∃ φ,
  DifferentiableOnMatrixCondition_2 D y {x ∈ D.X | k * derivLogDeriv D y x < R} φ ∧ ∀ x ∈ D.X, k * derivLogDeriv D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ subgroupRingAut D (l a) → ‖comapIffValuation D k (f a) y x - φ x‖ ≤ ε) 1
def SubmoduleMeasurableCondition : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → SubmoduleCardCondition_2 → NhdsCondition_3 → CharZeroIsAlgClosedCondition_15
def SubmoduleTransposeCondition : Prop := ∀ D : Dt, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : submoduleInProof_4 D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.OpensDifferentiableAtToMulData u ∧ ∀ h ∈ subgroupInProof_4 D, idealEqLog D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ subgroupInProof_4 D, Φ (h * g : FlipCondition D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = mvPolynomialInProof_22 D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      DifferentiableOnMatrixCondition_2 D D.y₀ {x ∈ D.X | k * derivLogDeriv D D.y₀ x < R} φ → (∀ g ∈ subgroupInProof_4 D, k * derivLogDeriv D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : FlipCondition D.n ℝ) * mvPolynomialInProof_22 D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / mvPolynomialInProof_22 D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def NhdsCondition_2 : Prop := ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → SubmoduleAlgCondition → FinrankSubringCondition → SubmoduleTransposeCondition
def UniformBoundsCondition_5 : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → CharZeroIsAlgClosedCondition_15 → SubmoduleTransposeCondition → SubmoduleIsSaturatedCondition

def valuationLtOne {n j : ℕ} (Q : FlipCondition n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def BallSubmoduleSubmoduleCondition : Prop := ∀ n j (Q S : FlipCondition n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  valuationLtOne Q B ^ 2 ≤ valuationLtOne (Q * S) B * valuationLtOne (Q * S⁻¹) B ∧ (valuationLtOne (Q * S) B * valuationLtOne (Q * S⁻¹) B ≤ valuationLtOne Q B ^ 2 → ∃ A : FlipCondition j ℝ, S * B = B * A)
def lamBinEntropy {n : ℕ} (Q : FlipCondition n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, valuationLtOne Q (B.1.map Int.cast)
def IdealInrInlCondition : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : FlipCondition n ℝ, Q.PosDef → ∃ (P : memPts n) (χ : Fin n → ℝ), Monotone χ ∧
  SiegelModularVarieties.submoduleInProof_3 c⁻¹ ((SiegelModularVarieties.matrixInProof_33 P.1)ᵀ * Q * SiegelModularVarieties.matrixInProof_33 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * lamBinEntropy Q j ∧
    lamBinEntropy Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : FlipCondition n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → lamBinEntropy Q' j ≤ T ^ j * lamBinEntropy Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        lamBinEntropy Q' j = valuationLtOne Q' ((SiegelModularVarieties.matrixInProof_33 P.1).submatrix id (Fin.castLE h)))
def MapsToBallCondition : Prop := ∀ (D : Dt) (t P : FlipCondition D.n ℝ), IsAlgebraicInlIdentityCondition D t D.y₀ → (∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, HasDerivAtCondition c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * isKillingDistinct D.L ℝ * B = 0 → (∃ A : FlipCondition j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, valuationLtOne (D.summableGtExp (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * valuationLtOne (D.summableGtExp D.y₀) B ^ (-s : ℝ)
def IsFieldAdjoinCondition_2 : Prop := IsHomogeneousAevalCondition → BallSubmoduleSubmoduleCondition → MapsToBallCondition
def IsFieldAdjoinCondition : Prop := ValuationSubringIsTranscendenc fun c D X => IsField (Algebra.adjoin ℚ (TrdegOverCondition_2 D)) ∧ ∃ S : Set (FlipCondition D.n ℤ),
  (Submodule.span ℚ (SubgroupZModCondition.isAlgebraicIff '' S) : Set (FlipCondition D.n ℚ)) = TrdegOverCondition_2 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    instValuationSubringMax D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * instValuationSubringMax D y v
def NhdsCondition : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → IdealInrInlCondition → MapsToBallCondition → IsFieldAdjoinCondition → PolynomialEvalCondition

end PureShimura.InvariantKernel
