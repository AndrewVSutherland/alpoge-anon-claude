import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra
import P.SiegelSubdomainBounds.SubdomainZilberPink.Small

set_option autoImplicit false
noncomputable section
namespace PureShimura.mvPolynomialInProof_2
open Matrix Complex MvPolynomial
open PureShimura.AutomorphicForms (adjoinEqA cardEqT Bd)

section
variable (D : Dt)
def matrixInProof_18 (Γ : Subgroup (memPts D.n)) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y
def coeffEqSign (Γ : Subgroup (memPts D.n)) : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ) := {f | ∃ k, D.OpensDifferentiableAtToMulData f ∧ matrixInProof_18 D Γ k f ∧ Bd D k f}
def AddSubgroupEncardCondition (M : ℕ) (Λ : Subgroup (memPts D.n)) : Prop := Λ ≤ D.subMembership M ∧ (Λ.subgroupOf (D.subMembership M)).FiniteIndex
def submoduleInProof_3 (M : ℕ) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.subringInProof_4 M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def starIdentity_3 (B₀ : FrameMatrix D.L D.y₀) (y : MatrixMvPolynomialCondition D.n ℝ) : Matrix (Fin D.n) (Fin (complexDimension D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def distBound_5 {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def CardMonoCondition {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def BaseCondition_4 (P : ∀ (D : Dt) (_ : ℕ) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : Dt) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def SubringAddSubgroupCondition : Prop := ∀ D : Dt, ∃ (B₀ : FrameMatrix D.L D.y₀) (T : FrameMatrix D.L D.y₀ → MatrixMvPolynomialCondition D.n ℂ) (d : FrameMatrix D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (complexDimension D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, IsFrame D.L D.y₀ y (starIdentity_3 D B₀ y) ∧
    IsFrame D.L D.y₀ y (D.natDegreeNeEval_2 y * of B₀ :) ∧ ‖d (D.natDegreeNeEval_2 y * of B₀ :)‖ * cardEqT D y = 1 ∧
    ‖((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ y).det‖ = c * cardEqT D y ∧ (∀ g : FlipCondition D.n ℂ, d (g * starIdentity_3 D B₀ y :) = D.castGt g y) ∧
    ∀ F, IsFrame D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = starIdentity_3 D B₀ y * u ∧ d F = u.det
def LieContinuousOnCondition : Prop := Lie.PtsBijOnCondition → Lie.TailGtPolynomialCondition → SubringAddSubgroupCondition
def BasisDifferentiableCondition : Prop := ∀ D : Dt, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : MatrixMvPolynomialCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def ThmCondition : Prop := Lie.PtsBijOnCondition → Lie.TailGtPolynomialCondition → SubringAddSubgroupCondition → BasisDifferentiableCondition
def CastGtContinuousOnCondition : Prop := ∀ D : Dt, (∀ g, D.OpensDifferentiableAtToMulData (D.castGt g)) ∧ (∀ f, D.OpensDifferentiableAtToMulData f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → D.OpensDifferentiableAtToMulData fun y => f (arithmeticAction γ y)) ∧
  ∀ (ι : Type) (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.OpensDifferentiableAtToMulData (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.OpensDifferentiableAtToMulData fun y => ∑' i, f i y
def BaseConditionMinpolyIdentity_2 : Prop := SubringAddSubgroupCondition → BasisDifferentiableCondition → CastGtContinuousOnCondition
def BaseConditionMinpolyIdentity : Prop := BaseCondition_4 fun D _ _ _ θ _ => ∀ U y, D.SubSubmoduleCondition U y → ∃ (r : ℝ) (Φ : (Fin (D.minpolyIdentity U y) → ℂ) → MatrixMvPolynomialCondition D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.submoduleSubmodule U y) ∧
  (∀ f, D.OpensDifferentiableAtToMulData f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.minpolyIdentity U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def LieCondition_3 : Prop := Lie.PtsBijOnCondition → Lie.TailGtPolynomialCondition → F.LieSubmoduleCondition → SubringAddSubgroupCondition → BasisDifferentiableCondition → BaseConditionMinpolyIdentity

def PrimrecPrimrecRelCondition_2 : Prop := ∀ D : Dt, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * cardEqT D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.subMembership 1,
  SubdomainZilberPink.submoduleInProof_10.PowBoundAddBoundLamSqLeData D.X (fun γ : Γ => arithmeticAction γ.1) (fun γ => D.castGt (adjoinEqA D γ.1)) (fun y => √(cardEqT D y)) fun y => 1 + ‖y‖
def CanonicalHeightsSubringCondition_2 : Prop := F.CanonicalHeightsImpl → AutomorphicForms.BasisAevalIdentityCondition → SubringAddSubgroupCondition → PrimrecPrimrecRelCondition_2
def powerSeriesEqTeichmuller (D : Dt) (Γ : Subgroup (memPts D.n)) (k : ℕ) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (arithmeticAction γ.1 y) / D.castGt (adjoinEqA D γ.1) y ^ k
def OneCardCondition_2 : Prop := ∀ D : Dt, ∀ Γ ≤ D.subMembership 1, (∀ h ∈ D.castGtDet, ∀ᶠ k in Filter.atTop, powerSeriesEqTeichmuller D Γ k h ∈ D.castGtDet ∧
    matrixInProof_18 D Γ k (powerSeriesEqTeichmuller D Γ k h) ∧ Bd D k (powerSeriesEqTeichmuller D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (arithmeticAction γ.1 y) / D.castGt (adjoinEqA D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.castGtDet, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.castGtDet, h * Q ∈ D.castGtDet ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, powerSeriesEqTeichmuller D Γ (e * m) (h * Q) p ≠ 0)
def CanonicalHeightsSubMembership_5 : Prop := F.CanonicalHeightsImpl → BasisDifferentiableCondition → CastGtContinuousOnCondition → PrimrecPrimrecRelCondition_2 → OneCardCondition_2
def SubMembershipClosedCondition : Prop := ∀ D : Dt, ∀ Γ ≤ D.subMembership 1, coeffEqSign D Γ ⊆ D.castGtDet ∧
  (∀ W, SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ) W ↔ SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ fixedFieldMemIcc Γ T → ∃ f ∈ coeffEqSign D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def CanonicalHeightsSubMembership_2 : Prop := F.CanonicalHeightsImpl → BasisDifferentiableCondition → CastGtContinuousOnCondition → PrimrecPrimrecRelCondition_2 → SubMembershipClosedCondition
def CanonicalHeightsSubringCondition : Prop := F.CanonicalHeightsImpl → SubMembershipClosedCondition → CharZeroFamCondition_2
def MatrixIsHomogeneousCondition : Prop := ∀ D : Dt, ∀ Γ ≤ D.subMembership 1, ∀ W, Closed D.L D.y₀ Γ W ↔ SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ) W
def CanonicalHeightsCondition_4 : Prop := F.CanonicalHeightsImpl → SubringAddSubgroupCondition → CastGtContinuousOnCondition → MatrixIsHomogeneousCondition

def IsCompactSpanBoundCondition : Prop := BaseCondition_4 fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ fixedFieldMemIcc (D.subMembership M) K
def MeasureNNRealCondition : Prop := BasisDifferentiableCondition → IsCompactSpanBoundCondition
def BaseConditionDistBoundCondition : Prop := BaseCondition fun D _ _ _ θ => ∀ U y, D.SubSubmoduleCondition U y → CardMonoCondition (distBound_5 (fun _ => 1) θ (D.submoduleSubmodule U y)) (D.minpolyIdentity U y + 1)
def SubmoduleMatrixBaseCondition : Prop := SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → F.LieSubmoduleCondition → CharZeroFamCondition → BaseConditionDistBoundCondition
def MvPolynomialTopCondition : Prop := BaseCondition fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.castGtDet, submoduleInProof_3 D M θ k → AddSubgroupEncardCondition D M Λ → matrixInProof_18 D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def CanonicalHeightsPolynomialCondition : Prop := F.CanonicalHeightsImpl → CastGtContinuousOnCondition → PrimrecPrimrecRelCondition_2 → MvPolynomialTopCondition
def PolynomialMvPolynomialCondition_12 : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    CardMonoCondition ((· ∘ Sum.inl) '' S) n → CardMonoCondition S n
def OneCardCondition : Prop := ∀ D : Dt, (∀ M, 0 < M → AddSubgroupEncardCondition D 1 (D.subMembership M)) ∧ ∀ Γ, DimCondition D.L D.y₀ Γ → Γ ≤ D.subMembership 1 ∧
  ∃ Λ ≤ Γ, AddSubgroupEncardCondition D 1 Λ ∧ AddSubgroupEncardCondition D 3 Λ ∧ ∀ γ ∈ D.subMembership 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def CanonicalHeightsBaseCondition_2 : Prop := F.CanonicalHeightsImpl → OneCardCondition
def UniformBoundsGeneralPosition : Prop := BaseCondition_4 fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.castGtDet, submoduleInProof_3 D M θ k → AddSubgroupEncardCondition D M Λ → matrixInProof_18 D Λ (k * b) u → D.SubSubmoduleCondition U y →
  let A := distBound_5 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.submoduleSubmodule U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def CanonicalHeightsBaseCondition : Prop := SiegelModularVarieties.IdealMvPolynomialCondition_4 → F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.LieSubmoduleSubmoduleCondition → F.IsCompactRelBoundCondition → OneCardCondition → BasisDifferentiableCondition → CastGtContinuousOnCondition → PrimrecPrimrecRelCondition_2 → BaseConditionMinpolyIdentity → IsCompactSpanBoundCondition → BaseConditionDistBoundCondition → MvPolynomialTopCondition → PolynomialMvPolynomialCondition_12 → UniformBoundsGeneralPosition
def SubringCharZeroCondition_3 : Prop := BaseCondition fun D M _ _ _ => ∀ Λ U y, AddSubgroupEncardCondition D M Λ → D.SubSubmoduleCondition U y →
  SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) (fixedFieldMemIcc Λ (D.submoduleSubmodule U y))
def CanonicalHeightsSubgroupCondition : Prop := F.CanonicalHeightsImpl → F.LieSubmoduleCondition → PrimrecPrimrecRelCondition_2 → SubMembershipClosedCondition → UniformBoundsGeneralPosition → SubringCharZeroCondition_3
def InlIdentityUnivCondition : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L →
  DimCondition L J₀ Γ → WellDefined L J₀ Γ
def SubmoduleMatrixBinaryPolynomial : Prop := SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.submoduleMatrix_16 → SiegelModularVarieties.F.SubgroupClosedCondition → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.BinaryPolynomialImpl → F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.SymplecticGroupSubDepCondition → CharZeroFamCondition → CharZeroFamCondition_2 → OneCardCondition → CastGtContinuousOnCondition →
  SubMembershipClosedCondition → MatrixIsHomogeneousCondition → SubringCharZeroCondition_3 → (SubringBaseCondition → InlIdentityUnivCondition) ∧ BaseSubalgebraCondition

end PureShimura.mvPolynomialInProof_2
