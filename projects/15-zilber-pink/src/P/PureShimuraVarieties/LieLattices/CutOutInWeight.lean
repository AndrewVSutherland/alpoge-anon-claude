import P.SpecialClosureComplexity.AlgebraicDependenceBounds.GeneralPosition
import P.PureShimuraVarieties.LieLattices.Std
import P.PureShimuraVarieties.LieLattices.ModelSequenceOfBlowupsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex MvPolynomial
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA)

def matrixInProof_8 {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def isAlgebraicIff {n : ℕ} (γ : memPts n) : FlipCondition n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : Dt)
def instValuationSubringMax (y v : MatrixMvPolynomialCondition D.n ℝ) : ℝ := v ⬝ᵥ D.summableGtExp y *ᵥ v
def ContainsSpecialLinearImpl : Prop := ∃ ω ∈ TrdegOverCondition_2 D, ∀ q : ℚ, ω ≠ q • 1
def MatrixLieCondition_3 : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.IntermediateFieldMatrixSubmoduleData D.L J E A ⊤),
  Lie.FiniteDimensionalStarCondition E ∧ P.FullImpl ∧ Aᵀ = A ∧ 2 ≤ r
structure CutOutInWeightImpl (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : Prop where
  existsMvPolynomialIdeal : IsStarProjectionCondition D ∧ ContainsSpecialLinearImpl D ∧ MatrixLieCondition_3 D ∧ y ∈ D.X
  inv : ∀ i, D.subsemiringDep D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t i = t i * ω) ∧ aevalIff_2 (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure MatrixRankEvalDistinctSpanData (t : FlipCondition D.n ℚ) (H : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : MatrixMvPolynomialCondition D.n ℝ) : Prop where
  hom : IsStarProjectionCondition H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ isAdicCompleteIdeal (φ *ᵥ x) = 0
  evalDistinct : (fun x => aevalIff_2 φ x + c) '' H.X = subgroupRingAut D (matrixInProof_6 t)
  cenImpl : (∀ ω ∈ TrdegOverCondition_2 D, ∃ ω' ∈ TrdegOverCondition_2 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ TrdegOverCondition_2 H, ∃ ω ∈ TrdegOverCondition_2 D, ω * φ = φ * ω'
  isKillingDistinct : ∃ q : ℚ, 0 < q ∧ φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ)
def matrixZModIdentity (x : MatrixMvPolynomialCondition D.n ℂ) : FlipCondition m ℂ := ∑ i, x i • matrixInProof_8 (ρ i)
def CommuteIsHomogeneousCondition (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (FlipCondition m ℂ) :=
  {c | c * matrixInProof_8 a = matrixInProof_8 a * c ∧ ∀ x, c * matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x) = matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x) * c}
structure submonoidInProof_5 (y : MatrixMvPolynomialCondition D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : FlipCondition m ℚ) : Prop where
  powMemIdeal : e * e = e ∧ eᵀ * ψ = ψ * e ∧ matrixInProof_8 e ∈ CommuteIsHomogeneousCondition ρ a φ ∧ ∀ x, matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x) * matrixInProof_8 e = 0 → x = 0
  iso : ∀ c ∈ CommuteIsHomogeneousCondition ρ a φ, matrixInProof_8 e * c * matrixInProof_8 e * matrixZModIdentity ρ (comapIdentity y) = matrixZModIdentity ρ (comapIdentity y) * (matrixInProof_8 e * c * matrixInProof_8 e)
  ext : ∃ Ψ : FlipCondition m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : FlipCondition m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * matrixInProof_8 ψ * g = matrixInProof_8 ψ → g * (1 - matrixInProof_8 e) = 1 - matrixInProof_8 e → (∀ c ∈ CommuteIsHomogeneousCondition ρ a φ, matrixInProof_8 e * c * matrixInProof_8 e * g = g * (matrixInProof_8 e * c * matrixInProof_8 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {matrixInProof_8 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * matrixInProof_8 e = g * matrixInProof_8 e ∧
      Gᵀ * matrixInProof_8 ψ * G = matrixInProof_8 ψ ∧ (∀ c ∈ CommuteIsHomogeneousCondition ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * matrixZModIdentity ρ x = matrixZModIdentity ρ x' * G) ∧
      ∀ x, ∃ x', G * matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x) = matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x') * G
structure CardSubMembershipCondition (y : MatrixMvPolynomialCondition D.n ℝ) (z : FlipCondition m ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (e : Fin 2 → FlipCondition m ℚ) : Prop where
  cut : CutOutInWeightImpl D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  hcAnd : ∀ c : FlipCondition m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  cenImpl : ∀ i (c : FlipCondition m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {matrixInProof_6 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → FlipCondition D.n ℝ) (A : Fin 2 → FlipCondition m ℝ),
    (∀ i, h i ∈ subgroupInProof_4 D ∧ h i * matrixInProof_6 (t i) = matrixInProof_6 (t i) * h i ∧ IsUnit (A i) ∧ A i * matrixInProof_6 a = matrixInProof_6 a * A i ∧
      ∀ j, A i * matrixInProof_6 (ρ j) = (∑ l, h i l j • matrixInProof_6 (ρ l)) * A i) →
    (matrixInProof_6 (e 0) * p).rank ≤ (matrixInProof_6 (e 1) * (A 1)⁻¹ * A 0 * matrixInProof_6 (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', MatrixRankEvalDistinctSpanData D (t i) H φ c ∧ CutOutInWeightImpl H y' t' ∧ ∀ j, ∃ H' φ' c' e', MatrixRankEvalDistinctSpanData H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ CommuteIsHomogeneousCondition ρ a φ, b * matrixInProof_8 e' = matrixInProof_8 e' * b) ∧ submonoidInProof_5 ρ ψ a (aevalIff_2 φ y' + c) (φ * φ') e'
end
def addSubgroupInProof_2 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : Prop := ∃ m ρ ψ a z e, CardSubMembershipCondition (m := m) ρ ψ a y z t e
def PlaceValuationIdentityCondition (D : Dt) : Prop := ∃ y t, addSubgroupInProof_2 D y t
def PtsFullCondition : Prop := ∀ D, IsStarProjectionCondition D → ContainsSpecialLinearImpl D → MatrixLieCondition_3 D → PlaceValuationIdentityCondition D

section
variable (D : Dt)
def MatrixZModCondition (Γ : Subgroup (memPts D.n)) (Y : ℕ) : Prop := Γ ≤ D.subMembership 3 ∧ 0 < Γ.relIndex (D.subMembership 3) ∧ Γ.relIndex (D.subMembership 3) ≤ Y
def distLeAdd (l : FlipCondition D.n ℚ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := D.OpensDifferentiableAtToMulData f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def mvPowerSeries_2 (Γ : Subgroup (memPts D.n)) (l : FlipCondition D.n ℚ) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := distLeAdd D l f ∧
  ∀ γ ∈ Γ, isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y
def submonoidInProof_4 (B : ℕ) (α : FlipCondition D.n ℚ) : Prop := D.subsemiringDep D α ∧ matrixInProof_6 α ∈ subgroupInProof_4 D ∧ DenMatrixCondition B α
def KInProof (B : ℕ) (t l : FlipCondition D.n ℚ) : Prop := ∃ α, submonoidInProof_4 D B α ∧ l * α = α * t
def AevalIffSubgroupCondition (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → FlipCondition D.n ℚ) (x : MatrixMvPolynomialCondition D.n ℝ) : Prop := submoduleAddSubmonoid D B x ∧
  (∀ i, aevalIff_2 (l i) x = x) ∧ ∃ h ∈ subgroupInProof_4 D, ∀ i v, instValuationSubringMax D (h *ᵥ y) ((matrixInProof_6 (l i) * h - h * matrixInProof_6 (t i)) *ᵥ v) ≤ η * instValuationSubringMax D y v
def Span {r : ℕ} (A : Set (MatrixMvPolynomialCondition D.n ℝ)) (P : (MatrixMvPolynomialCondition D.n ℝ → ℂ) → Prop) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def IsAlgClosedIsTranscendenceBasis (R : ∀ D : Dt, MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : Dt, ℕ → MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → P c τ D X (aevalIff_2 ι y₀) t
abbrev FinrankConditionDimCondition (P : ℕ → ∀ D : Dt, ℕ → MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → Prop) : Prop :=
  IsAlgClosedIsTranscendenceBasis CutOutInWeightImpl (fun _ : Unit => True) fun c _ => P c
def ValuationSubringIsTranscendenc (P : ℕ → Dt → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Dt) (X : ℕ), D.n ≤ n → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ X → P c D X

def SubsemiringDepCoprimeCondition : Prop := ∀ (D : Dt) (α : FlipCondition D.n ℚ) (q : ℕ), IsStarProjectionCondition D → MatrixLieCondition_3 D ∨ (∃ D₀ ι X, IsStarProjectionCondition D₀ ∧ MatrixLieCondition_3 D₀ ∧ PrimeMatrixCondition D₀ D ι X X) →
  D.subsemiringDep D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → matrixInProof_6 α ∈ subgroupInProof_4 D
def ForAllDataMatrixCondition : Prop := FinrankConditionDimCondition fun c D X y₀ _ => ∀ Z y, SecNilIsNilpotentSecData D Z y → ∃ α, submonoidInProof_4 D ((X + Z + 2) ^ c) α ∧ submoduleResidueField D 1 (aevalIff_2 α y₀) y
def SubmoduleMatrixAlgebraicCondition : Prop := FinrankConditionDimCondition fun c D X y₀ _ => ∀ Z, ∀ h ∈ subgroupInProof_4 D, SecNilIsNilpotentSecData D Z (h *ᵥ y₀) → ∃ α, submonoidInProof_4 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * instValuationSubringMax D (h *ᵥ y₀) ((matrixInProof_6 α - h) *ᵥ v) ≤ instValuationSubringMax D y₀ v
def SubsemiringDepAevalIffCondition_2 : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ (B : ℕ) (l : Fin 2 → FlipCondition D.n ℚ) x, 0 < B → (∀ i, D.subsemiringDep D (l i) ∧ DenMatrixCondition B (l i) ∧
  aevalIff_2 (l i) x = x) → SecNilIsNilpotentSecData D B x → ∃ x', submoduleAddSubmonoid D ((X + B + 2) ^ c) x' ∧ submoduleResidueField D (1 / B) x' x ∧ ∀ i, aevalIff_2 (l i) x' = x'
def BinaryPolynomialTopCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ Γ Y B, MatrixZModCondition D Γ Y → ∃ s : Finset (FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.subsemiringDep D l → DenMatrixCondition B l → aevalIff_2 l x = x → SecNilIsNilpotentSecData D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * isAlgebraicIff γ = isAlgebraicIff γ * l ∧ aevalIff_2 p.1 p.2 = p.2 ∧
    submoduleResidueField D (1 / B) p.2 (arithmeticAction γ x)
def filterInProof_6 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, ValuationSubringIsTranscendenc fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, SecNilIsNilpotentSecData D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → MatrixMvPolynomialCondition D.n ℝ) (h : MatrixMvPolynomialCondition D.n ℝ),
    Lie.subringInProof_4 D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, AutomorphicForms.StarCastGtCondition D (matrixInProof_6 t) → DenMatrixCondition T t → aevalIff_2 t y = y → aevalIff_2 t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (MatrixMvPolynomialCondition D.n ℤ),
      (∀ v ∈ S, instValuationSubringMax D y₁ (isAdicCompleteIdeal (zeroLocusGt v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => isAdicCompleteIdeal (zeroLocusGt v)) '' S)
def MatrixLieCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ Γ Y l (B k κ : ℕ) f, MatrixZModCondition D Γ Y → D.subsemiringDep D l → l * l = 1 → DenMatrixCondition B l → 0 < k → mvPowerSeries_2 D Γ l k f →
  (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k f y ≤ 1) → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ¬ SecNilIsNilpotentSecData D ((X + Y + B + k + κ + 2) ^ c) y → idealEqLog D k f y ≤ Real.exp (-κ)
def ConeCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] ℂ), SecNilIsNilpotentSecData D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ v‖) → ∃ f, D.subringInProof_4 3 k f ∧ (∀ x ∈ D.X, idealEqLog D k f x ≤ c) ∧
    ∀ x, submoduleResidueField D (1 / k) x y → ‖f x * D.castGt (AutomorphicForms.kroneckerMapEqTrace D y) x ^ k / √(AutomorphicForms.cardEqT D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def SubmoduleSubmoduleSubringCondition : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ,
  (∀ i, D.subringInProof_4 M w (z · i)) ∧ ∀ k f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def MvPolynomialSpanBoundCondition : Prop := ValuationSubringIsTranscendenc fun c D _ => ∀ M w (s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.subringInProof_4 M w (s · i)) →
  (∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.OpensDifferentiableAtToMulData g → ∃ f, D.subringInProof_4 M k f ∧ Bd D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → pderivEqTotalDegree D v f y = pderivEqTotalDegree D v g y) ∧
    ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.subMembership M, x = arithmeticAction γ y
def ContainsSpecialLinearCondition_2 : Prop := ∀ D Γ Y k k' f g φ, IsStarProjectionCondition D → ContainsSpecialLinearImpl D → MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (k + k') f → mvPowerSeries_2 D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.OpensDifferentiableAtToMulData φ → (∀ y ∈ D.X, f y = φ y * g y) → mvPowerSeries_2 D Γ 1 k φ
def LieCardCondition : Prop := ∀ D₀, IsStarProjectionCondition D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
  MatrixZModCondition D Γ Y → (∀ i, mvPowerSeries_2 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ existsFderivContDiff D
def IsAlgClosedAlgCondition : Prop := ∀ w₀, 0 < w₀ → FinrankConditionDimCondition fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.subringInProof_4 M w) z → RankMatrixCondition D M w z ((X + M + 2) ^ c)
def DifferentiableOnMetricCondition_7 : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def NumberFieldSubfieldCondition : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.submoduleInProof_3 j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def EvalExpCondition : Prop := FinrankConditionDimCondition fun c D X _ t => ∀ Γ Y k B f, MatrixZModCondition D Γ Y → (X + Y + k + 2) ^ c ≤ B → mvPowerSeries_2 D Γ 1 k f →
  (∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def FlipConditionCondition_2 : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ Γ Y k f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 k f → (∀ y, submoduleAddSubmonoid D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def LocMeasureCondition_3 : Prop := ∀ η > 0, FinrankConditionDimCondition fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℂ), MatrixZModCondition D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, KInProof D B (t i) l → distLeAdd D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ subgroupRingAut D (matrixInProof_6 l),
    f i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, mvPowerSeries_2 D Γ 1 k u ∧ ∀ i l, KInProof D B (t i) l → Set.EqOn u (f i l) (subgroupRingAut D (matrixInProof_6 l))
def CardConditionSpanBoundCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ SiegelModularVarieties.pNeEval g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → CardCondition B (SiegelModularVarieties.spanBound M τ) →
  CardCondition ((B + N + 2) ^ c) (SiegelModularVarieties.spanBound (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    CardCondition ((B + N + 2) ^ c) (Sum.elim (fun i => SiegelModularVarieties.spanBound M (SiegelModularVarieties.castToBlocks α τ) i ^ 2)
      fun i => ((matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂).det * SiegelModularVarieties.spanBound M τ i ^ 2)
def CastTraceCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ SiegelModularVarieties.pNeEval g, ∀ (N : ℕ) (U : Set (SiegelModularVarieties.matrixSymplecticGroup g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ SiegelModularVarieties.ofRealIdentity τ * A.map Int.cast = A.map Int.cast * SiegelModularVarieties.ofRealIdentity τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  SiegelModularVarieties.ofRealIdentity τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → CardCondition ((N + 2) ^ c) (SiegelModularVarieties.spanBound M τ)
def SpectrumCastCondition : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : FlipCondition m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : FlipCondition r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def SubsemiringDepMatrixCondition_2 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, IsStarProjectionCondition D₀ → MatrixLieCondition_3 D₀ → D₀.subsemiringDep D₀ t₀ → t₀ * t₀ = 1 →
  MatrixRankEvalDistinctSpanData D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, IsStarProjectionCondition D →
  D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι (fun _ => t₀) (fun _ => t) → MatrixZModCondition D Γ Y → submonoidInProof_4 D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : MatrixMvPolynomialCondition H.n ℝ → ℂ,
    MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) ∧ DenMatrixCondition 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ PrimeMatrixCondition H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    MatrixZModCondition H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧ isAlgebraicIff γ * l = l * isAlgebraicIff γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (submoduleAddSubmonoid H B' y → submoduleAddSubmonoid D ((X + B + B' + 2) ^ c) (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀)) ∧
      (submoduleAddSubmonoid D B' (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀) → submoduleAddSubmonoid H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', mvPowerSeries_2 H Γ' 1 (q * k) f' ↔
        H.OpensDifferentiableAtToMulData f' ∧ ∃ f, mvPowerSeries_2 D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀)
def AddSubgroupFamCondition : Prop := IsAlgClosedIsTranscendenceBasis addSubgroupInProof_2 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℂ,
  (∀ B l x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D y₀ t τ.2 B l x → CardCondition ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, KInProof D B (t i) l → (∀ y, aevalIff_2 l y = y → submoduleAddSubmonoid D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.subMembership 3, CardCondition ((X + B + 2) ^ c)
      ![fr i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y), D.castGt (adjoinEqA D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ,
      Span D (subgroupRingAut D (matrixInProof_6 l)) (mvPowerSeries_2 D (D.subMembership M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, aevalIff_2 l y = y → submoduleAddSubmonoid D B' y →
        CardCondition ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def AddSubgroupLinearIndependent : Prop := IsAlgClosedIsTranscendenceBasis addSubgroupInProof_2 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M w) z ∧
    ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → z y ≠ 0 → CardCondition ((X + M + w + B + 2) ^ c) (z y)
def ContainsSpecialLinearSpanCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ (D : Dt) M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ A B, ContainsSpecialLinearImpl D → RankMatrixCondition D M w z Δ →
  Span D D.X (D.subringInProof_4 M w) z → SubringLamCondition_2 D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ CardCondition B (z y)) → ZsImpl D M w ((S.C D).θ M) z
def SpanCondition : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → SubmoduleMvPolynomialCondition X B k a b → ((∀ i, SubmoduleMvPolynomialCondition X B' k' (b · i) c) → SubmoduleMvPolynomialCondition X (B + k * B') (k * k') a c) ∧
    SubmoduleMvPolynomialCondition X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ SubmoduleMvPolynomialCondition X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, PowLePowRightOneLeTwoCondition B' d → SubmoduleMvPolynomialCondition X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, SubmoduleMvPolynomialCondition X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def submoduleInProof_11 : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def ForAllDataIdealCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Dt) (X : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → |(isKillingDistinct D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : Dt, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.subsemiringDep D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, IsStarProjectionCondition p.1 ∧ p.1.n = D.n ∧ PrimeMatrixCondition D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, matrixInProof_7 p.1 p.2 t' t → KInProof D' B (t' 0) l' →
      aevalIff_2 l' y = y → submoduleAddSubmonoid D' B y → ∃ l, KInProof p.1 ((X + B + 2) ^ c) (t 0) l ∧ aevalIff_2 l (aevalIff_2 p.2 y) = aevalIff_2 p.2 y ∧
        submoduleAddSubmonoid p.1 ((X + B + 2) ^ c) (aevalIff_2 p.2 y)) ∧ ∃ j, D'.OpensDifferentiableAtToMulData j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, RankMatrixCondition p.1 M w z Δ →
        (∀ i, D'.subringInProof_4 M (e * w) fun y => j y ^ w * z (aevalIff_2 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.subringInProof_4 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 p.2 y)
def EtaleCoordinatesCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D₀, PlaceValuationIdentityCondition D₀ → ∀ n, ∃ (c : ℕ) (r : Dt → ℕ → ℕ)
  (z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, RankMatrixCondition D M w (z D M) ((X + 2) ^ c) ∧ ZsImpl D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((X + Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aevalIff_2 α y)) (z D' M')
def SpanCondition_5 : Prop := ChevalleyGroups.LieDetCondition → ChevalleyGroups.MvPolynomialCardCondition → ChevalleyGroups.NumberFieldFinrankCondition_2 → ChevalleyGroups.SubfieldCountableCondition → ChevalleyGroups.IdealValuationSubringCondition → ChevalleyGroups.ForAllDataCharZeroCondition → SubsemiringDepCoprimeCondition
def SubalgebraFilterCondition_2 : Prop := E.EqvSymCondition → ChevalleyGroups.LieDetCondition → ChevalleyGroups.MvPolynomialCardCondition → ChevalleyGroups.MonotoneCharZeroCondition → ChevalleyGroups.aevalIdentityEqArithmeticAction → ChevalleyGroups.ForAllDataPrimeCondition → SubsemiringDepCoprimeCondition → BinaryPolynomialTopCondition → ForAllDataMatrixCondition
def PullCondition_2 : Prop := E.EqvSymCondition → ChevalleyGroups.LieDetCondition → ChevalleyGroups.ForAllDataPrimeCondition → SubsemiringDepCoprimeCondition → ForAllDataMatrixCondition → SubmoduleMatrixAlgebraicCondition
def FilterSubalgebraCondition_2 : Prop := filterInProof_6 → MatrixLieCondition
def FilterSubalgebraCondition : Prop := filterInProof_6 → BinaryPolynomialTopCondition → SubmoduleSubmoduleSubringCondition
def SubalgebraFilterCondition : Prop := ChevalleyGroups.MorGtSubringCondition → ContainsSpecialLinearCondition_2
def BallCondition_6 : Prop := filterInProof_6 → SubmoduleSubmoduleSubringCondition → MvPolynomialSpanBoundCondition → MatrixLieCondition → PolynomialEvalCondition → ConeCondition → BinaryPolynomialTopCondition → E.submoduleField → LieCardCondition
def FilterConeConditionCondition_2 : Prop := filterInProof_6 → SubmoduleSubmoduleSubringCondition → MvPolynomialSpanBoundCondition → ContainsSpecialLinearCondition_2 → LieCardCondition → IsAlgClosedAlgCondition
def FilterConeConditionCondition : Prop := filterInProof_6 → SubsemiringDepAevalIffCondition_2 → BinaryPolynomialTopCondition → MatrixLieCondition → AnalyticOnNhdSubringCondition → ConeCondition → FlipConditionCondition_2 ∧ (SubmoduleMatrixAlgebraicCondition → EvalExpCondition)
def FamCondition_6 : Prop := SubsemiringDepCoprimeCondition → SubmoduleMatrixAlgebraicCondition → SubsemiringDepAevalIffCondition_2 → BinaryPolynomialTopCondition → SubmoduleIsSaturatedCondition → AnalyticOnNhdSubringCondition → filterInProof_6 → MatrixLieCondition → PolynomialEvalCondition → ConeCondition → LieCardCondition → IsAlgClosedAlgCondition → DifferentiableOnMetricCondition_7 → NumberFieldSubfieldCondition → LocMeasureCondition_3
def FilterCondition_11 : Prop := SubsemiringDepCoprimeCondition → BinaryPolynomialTopCondition → filterInProof_6 → SubsemiringDepMatrixCondition_2
def AddSubgroupCondition_9 : Prop := SubsemiringDepCoprimeCondition → CardConditionSpanBoundCondition → CastTraceCondition → SpectrumCastCondition → SubsemiringDepMatrixCondition_2 → SubsemiringDepAevalIffCondition_2 → BinaryPolynomialTopCondition → filterInProof_6 → LieCardCondition → ContainsSpecialLinearCondition_2 → FlipConditionCondition_2 → EvalExpCondition → LocMeasureCondition_3 → RangeFinrankCondition → MvPolynomialCardCondition → AddSubgroupFamCondition
def AevalIffDetCondition : Prop := SubsemiringDepCoprimeCondition → BinaryPolynomialTopCondition → filterInProof_6 → EvalExpCondition → LocMeasureCondition_3 → AddSubgroupFamCondition → RangeFinrankCondition → AddSubgroupLinearIndependent
def SubmoduleCondition_82 : Prop := LieValuationPrimesCondition_2 → IsDomainFiniteTypeCondition → ContainsSpecialLinearCondition_2 → ∀ S, ContainsSpecialLinearSpanCondition S
def SubmoduleCondition_85 : Prop := submoduleInProof_11 → MvPolynomialIdealCondition_4
def HImageDisjointAckConditionCondition : Prop := ∀ S, IsAlgClosedAlgCondition → EvalExpCondition → AddSubgroupLinearIndependent → ContainsSpecialLinearSpanCondition S → MvPolynomialAnalyticOnNhdCondition S → SpanCondition → ProConditionRelativeInequalityAt → ValuationSubringOverCondition_4 → LamDetCondition → MvPolynomialExpCondition → ForAllDataIdealCondition → EtaleCoordinatesCondition S

end PureShimura.InvariantKernel
