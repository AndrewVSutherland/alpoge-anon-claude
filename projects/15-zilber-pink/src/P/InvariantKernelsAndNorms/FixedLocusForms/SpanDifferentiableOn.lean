import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open SiegelModularVarieties (Pt matrixSymplecticGroup PrimesPminLogPminData)

def ElimInrCondition_2 {D : Dt} {m : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ : FlipCondition m ℚ) (z : FlipCondition m ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  (matrixInProof_6 ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • matrixInProof_6 (ρ k) + z))).PosDef
def MatrixPosDefCondition_3 : Prop := ∀ D m ρ ψ a y z t e, CardSubMembershipCondition (D := D) (m := m) ρ ψ a y z t e → ElimInrCondition_2 ρ ψ z y
def SubsemiringDepCoprimeCondition : Prop := ∀ (D : Dt) (α : FlipCondition D.n ℚ) (q : ℕ), IsStarProjectionCondition D → D.subsemiringDep D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → matrixInProof_6 α ∈ subgroupInProof_4 D
def ExpLieCondition : Prop := ∀ D, IsStarProjectionCondition D → ∃ (J : _) (m : ℕ) (A : FlipCondition m ℤ) (e f : _), subgroupInProof_3 D J A e f
def ArithmeticActionCondition_4 : Prop := Lie.PtsCondition → ExpLieCondition
def SpanCondition_5 : Prop := ExpLieCondition → ElimInrGroundCondition → UniformBoundsGeneralPosition → SubsemiringDepCoprimeCondition ∧ InvariantKernel.SubsemiringDepCoprimeCondition

section
variable (D : Dt) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (Γ : Subgroup (memPts D.n)) (B T k : ℕ)
abbrev AddSubgroupDiffDifferentiableData := Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℂ
def ForAllDataInProof (P : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → Prop) : Prop := ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), P i l y
def NormedAddCommGroupNormedSpaceAddData (f : AddSubgroupDiffDifferentiableData D) : Prop := ForAllDataInProof D t B (fun i l y => distLeAdd D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def ForAllDataFamCondition (f : AddSubgroupDiffDifferentiableData D) (C : ℝ) : Prop := ForAllDataInProof D t B fun i l y => idealEqLog D k (f i l) y ≤ C
def rootsInProof (v : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := mvPowerSeries_2 D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def FamImpl (β : ℝ) (F : AddSubgroupDiffDifferentiableData D) : Prop := (∀ l x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D y₀ t η T l x → CardCondition β fun i => F i (l i) x) ∧
  ∀ i l, KInProof D B (t i) l → ∃ (m : ℕ) (φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (subgroupRingAut D (matrixInProof_6 l)) (mvPowerSeries_2 D Γ l k) φ ∧
    ∀ y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y → F i l y ≠ 0 ∧ (CardCondition β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, CardCondition β ![F i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y), D.castGt (adjoinEqA D γ) y ^ k * F i l y]
end
def MvPolynomialSubringCondition_3 (P : ℕ → ∀ D : Dt, ℕ → (Fin 2 → FlipCondition D.n ℚ) → Subgroup (memPts D.n) → ℕ → (ℕ → AddSubgroupDiffDifferentiableData D → Prop) → Prop) : Prop :=
  ∀ η > 0, FinrankConditionDimCondition fun c D X y₀ t => ∀ Γ Y B, MatrixZModCondition D Γ Y → P c D (X + Y) t Γ B (NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B (B ^ c))
def ForAllDataCondition_4 : Prop := MvPolynomialSubringCondition_3 fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → ForAllDataFamCondition D t B k f 1 → ∃ u, mvPowerSeries_2 D Γ 1 k u ∧
  (∀ y ∈ D.X, idealEqLog D k u y ≤ c) ∧ ForAllDataInProof D t B fun i l y => SecNilIsNilpotentSecData D Z y → idealEqLog D k (u - f i l) y ≤ 1 / 2
def ExpConditionCondition_17 : Prop := FlipClosedCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → SubmoduleMatrixAlgebraicCondition_2 → SubsemiringDepCoprimeCondition → SubmoduleMatrixAlgebraicCondition → SubsemiringDepAevalIffCondition_2 → SubmoduleIsSaturatedCondition → ForAllDataCondition_4
def ExpCondition_17 : Prop := MvPolynomialSubringCondition_3 fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → ForAllDataFamCondition D t B k f 1 →
  mvPowerSeries_2 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, idealEqLog D k₀ u₀ y ≤ 1) → ∃ v, mvPowerSeries_2 D Γ 1 (k₀ + k) v ∧
    ForAllDataFamCondition D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def ExpConditionForAllDataCondition : Prop := ForAllDataCondition_4 → MatrixLieCondition → ExpCondition_17
def ForAllDataMatrixCondition_3 : Prop := FinrankConditionDimCondition fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.OpensDifferentiableAtToMulData f → ForAllDataInProof D t B fun _ l x => (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k f y ≤ 1) →
  SecNilIsNilpotentSecData D Z x → ∃ y ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D k f y
def SubMembershipMatrixCondition_3 : Prop := FlipClosedCondition → SubmoduleMatrixAlgebraicCondition_2 → PolynomialEvalCondition → ForAllDataMatrixCondition_3
def SubringSubCondition_3 : Prop := FinrankConditionDimCondition fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, rootsInProof D (D.subMembership 3) k₀ u₀ ∧ (∀ y ∈ D.X, idealEqLog D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, MatrixZModCondition D Γ Y → KInProof D B (t i) l → mvPowerSeries_2 D Γ l k f → (∃ C', ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (idealEqLog D k f '' subgroupRingAut D (matrixInProof_6 l)) C → ∃ y ∈ subgroupRingAut D (matrixInProof_6 l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * idealEqLog D (k₀ + k) (u₀ * f) y)
def SubringContainsSpecialLinear_11 : Prop := ModelClosedConditionCondition → PrimrecPrimrecRelCondition_2 → ValuationSubringOverCondition_3 → BinaryPolynomialTopCondition → SubsemiringDepMatrixCondition → MatrixLieCondition → ForAllDataMatrixCondition_3 → ConeCondition → DifferentiableOnMetricCondition_7 → SubringSubCondition_3
def NormedAddCommGroupNormedSpace : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def SpanForAllDataCondition : Prop := MvPolynomialSubringCondition_3 fun c D X t Γ B T => ∀ k k₀ N (z : MatrixMvPolynomialCondition D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → AddSubgroupDiffDifferentiableData D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (mvPowerSeries_2 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ ForAllDataFamCondition D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ ForAllDataInProof D t B fun i l y => ∑ j, a j * f j i l y = 0
def ExpConditionIsOpenCondition : Prop := LieCardCondition → ExpCondition_17 → SubringSubCondition_3 → NormedAddCommGroupNormedSpace → SpanForAllDataCondition
def DifferentiableContinuousCondition : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def LocMeasureCondition_3 : Prop := MvPolynomialSubringCondition_3 fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, mvPowerSeries_2 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  rootsInProof D Γ w v ∧ ForAllDataInProof D t B fun i l y => v y ≠ 0 → u y = f i l y
def FamCondition_6 : Prop := SubsemiringDepCoprimeCondition → BinaryPolynomialTopCondition → SubsemiringDepMatrixCondition → SubmoduleSubmoduleSubringCondition → AtTopSubmonoidCondition → LieCardCondition → EvalExpCondition → SubringSubCondition_3 → SpanForAllDataCondition → NumberFieldSubfieldCondition → DifferentiableContinuousCondition → LocMeasureCondition_3
def NumberFieldGeneralPositionCondition : Prop := ∀ η > 0, FinrankConditionDimCondition fun c D X y₀ t => ∀ Γ Y B k β F, MatrixZModCondition D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  FamImpl D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (mvPowerSeries_2 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ rootsInProof D Γ w v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 →
      CardCondition ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def SpanCondition_11 : Prop := SubsemiringDepCoprimeCondition → BinaryPolynomialTopCondition → SubsemiringDepMatrixCondition → EvalExpCondition → LocMeasureCondition_3 → RangeFinrankCondition → NumberFieldGeneralPositionCondition
def SpanCondition_10 : Prop := SiegelModularVarieties.SubringBaseCondition → SubringSubalgebraCondition_2 → CastTraceCondition → MatrixInjOnCondition → CoreConditionArithmeticAction → IsAlgClosedMvPolynomialCondition → AtTopSubmonoidCondition → LieCardCondition → EvalExpCondition → NumberFieldGeneralPositionCondition → MvPolynomialCardCondition → SubmonoidEndIntermediateField

structure subgroupInProof (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) where
  H : Fin 2 → Dt
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → MatrixMvPolynomialCondition D.n ℝ
  y : ∀ i, MatrixMvPolynomialCondition (H i).n ℝ
  s : ∀ i, Fin 2 → FlipCondition (H i).n ℚ
  ok : ∀ i, MatrixRankEvalDistinctSpanData D (t i) (H i) (φ i) (c i) ∧ CutOutInWeightImpl (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', MatrixRankEvalDistinctSpanData (H i) (s i j) H' φ' c'
def AddSubgroupSubgroupCondition : Prop := ∀ D₀ y₀ t₀, addSubgroupInProof_2 D₀ y₀ t₀ → ∃ W : subgroupInProof D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, IsStarProjectionCondition D → D.n ≤ n →
  PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → FlipCondition D.n ℚ → FlipCondition D.n ℚ)
    (r : Fin 2 → FlipCondition D.n ℚ → Fin D.n → matrixSymplecticGroup g ℚ) (τ : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → Pt g),
    (∀ l T x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T l x →
      ∃ φ, DetToRCondition ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, KInProof D B (t i) l → submonoidInProof_4 D B (α i l) ∧
      l * α i l = α i l * t i ∧ submonoidEnd_2 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.subMembership 3, ∀ T y, aevalIff_2 l y = y → SecNilIsNilpotentSecData D T y →
        ∃ φ, DetToRCondition ((X + B + T + 2) ^ c) (τ i l y) (τ i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α i l * ι) (W.c i)) → DenMatrixCondition 1 φ → φ * ι' = α i l * ι * W.φ i → PrimeMatrixCondition (W.H i) H ι' B' B' → matrixInProof_7 H ι' (W.s i) s →
        KInProof H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          SubmoduleLiftCondition D l (τ i l) D.subMembership ((fun x => aevalIff_2 φ x + aevalIff_2 (α i l * ι) (W.c i)) '' subgroupRingAut H (matrixInProof_6 l')) d
def DetSubmonoidEndCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : Dt) l l' r r' τ τ' B B₀ 𝒥 zetaInProof_4 γ φ y, D.n ≤ n → IsStarProjectionCondition D →
  |(isKillingDistinct D.L ℤ).det| ≤ (B : ℕ) → IsFrame D.L D.y₀ D.y₀ B₀ → submonoidEnd_2 (g := g) D l r τ B q → submonoidEnd_2 D l' r' τ' B q → γ ∈ D.subMembership 3 → aevalIff_2 l y = y →
  aevalIff_2 l' (arithmeticAction γ y) = arithmeticAction γ y → submoduleAddSubmonoid D B y → DetToRCondition B (τ y) (τ' (arithmeticAction γ y)) φ → 𝒥 y ≠ 0 → zetaInProof_4 (arithmeticAction γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    BtImpl D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ BtImpl D τ' B₀ p b zetaInProof_4 (arithmeticAction γ y) T ((T + 2) ^ c₁)) →
  CardCondition ((B + 2) ^ c) (Sum.elim (fderivEqAdd D τ' M b zetaInProof_4 (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ p • fderivEqAdd D τ M b 𝒥 y))
def MatrixSubsemiringDepCondition_2 : Prop := MemPtsSubMembershipCondition → MatrixInjOnCondition → CastTraceCondition → ContainsSpecialLinearCardCondition_2 → DetSubmonoidEndCondition
def MatrixSubsemiringDepCondition : Prop := ∀ q' : ℚ, ElimInrCondition_3 fun c q D g l r τ B => ∀ l' (H : Dt) φ z, subgroupRingAut D (matrixInProof_6 l') ⊆ subgroupRingAut D (matrixInProof_6 l) → D.subsemiringDep D l' → l' * l' = 1 →
  DenMatrixCondition B l' → MatrixRankEvalDistinctSpanData D l' H φ z → DenMatrixCondition 1 φ → φᵀ * isKillingDistinct D.L ℚ * φ = q' • isKillingDistinct H.L ℚ →
    submonoidEnd_2 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (aevalIff_2 φ x + z)) ((B + 2) ^ c) (q * q')
def SubmonoidEndMatrixCondition : Prop := ∀ n g, ∃ N > 0, ∀ (D : Dt) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → IsStarProjectionCondition D → submonoidEnd_2 (g := g) D l r τ B q → D.OpensDifferentiableAtToMulData 𝒥 →
  (∃ H φ z, MatrixRankEvalDistinctSpanData D l H φ z) → 0 < C → (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = C * ((τ y).map im).det ^ b) → intermediateFieldInProof D l τ (N * p) (N * b) (𝒥 ^ N)
def SubsemiringDepMatrixCondition_5 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, IsStarProjectionCondition D₀ → D₀.subsemiringDep D₀ t₀ → t₀ * t₀ = 1 → MatrixRankEvalDistinctSpanData D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι (fun _ => t₀) (fun _ => t) → submonoidInProof_4 D B α → l * α = α * t → ∃ H φ ι',
    MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) ∧ DenMatrixCondition 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ PrimeMatrixCondition H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * isKillingDistinct D.L ℚ * φ = q' • isKillingDistinct H.L ℚ ∧ D.subsemiringDep D l ∧ l * l = 1 ∧ DenMatrixCondition ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, MatrixZModCondition D Γ Y → ∃ Γ', MatrixZModCondition H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∃ γ', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧
      arithmeticAction γ (aevalIff_2 (α * ι) c₀) = aevalIff_2 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧ isAlgebraicIff γ * l = l * isAlgebraicIff γ) ∧
    ∀ y ∈ H.X, ∀ T, (submoduleAddSubmonoid H T y → submoduleAddSubmonoid D ((X + B + T + 2) ^ c) (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀)) ∧
      (submoduleAddSubmonoid D T (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀) → submoduleAddSubmonoid H ((X + B + T + 2) ^ c) y)
def SubsemiringDepAevalIffCondition_3 : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : Dt) l φ z, D.n ≤ n → IsStarProjectionCondition D → D.subsemiringDep D l → l * l = 1 →
  MatrixRankEvalDistinctSpanData D l H φ z → φᵀ * isKillingDistinct D.L ℚ * φ = q' • isKillingDistinct H.L ℚ → (∀ f', H.OpensDifferentiableAtToMulData f' ↔ ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ y ∈ H.X, f' y = f (aevalIff_2 φ y + z)) ∧
    ∃ j ∈ H.castGtDet, (fun y => (j y)⁻¹) ∈ H.castGtDet ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * cardEqT H y ^ q = cardEqT D (aevalIff_2 φ y + z) ^ p ∧
      ∀ γ ∈ D.subMembership 3, ∀ γ', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → isAlgebraicIff γ * l = l * isAlgebraicIff γ →
        j (arithmeticAction γ' y) * D.castGt (adjoinEqA D γ) (aevalIff_2 φ y + z) ^ p = H.castGt (adjoinEqA H γ') y ^ q * j y
def ContainsSpecialLinearAevalIdentity_3 : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → IsFieldAdjoinCondition → BinaryPolynomialTopCondition → SubsemiringDepMatrixCondition → SubsemiringDepCoprimeCondition → SubsemiringDepMatrixCondition_5 ∧ SubsemiringDepAevalIffCondition_3
def AddSubgroupFamCondition : Prop := IsAlgClosedIsTranscendenceBasis addSubgroupInProof_2 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, FamImpl D y₀ t τ.2 (D.subMembership M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def AddSubgroupCondition_9 : Prop := SiegelModularVarieties.SubringBaseCondition → SubringSubalgebraCondition_2 → SubsemiringDepCoprimeCondition → AddSubgroupSubgroupCondition → AnalyticOnNhdSymCondition → SubmonoidEndMatrixCondition → IntermediateFieldAevalIffCondition → CastTraceCondition → MatrixInjOnCondition → DetSubmonoidEndCondition → SubsemiringDepMatrixCondition_5 → SubsemiringDepAevalIffCondition_3 → MatrixSubsemiringDepCondition → GeneralTypeCardCondition → SubmonoidEndIntermediateField → AddSubgroupFamCondition
def AddSubgroupLinearIndependent : Prop := IsAlgClosedIsTranscendenceBasis addSubgroupInProof_2 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ rootsInProof D (D.subMembership M) w' v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 → z y ≠ 0 →
      CardCondition ((X + M + w + B + 2) ^ c) (z y)
def AevalIffDetCondition : Prop := AddSubgroupFamCondition → NumberFieldGeneralPositionCondition → AddSubgroupLinearIndependent
def IsNoetherianRingSubmoduleCondition : Prop := FinrankConditionDimCondition fun c D X y₀ _ => ∀ Γ Y k v, MatrixZModCondition D Γ Y → rootsInProof D Γ k v → ∃ α, submonoidInProof_4 D ((X + Y + k + 2) ^ c) α ∧ v (aevalIff_2 α y₀) ≠ 0
def EvalInlCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Dt) p (N : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → PrimeMatrixCondition D' D p N N → |(isKillingDistinct D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : MatrixMvPolynomialCondition D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.OpensDifferentiableAtToMulData j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.subringInProof_4 M w f →
    D'.subringInProof_4 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (aevalIff_2 p y)) ∧ ∀ M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ M' k f, RankMatrixCondition D M w z Δ →
      0 < M' → D'.subringInProof_4 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 p y)
def HImageDisjointAckConditionCondition : Prop := ∀ S, InvariantKernel.IsAlgClosedAlgCondition → EvalExpCondition → AddSubgroupLinearIndependent → ContainsSpecialLinearSpanCondition S → MvPolynomialAnalyticOnNhdCondition S → InvariantKernel.SpanCondition → ProConditionRelativeInequalityAt → ValuationSubringOverCondition_4 → LamDetCondition → MvPolynomialExpCondition → InvariantKernel.ForAllDataIdealCondition → IsNoetherianRingSubmoduleCondition → EvalInlCondition → InvariantKernel.EtaleCoordinatesCondition S

end PureShimura.FixedLocusForms
