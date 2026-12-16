import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.EFromBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open scoped Classical

def NormedAddCommGroupNormedSpace_16 : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def SubMembershipMatrixCondition : Prop := FinrankConditionDimCondition fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, rootsInProof D (D.subMembership 3) k₀ u₀ ∧ (∀ y ∈ D.X, idealEqLog D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, MatrixZModCondition D Γ Y → KInProof D B (t i) l → mvPowerSeries_2 D Γ l k f → (∃ C', ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (idealEqLog D k f '' subgroupRingAut D (matrixInProof_6 l)) C → ∃ y ∈ subgroupRingAut D (matrixInProof_6 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * idealEqLog D (k₀ + k) (u₀ * f) y)
def MvPolynomialSubmoduleCondition_8 : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def MatrixSubmoduleCondition_7 : Prop := ∀ D₀ D ι N X, IsStarProjectionCondition D₀ → IsStarProjectionCondition D → PrimeMatrixCondition D₀ D ι N X → (∀ dimInProof_29 ∈ TrdegOverCondition_2 D₀, ∃ ω ∈ TrdegOverCondition_2 D, ι * dimInProof_29 = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → FlipCondition D.n ℝ) (P : Fin d → FlipCondition D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * matrixInProof_4 ι = P v ∧ ε v * matrixInProof_4 ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * matrixInProof_4 ι)ᵀ * isKillingDistinct D.L ℝ * matrixInProof_4 ι = (P v)ᵀ * isKillingDistinct D₀.L ℝ
def MatrixContainsSpecialLinearCondition_6 : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → FlipCondition D₀.n ℚ), IsStarProjectionCondition D₀ → IsStarProjectionCondition D → PrimeMatrixCondition D₀ D ι N X →
  (∀ i, ∀ ω ∈ TrdegOverCondition_2 D₀, ω * t₀ i = t₀ i * ω) → ∃ t, matrixInProof_7 D ι t₀ t
def ContainsSpecialLinearAevalIff : Prop := FinrankConditionDimCondition fun c D X y t => ContainsSpecialLinearImpl D ∧ SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0) ∧
  ∀ i, D.subsemiringDep D (t i) ∧ t i * t i = 1 ∧ aevalIff_2 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, KInProof D B (t i) l → D.subsemiringDep D l ∧ l * l = 1 ∧ DenMatrixCondition ((X + B + 2) ^ c) l
def SubsemiringDepMatrixCondition_3 : Prop := ValuationSubringIsTranscendenc fun c D X => ∀ B α y T, D.subsemiringDep D α → DenMatrixCondition B α → StarCastGtCondition D (matrixInProof_6 α) ∧ D.subsemiringDep D α⁻¹ ∧ DenMatrixCondition ((X + B + 2) ^ c) α⁻¹ ∧
  (SecNilIsNilpotentSecData D T y → SecNilIsNilpotentSecData D ((X + B + T + 2) ^ c) (aevalIff_2 α y)) ∧ (submoduleAddSubmonoid D T y → submoduleAddSubmonoid D ((X + B + T + 2) ^ c) (aevalIff_2 α y)) ∧
    (B = 1 → DenMatrixCondition 1 α⁻¹ → (SecNilIsNilpotentSecData D T y → SecNilIsNilpotentSecData D T (aevalIff_2 α y)) ∧ (submoduleAddSubmonoid D T y → submoduleAddSubmonoid D T (aevalIff_2 α y)))
def SubringCondition_3 : Prop := ∀ (D : Dt) Γ Y w (κ : Type) [Fintype κ] (z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ), IsStarProjectionCondition D → MatrixZModCondition D Γ Y → 0 < w →
  (∀ i, mvPowerSeries_2 D Γ 1 w (z · i)) → (∀ k f, D.subringInProof_4 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (existsFderivContDiff D + 1) → κ, AlgebraicIndependentIntermediate D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, MatrixZModCondition D Γ' Y' → mvPowerSeries_2 D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def SubringMatrixCondition_4 : Prop := ∀ (D : Dt) M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.subringInProof_4 M w (z · i)) →
  (∀ k f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (existsFderivContDiff D + 1)) (Fin r) ℂ,
    AlgebraicIndependentIntermediate D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end PureShimura.FixedLocusForms
