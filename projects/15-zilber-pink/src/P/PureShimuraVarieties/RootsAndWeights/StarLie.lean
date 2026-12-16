import P.PureShimuraVarieties.RootsAndWeights.CanonicalHeights
import P.PureShimuraVarieties.LieLattices.CutOutInWeight
import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf
import P.PureShimuraVarieties.RootsAndWeights.TraceDualMemIInter

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Complex
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition MatrixRankEvalDistinctSpanData ContainsSpecialLinearImpl MatrixLieCondition_3)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open LT.M (SchemeBranchSmoothCurveIntegralData)
abbrev dualNumber := IntermediateField ℚ ℂ

def MatrixSubmoduleZModCondition : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (submoduleZMod_13 r)), Lie.TwoNegPosLieSubalgebraData A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.TwoNegCondition_2 A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : submoduleZMod_13 r → submoduleZMod_13 r), (∀ μ ∈ 𝓜, Lie.TwoNegCondition (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    MatrixInProof (A.submatrix e e) (f '' 𝓜)

section
variable (D : Dt) (J : MatrixMvPolynomialCondition D.n ℝ) (E : dualNumber) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : valuationSubringArithmeticAction → ι → ℤ)
  (𝔪 : Submodule ℂ (PrimrecConstCondition ι)) (ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι)
structure subringInProof_27 : Prop where
  mem : J ∈ D.X ∧ Lie.FiniteDimensionalStarCondition E ∧ subringInProof_5 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  existsNeZeroInjective : ∀ k, DiagonalMvPolynomialCondition E (ρ (Pi.single k 1))
  equivPerm_3 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : valuationSubringArithmeticAction, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : valuationSubringArithmeticAction, valuationSubringInProof E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  torsionPoints : ∀ (σ : valuationSubringArithmeticAction) x, ρ (ad D.L ℂ (σ.symm ∘ comapIdentity J) *ᵥ x) = σ.symm I • (ρ x * ringHomEqSupport (ν σ) - ringHomEqSupport (ν σ) * ρ x)
variable {D}
def AdImpl (T : PrimrecConstCondition ι) (t : FlipCondition D.n ℚ) : Prop := ∀ x, ρ (matrixInProof_8 t *ᵥ x) * T = T * ρ x
def cjImpl (K K' : PrimrecConstCondition ι) : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ) (z : FlipCondition m ℝ) (n : valuationSubringArithmeticAction → ℤ)
def subringInProof_35 (X : PrimrecConstCondition ι) (c : FlipCondition m ℚ) : Prop := β * matrixInProof_8 c = X * β
def padicAlgCl_2 (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition m ℝ := (2 : ℝ) • ∑ k, y k • matrixInProof_6 (ϱ k) + z
structure AlgebraicNumbersMatrixIntermediate : Prop where
  algebraMapEqSingle : subringInProof_27 D J E h ν 𝔪 ρ ∧ ∀ C, subgroupEquiv_3 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : SchemeBranchSmoothCurveIntegralData E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), DiagonalMvPolynomialCondition E β ∧ DiagonalMvPolynomialCondition E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    matrixInProof_8 ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ subringInProof_35 β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : valuationSubringArithmeticAction, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : valuationSubringArithmeticAction) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  matrixZMod : ∀ k, subringInProof_35 β (ρ (Pi.single k 1)) (ϱ k)
  pMemZeroLocus : ∀ σ : valuationSubringArithmeticAction, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (padicAlgCl_2 ϱ z J).map ofReal = I • ringHomEqSupport (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  isKillingDistinct : ∃ q : ℚ, 0 < q ∧ ∀ x, (matrixZModIdentity ϱ x * matrixZModIdentity ϱ x).trace = q * (x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ x)
end
def MvPolynomialTotalDegreeCondition_13 (P : ∀ (D : Dt) (_ : MatrixMvPolynomialCondition D.n ℝ) (_ : dualNumber) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (valuationSubringArithmeticAction → ι → ℤ) →
    Submodule ℂ (PrimrecConstCondition ι) → (MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, subringInProof_27 D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def CharPPerfectFieldCondition (P : ∀ (D : Dt) (_ : MatrixMvPolynomialCondition D.n ℝ) (_ : dualNumber) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (valuationSubringArithmeticAction → ι → ℤ) →
    Submodule ℂ (PrimrecConstCondition ι) → (MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → FlipCondition m ℚ) → FlipCondition m ℚ → FlipCondition m ℚ →
      FlipCondition m ℝ → (valuationSubringArithmeticAction → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, AlgebraicNumbersMatrixIntermediate J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def LieColCondition : Prop := ∀ (D : Dt) J E r A (P : Lie.IntermediateFieldMatrixSubmoduleData D.L J E (r := r) A ⊤) ϖ s col (n : valuationSubringArithmeticAction → ℤ), J ∈ D.X → Lie.FiniteDimensionalStarCondition E → P.FullImpl →
  submoduleInProof_90 A ϖ s col → (∀ σ τ : valuationSubringArithmeticAction, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    AlgebraicNumbersMatrixIntermediate (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (ofRealIdentity_4 A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def SubmoduleValuationSubringCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, DiagonalMvPolynomialCondition E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : valuationSubringArithmeticAction, valuationSubringInProof E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (comapIdentity (isAdicCompleteIdeal x)) = X)) ∧
  (∀ ω ∈ TrdegOverCondition_2 D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ TrdegOverCondition_2 D, ∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x
def SubringContainsSpecialLinear : Prop := MvPolynomialTotalDegreeCondition_13 fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', SingleSubmoduleCondition E h ν 𝔪 K K' → subringInProof_27 D J E h ν 𝔪 (cjImpl ρ K K')) ∧
  ∀ (submoduleInProof_681 : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, subringInProof E h ν 𝔪 (submoduleInProof_681 i) (U i)) → SingleSubmoduleCondition E h ν 𝔪 K K' → artinLSeriesFilter ν 𝔪 U K K' → IsStarProjectionCondition D → ContainsSpecialLinearImpl D → MatrixLieCondition_3 D →
    ∃ t, InvariantKernel.CutOutInWeightImpl D J t ∧ AdImpl ρ (fderivEqAdd (U 0)) (t 0) ∧ AdImpl (cjImpl ρ K K') (fderivEqAdd (U 1)) (t 1)
def GeneralTypeIsAlgebraicCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun D J E _ _ _ h ν 𝔪 ρ => ∀ submoduleInProof_681 U t, subringInProof E h ν 𝔪 submoduleInProof_681 U → AdImpl ρ (fderivEqAdd U) t → D.subsemiringDep D t → aevalIff_2 t J = J → ContainsSpecialLinearImpl D →
  ∃ H φ c J', MatrixRankEvalDistinctSpanData D t H φ c ∧ aevalIff_2 φ J' + c = J ∧ ContainsSpecialLinearImpl H ∧ MatrixLieCondition_3 H ∧ subringInProof_27 H J' E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin)
def MatrixZModSubDepCondition : Prop := CharPPerfectFieldCondition fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', SingleSubmoduleCondition E h ν 𝔪 K K' → AlgebraicNumbersMatrixIntermediate J E h ν 𝔪 (cjImpl ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, DiagonalMvPolynomialCondition E X → ∃ c, subringInProof_35 β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * matrixInProof_6 ψ + matrixInProof_6 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {matrixInProof_6 a} ∧ ∃ ω ∈ TrdegOverCondition_2 D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ TrdegOverCondition_2 D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : FlipCondition m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (matrixInProof_6 ψ * NormedSpace.exp ((Real.pi / 2) • padicAlgCl_2 ϱ z J)).PosDef
def SubringSubsemiringDepCondition : Prop := CharPPerfectFieldCondition fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ submoduleInProof_681 U t e (N N' : ℕ), subringInProof E h ν 𝔪 submoduleInProof_681 U → AdImpl ρ (fderivEqAdd U) t →
  D.subsemiringDep D t → aevalIff_2 t J = J → subringInProof_35 β (inlGtInr U) e → (∀ C, (∀ X ∈ 𝔪, X * inlGtInr U = inlGtInr U * X → C * X = X * C) → C * inlGtInr U = inlGtInr U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ submoduleInProof_681, (X * X * inlGtInr U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : FlipCondition m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, aevalIff_2 t y = y → (padicAlgCl_2 ϱ z y ^ 2 * matrixInProof_6 e = -matrixInProof_6 e ∧ ∀ v, matrixInProof_6 e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (matrixInProof_6 ψ * padicAlgCl_2 ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, aevalIff_2 t v = v → ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2 * matrixInProof_6 e).trace * N' = ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2).trace * N
def SubfieldSubringCondition : Prop := CharPPerfectFieldCondition fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → FlipCondition D.n ℚ) (e : Fin 2 → FlipCondition m ℚ),
  SingleSubmoduleCondition E h ν 𝔪 K K' → addSubgroupInProof_2 U K' → AdImpl ρ (fderivEqAdd (U 0)) (t 0) → AdImpl (cjImpl ρ K K') (fderivEqAdd (U 1)) (t 1) → subringInProof_35 β (inlGtInr (U 0)) (e 0) →
  subringInProof_35 (K' * β) (inlGtInr (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {matrixInProof_6 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → FlipCondition D.n ℝ) (A : Fin 2 → FlipCondition m ℝ),
    (∀ i, g i ∈ subgroupInProof_4 D ∧ g i * matrixInProof_6 (t i) = matrixInProof_6 (t i) * g i ∧ IsUnit (A i) ∧ A i * matrixInProof_6 a = matrixInProof_6 a * A i ∧
      ∀ j, A i * matrixInProof_6 (ϱ j) = (∑ l, g i l j • matrixInProof_6 (ϱ l)) * A i) →
    (matrixInProof_6 (e 0) * p).rank ≤ (matrixInProof_6 (e 1) * (A 1)⁻¹ * A 0 * matrixInProof_6 (e 0) * p).rank + 2
def MatrixAnalyticOnNhdCondition : Prop := CharPPerfectFieldCondition fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' labOfApply submoduleInProof_681 submoduleInProof_686 U U' e, subringInProof_27 H J' E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin) →
  subringInProof_27 H' labOfApply E h ν submoduleInProof_686 (ρ ∘ₗ (matrixInProof_8 φ').mulVecLin) → subfieldInProof_2 h ν submoduleInProof_681 submoduleInProof_686 U U' → subringInProof_35 β (inlGtInr U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ CommuteIsHomogeneousCondition ϱ a φ, b * matrixInProof_8 e' = matrixInProof_8 e' * b) ∧ InvariantKernel.submonoidInProof_5 ϱ ψ a J φ' e'
def ContainsSpecialLinearMatrixCondition_11 : Prop := ∀ D, IsStarProjectionCondition D → ContainsSpecialLinearImpl D → MatrixLieCondition_3 D → ∃ y t m ϱ ψ a z e, InvariantKernel.CardSubMembershipCondition (D := D) (m := m) ϱ ψ a y z t e ∧
  (matrixInProof_6 ψ * NormedSpace.exp ((Real.pi / 2) • padicAlgCl_2 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, aevalIff_2 (t i) y = y →
    ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)
def LieCanonicalHeightsCondition : Prop := Lie.IsAlgClosedCharZeroCondition_3 → MatrixSubmoduleZModCondition → CanonicalHeightsImpl → SubgroupEquivMvPolynomialCondition → RangeAlgebraMapCondition → LieColCondition → SubringContainsSpecialLinear → GeneralTypeIsAlgebraicCondition → MatrixZModSubDepCondition → SubringSubsemiringDepCondition → SubfieldSubringCondition → MatrixAnalyticOnNhdCondition → ContainsSpecialLinearMatrixCondition_11
theorem matrixEqCard (h : ContainsSpecialLinearMatrixCondition_11) : InvariantKernel.PtsFullCondition := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end PureShimura.MinusculeWeights
