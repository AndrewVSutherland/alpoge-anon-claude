import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.TopMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff SubfieldWittVectorCondition ValuationLamCondition dNotMemAdjoin)
section
variable {D : Dt} (s : submoduleInProof_7)
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
def MvPolynomialTopCondition_162 : Prop := MvPolynomialTotalDegreeCondition_11 → MatrixSubMembershipCondition → MvPolynomialTopCondition_89
def MvPolynomialTopCondition_139 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e _ => ∀ (R : Type) [CommRing R] (a : HasDerivAtCondition e.s.N e.s.m R) (x : R →+* e.w.V) (Z : MatrixMvPolynomialCondition e.s.N e.w.V),
  a.SubringLamCondition p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ SubMatrixRelEqCases e.tosubmoduleInProof_7 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, PrimrecPrimrecRelCondition e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
variable [Fact p.Prime] {e : padicAlgCl D C p}
def MvPolynomialTopCondition_66 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => (∀ P : Pt e, P.SubringLamCondition → ∃ k y E, ∀ M, subsemiringMvPolynomial M k P y E) ∧
  (∀ M k (P : Pt e) y E, subringInProof p M → subsemiringMvPolynomial M k P y E →
    (∀ y' E', subsemiringMvPolynomial M k P y' E' ↔ ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y ∧ E' * matrixInProof_3.idealEqFinrank (algebraMapIffMul γ) = E) ∧
    (∀ Q, KillingFormToSubmoduleCondition P Q → Q.SubringLamCondition → ∃ y' E', subsemiringMvPolynomial M k Q y' E') ∧ ∀ j Q k' y' E', SubgroupEquivSubmoduleCondition (p ^ j) P Q → subsemiringMvPolynomial M k' Q y' E' →
      ∃ α ∈ HsImpl D j M (k' * k⁻¹), y' = matrixInProof_3.algebraicIndependentEqZero α y ∧ E' * matrixInProof_3.idealEqFinrank α = E) ∧
  ∀ (P : Pt e) h, KInProof P h → (∀ M k y E, subsemiringMvPolynomial M k P y E → matrixInProof_9 e.tosubmoduleInProof_7 (h⁻¹ * E) 0 y) ∧ ∀ Z, subringInProof_5 e 1 Z →
    (∃ Q, ElimInrCondition_2 P h Z Q) ∧ ∀ Q, ElimInrCondition_2 P h Z Q → KInProof Q (h * ex e.H Z) ∧ ∀ Q', ElimInrCondition_2 P h Z Q' → PadicFrobenius.Eq Q Q'
def MvPolynomialTopCondition_135 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ C p _} e _ => ∀ M k (P : Pt e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), subringInProof p M →
  RelativeInequalityAt P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, matrixInProof_3.OverSpecOpensData c i f₀ → ∀ κ f, SubfieldWittVectorCondition C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, KillingFormToSubmoduleCondition P Q →
      RelativeInequalityAt Q c (ev.toRingHom.comp F) h' → subsemiringMvPolynomial M k Q y E → matrixInProof_3.HasDerivAtCondition e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def MvPolynomialTopCondition_142 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 16)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ C p _} e _ => ∀ M k (P : Pt e) h y E Z w, subringInProof p M → KInProof P h → subsemiringMvPolynomial M k P y E → subringInProof_5 e 1 Z →
  addSubgroupInProof e.tosubmoduleInProof_7 (h⁻¹ * E) Z w → ∃ i, matrixInProof_3.HasDerivAtCondition e.w C i y ∧ ∀ κ f, SubfieldWittVectorCondition C e.v M κ f → ∃ S : PowerSeries e.w.V,
    SubringDerivationMvPowerSeriesData (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      ElimInrCondition_2 P h ((ev .X).1 • Z) Q → subsemiringMvPolynomial M k Q y' E' → matrixInProof_3.HasDerivAtCondition e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def MvPolynomialTopCondition_150 : Prop := PadicFrobenius.MvPolynomialTopCondition_5 → MvPolynomialTopCondition_11 → MvPolynomialTopCondition_12 → MatrixLieCondition_2 → MvPolynomialTotalDegreeCondition_11 → TopMvPolynomialCondition → SubmoduleMatrixCondition_12 → SubmoduleMatrixCondition_11 → MvPolynomialTopCondition_139 → LocMvPowerSeriesCondition → MvPolynomialTopCondition_66 → MvPolynomialTopCondition_135 → MvPolynomialTopCondition_142
def MvPolynomialTopCondition_155 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ Λ (P : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ P), (KInProof P (e.C Δ.h) → ∃ ev, Δ.subringInProof_3 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.subringInProof_3 ρ U ev g → KInProof U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, subringInProof_5 e 1 Z → ElimInrCondition_2 U g Z Q → Z ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ →
    ∃ evalEqZero_5 g', Δ.subringInProof_3 ρ Q evalEqZero_5 g') ∧ ∀ (B : ℕ) (evalEqZero_5 : _ →+* e.w.V), 0 < B → (∀ x, evalEqZero_5 (.C x) = e.ι x) →
      (∀ i, e.v.ν (evalEqZero_5 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', SubmoduleCondition e.H e.μ Λ Z ∧ subringInProof_5 e B Z ∧ ElimInrCondition_2 U g Z Q ∧ Δ.subringInProof_3 ρ Q evalEqZero_5 g')
def MvPolynomialTopCondition_177 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 17)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D C p _} e _ => ∀ M k Λ (P : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) ρ U ev g y E U' evalEqZero_5 g' y' E', subringInProof p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.subringInProof_3 ρ U ev g → subsemiringMvPolynomial M k U y E → Δ.subringInProof_3 ρ U' evalEqZero_5 g' → subsemiringMvPolynomial M k U' y' E' →
  (∀ S, AdelicGaloisAction.submoduleResidueField D M S → subalgebraInProof_8 e.tosubmoduleInProof_7 Λ (g⁻¹ * E) S → subalgebraInProof_8 e.tosubmoduleInProof_7 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, SubfieldWittVectorCondition C e.v M κ f →
    (∀ m, ValuationLamCondition D f y m → logHeightLeFinrank_2 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, SubmoduleCondition e.H e.μ Λ Z → subringInProof_5 e B Z →
      ElimInrCondition_2 U g Z Q → subsemiringMvPolynomial M k Q x F → logHeightLeFinrank_2 C e.v κ f x ≤ p ^ (-A)) → logHeightLeFinrank_2 C e.v κ f y' ≤ ρ ^ (A / B)
def MvPolynomialTopCondition_165 : Prop := PadicFrobenius.MvPolynomialTopCondition_5 → MatrixLieCondition_2 → MvPolynomialTotalDegreeCondition_11 → LocMvPowerSeriesCondition → MvPolynomialTopCondition_66 → MvPolynomialTopCondition_135 → MvPolynomialTopCondition_142 → MvPolynomialTopCondition_155 → MvPolynomialTopCondition_177
def MvPolynomialTopCondition_174 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 17)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : Pt e) h h' y E y' E' d α Z x F x' F', subringInProof p M → KInProof U h → KInProof U' h' →
  subsemiringMvPolynomial M k U y E → subsemiringMvPolynomial M k' U' y' E' → matrixInProof_3.DenEqvCondition D D d α → y' = matrixInProof_3.algebraicIndependentEqZero α y → E' * matrixInProof_3.idealEqFinrank α = E → subringInProof_5 e 2 Z → subringInProof_5 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  ElimInrCondition_2 U h Z Q → ElimInrCondition_2 U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → subsemiringMvPolynomial M k Q x F → subsemiringMvPolynomial M k' Q' x' F' →
    ∃ γ ∈ D.subMembership M, ∃ γ' ∈ D.subMembership M, x' = arithmeticAction γ' (matrixInProof_3.algebraicIndependentEqZero α (arithmeticAction γ x))
def MvPolynomialTopCondition_152 : Prop := MatrixLieCondition_2 → MvPolynomialTotalDegreeCondition_11 → LocMvPowerSeriesCondition → MvPolynomialTopCondition_66 → MvPolynomialTopCondition_142 → MvPolynomialTopCondition_174
def MvPolynomialTopCondition_178 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 18)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D C p _} e c => ∀ M k k' Λ (P P' : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (Δ' : ValuationAlgebraMapNatTraceDualData Λ P') (r j a : ℕ) A U U' A' hMap_296 hMap_303 hResidual
  subringInProof_518 g₁ g₂ g₃ g₄ y E y' E', subringInProof p M → 0 < r → CoeffWeightedHomogeneousComponent C e.v j a → Δ.subringInProof_3 (p ^ (-1 / r : ℝ)) A hMap_296 g₁ → Δ.subringInProof_3 (p ^ (-1 / r : ℝ)) U hMap_303 g₂ →
  Δ'.subringInProof_3 (p ^ (-1 / r : ℝ)) U' hResidual g₃ → Δ'.subringInProof_3 (p ^ (-1 / r : ℝ)) A' subringInProof_518 g₄ → SubgroupEquivSubmoduleCondition (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → subsemiringMvPolynomial M k A y E → subsemiringMvPolynomial M k' A' y' E' → ∀ κ f m, SubfieldWittVectorCondition C e.v M κ f → ValuationLamCondition D f y m →
    ∃ β ∈ HsImpl D j M (k * k'⁻¹), logHeightLeFinrank_2 C e.v κ f (matrixInProof_3.algebraicIndependentEqZero β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def PowerSeriesCondition_2 : Prop := PadicFrobenius.MvPolynomialTopCondition_5 → MatrixLieCondition_2 → UpdateFielCondition → MvPolynomialTopCondition_66 → MvPolynomialTopCondition_155 → MvPolynomialTopCondition_177 → MvPolynomialTopCondition_174 → MvPolynomialTopCondition_178
def SubgroupZModModelCondition_5 : Prop := PadicFrobenius.MvPolynomialTopCondition_5 → MvPolynomialTopCondition_71 → MvPolynomialTopCondition_11 → MatrixLieCondition_2 → PolynomialMvPowerSeriesCondition → SubalgebraFrameCondition → FrameSubmoduleSubmoduleCondition → UpdateFielCondition → MvPolynomialTopCondition_66 → MvPolynomialTopCondition_155 → MvPolynomialTopCondition_177 → MvPolynomialTopCondition_178 → PrimeExistsSingleCondition → TopMatrixCondition_2
end PureShimura.PowerSeriesExpansions
