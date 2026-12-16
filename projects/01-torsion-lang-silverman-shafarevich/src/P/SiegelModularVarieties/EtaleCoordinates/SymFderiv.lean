import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def endInProof_6 (τ : Pt g) (y : nonUnitalSubalgebra g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def intermediateFieldInProof_2 (τ : Pt g) (y : nonUnitalSubalgebra g → ℂ) : ℂ := ∑' n, endInProof_6 τ y n
def inrSubmodule (τ : Pt g) (y : nonUnitalSubalgebra g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * endInProof_6 τ y n
def TotalDegreeCondition (v : submoduleInProof_9 g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def AnalyticOnNhdSubmoduleCondition (F : submoduleInProof_9 g → ℂ) : Prop := AnalyticOnNhd ℂ F (submoduleInProof_11 g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ submoduleInProof_11 g, ∀ X : ℝ, 1 ≤ X → TotalDegreeCondition v X → ‖F v‖ ≤ C * X ^ n
def submoduleInProof (M : ℕ) (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)) : Set (submoduleInProof_9 g) :=
  {v ∈ submoduleInProof_11 g | spanBound M (sym v) c₀ ≠ 0 ∧ aevalIdentity_3 M T (sym v) ≠ 0}
def elimSpanBound (M : ℕ) (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)) (v : submoduleInProof_9 g) (j : Option (toLexInProof g M)) : ℂ :=
  j.elim (spanBound M (sym v) c₀ ^ 4 ^ g / aevalIdentity_3 M T (sym v)) (matrixIdentity_3 M c₀ (sym v))
def SubmoduleMatrixCondition_25 {M : ℕ} (U : IooCarrierCondition g (Option (toLexInProof g M))) (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)) : Prop :=
  U.Γ = adjoinLeSubmodule g M ∧ U.Ω = submoduleInProof M c₀ T ∧ U.x = elimSpanBound M c₀ T
variable {m : Type} [Fintype m]
structure MatrixSubalgebraSubmoduleSymData (U : IooCarrierCondition g m) (f : matrixInProof_34 g → m) (𝓜 : Subalgebra ℂ (submoduleInProof_9 g → ℂ)) : Prop where
  analyticAtGtPolynomial : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  aevalEqPolynomial : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ v) = φ v) → PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) φ
  coeffNeEval : ∀ j, PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure snocLast (U : IooCarrierCondition g m) (𝓜 : Subalgebra ℂ (submoduleInProof_9 g → ℂ)) (v1 : submoduleInProof_9 g) (X : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g)
    (G : submoduleInProof_9 g → matrixSymplecticGroup g ℂ) : Prop where
  castInProof_13 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  hMem_9 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  hFderivEqSubmodule : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (submoduleInProof_13 γ) v (X p v) = X p (submoduleInProof_13 γ v)
  zMod_5 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (submoduleInProof_13 γ v) = ε • (castMatrix ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def NormedAddCommGroupNormedSpace_7 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def IntermediateFieldAnalyticAtCondition : Prop := ∀ g : ℕ, (∀ (τ : Pt g) (y : nonUnitalSubalgebra g → ℚ), polynomialMvPolynomial τ y = intermediateFieldInProof_2 τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ submoduleInProof_11 g, ∀ y : nonUnitalSubalgebra g → ℂ, AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => intermediateFieldInProof_2 (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : submoduleInProof_9 g × (nonUnitalSubalgebra g → ℂ) => inrSubmodule (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (intermediateFieldInProof_2 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : Pt g) *ᵥ inrSubmodule (sym v) y + (intermediateFieldInProof_2 (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      inrSubmodule (sym v) (y + fromRows (sym v) (1 : Pt g) *ᵥ t) = κ • (inrSubmodule (sym v) y - intermediateFieldInProof_2 (sym v) y • t)
def SubmoduleSymCondition_4 : Prop := NormedAddCommGroupNormedSpace_7 → IntermediateFieldAnalyticAtCondition
def SubmoduleSymCondition : Prop := ∀ (g : ℕ) (y : nonUnitalSubalgebra g → ℚ), AnalyticOnNhdSubmoduleCondition (fun v : submoduleInProof_9 g => polynomialMvPolynomial (sym v) y) ∧
  ∀ j, AnalyticOnNhdSubmoduleCondition fun v : submoduleInProof_9 g => inrSubmodule (sym v) (fun i => (y i : ℂ)) j
def AnalyticOnNhdUnivCondition_3 : Prop := IntermediateFieldAnalyticAtCondition → SubmoduleSymCondition
def AnalyticOnNhdUnivCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def SubalgebraSubmoduleCondition_4 : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (submoduleInProof_9 g → ℂ), (∀ F, F ∈ 𝓗 ↔ AnalyticOnNhdSubmoduleCondition F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def IdealConditionSubmoduleCondition : Prop := IdealCondition → SubalgebraSubmoduleCondition_4
def SubmoduleIdealConditionCondition_2 : Prop := ∀ g : ℕ, (∀ γ : submoduleAddSubmonoid g, ∃ C : ℝ, ∀ v ∈ submoduleInProof_11 g, ∀ X : ℝ, 1 ≤ X → TotalDegreeCondition v X → TotalDegreeCondition (submoduleInProof_13 γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ → TotalDegreeCondition (isTranscendenceBasisEqTrdeg τ) (C * (1 + relBoundArithmeticAction τ))
def IdealConditionIntermediateField : Prop := NumberFieldIsCMCondition → IdealCondition → SubmoduleIdealConditionCondition_2
def IntermediateFieldInrSubmodule : Prop := ∀ (g L : ℕ) (τ : Pt g) (y k : nonUnitalSubalgebra g → ℤ), 0 < L →
  intermediateFieldInProof_2 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = intermediateFieldInProof_2 τ (fun i => (y i : ℂ) / L) ∧
  inrSubmodule τ (fun i => (y i : ℂ) / L + 2 * L * k i) = inrSubmodule τ fun i => (y i : ℂ) / L
def CoreConditionIntermediateField : Prop := ∀ (g : ℕ) (γ : submoduleAddSubmonoid g), CoreCondition 4 γ.1 1 → ∀ v ∈ submoduleInProof_11 g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : nonUnitalSubalgebra g → ℂ,
  intermediateFieldInProof_2 (sym v) y = κ * intermediateFieldInProof_2 (sym (submoduleInProof_13 γ v)) (castMatrix ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ inrSubmodule (sym v) y = κ • inrSubmodule (sym (submoduleInProof_13 γ v)) (castMatrix ℂ γ *ᵥ y)
def SymInrSubmoduleCondition : Prop := CoreConditionRingEquivCondition → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → IntermediateFieldAnalyticAtCondition → AnalyticOnNhdUnivCondition_2 → CoreConditionIntermediateField
def SymInrSubmoduleCondition_2 : Prop := ∀ g : ℕ, ∀ v ∈ submoduleInProof_11 g, (∃ y, polynomialMvPolynomial (sym v) y ≠ 0) →
  ∃ y : Fin g → nonUnitalSubalgebra g → ℚ, (of fun j a => inrSubmodule (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def SymSubmoduleCondition : Prop := IntermediateFieldAnalyticAtCondition → AnalyticOnNhdUnivCondition_2 → SymInrSubmoduleCondition_2
def SymSubmoduleCondition_2 : Prop := ∀ (g : ℕ) (y₀ : nonUnitalSubalgebra g → ℚ), ∀ v1 ∈ submoduleInProof_11 g, polynomialMvPolynomial (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : submoduleInProof_9 g → Pt g), 0 < L₁ ∧
  (∀ i j, AnalyticOnNhdSubmoduleCondition fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : submoduleAddSubmonoid g, CoreCondition (2 * L₁) γ.1 1 ∨ CoreCondition (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ submoduleInProof_11 g,
      polynomialMvPolynomial (sym v) y₀ • W (submoduleInProof_13 γ v) = (ε * polynomialMvPolynomial (sym (submoduleInProof_13 γ v)) y₀) • (den γ.1 (sym v) * W v)
def SpanBoundArithmeticActionCondition_2 : Prop := IntermediateFieldAnalyticAtCondition → SubmoduleSymCondition → IntermediateFieldInrSubmodule → CoreConditionIntermediateField → SymInrSubmoduleCondition_2 → SymSubmoduleCondition_2
def SpanBoundArithmeticActionCondition_3 : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ adjoinLeSubmodule g M, ∀ τ ∈ pNeEval g, ∀ c,
  spanBound M (arithmeticActionImpl γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * spanBound M τ c ^ (2 * n)
def SubmoduleMatrixSpanBoundCondition_2 : Prop := SiegelModularVarieties.submoduleMatrix_4 → SpanBoundArithmeticActionCondition_3
def M3Impl : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ c₀, ∀ v ∈ submoduleInProof_11 g, spanBound M (sym v) c₀ ≠ 0 → ∃ f : matrixInProof_34 g → toLexInProof g M,
  Function.Injective (fderiv ℂ (fun y p => matrixIdentity_3 M c₀ (sym y) (f p)) v)
def SubmoduleMatrixIdealCondition : Prop := NumberFieldIsCMCondition → SubmoduleSymCondition → M3Impl
def AlgebraicNumbersIsCMCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : IooCarrierCondition g (Option (toLexInProof g M)), SubmoduleMatrixCondition_25 U c₀ T
def LieSubringCondition : Prop := SiegelModularVarieties.submoduleMatrix_4 → IsCompactSpanBoundCondition → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → IdealCondition → SubmoduleSymCondition → M3Impl → AlgebraicNumbersIsCMCondition
def LieSubmoduleSubmoduleCondition_8 : Prop := ∀ g, ∀ τ ∈ pNeEval g, ∃ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 τ ∧ submoduleSubmodule 𝔩 τ = pNeEval g ∧ minpolyIdentity 𝔩 τ ≤ Fintype.card (matrixInProof_34 g)
def MatrixSpanBoundCondition_2 : Prop := LamAlgebraicNumbersCondition → NumberFieldIsCMCondition → IsOpenIsConnectedCondition_3 → IsOpenIsConnectedCondition_4 → SubmoduleOfRealCondition → LieSubmoduleSubmoduleCondition_8
def NumberFieldValuationCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (b : ℕ) (u : Pt g → ℂ) (c₀ : toLexInProof g M) (f : matrixInProof_34 g → toLexInProof g M), SpanBoundBddAevalIdentityData M b u →
  PolynomialMvPolynomialCondition_2 {v ∈ submoduleInProof_11 g | spanBound M (sym v) c₀ ≠ 0} (fun v p => matrixIdentity_3 M c₀ (sym v) (f p)) fun v => u (sym v) / spanBound M (sym v) c₀ ^ b
def SubmoduleMatrixSubmoduleCondition_3 : Prop := SiegelModularVarieties.submoduleMatrix_4 → LieVanishingIdealCondition → LieSubmoduleSubmoduleCondition_8 → NumberFieldValuationCondition
def NumberFieldValuationCondition_2 : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : submoduleInProof_9 g → ℂ), AnalyticOnNhdSubmoduleCondition F →
  (∀ γ ∈ adjoinLeSubmodule g M, ∀ v ∈ submoduleInProof_11 g, ∀ s : ℂ, spanBound M (sym (submoduleInProof_13 γ v)) = s • spanBound M (sym v) → aevalIdentity_3 M T (sym v) ≠ 0 →
    F (submoduleInProof_13 γ v) = s ^ k * F v) → SpanBoundBddAevalIdentityData M (k + 4 ^ g) fun τ => aevalIdentity_3 M T τ * F (isTranscendenceBasisEqTrdeg τ)
def SubmoduleMatrixMatrixCondition : Prop := SiegelModularVarieties.submoduleMatrix_4 → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → SubmoduleIdealConditionCondition_2 → NumberFieldValuationCondition_2
def MatrixSpanBoundCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : IooCarrierCondition g (Option (toLexInProof g M)), SubmoduleMatrixCondition_25 U c₀ T →
  ∀ f : matrixInProof_34 g → toLexInProof g M, ∃ 𝓜, MatrixSubalgebraSubmoduleSymData U (fun p => some (f p)) 𝓜 ∧ (∀ F, AnalyticOnNhdSubmoduleCondition F → F ∈ 𝓜) ∧
    (fun v => (spanBound M (sym v) c₀)⁻¹) ∈ 𝓜
def SubmoduleMatrixInlInrCondition : Prop := SiegelModularVarieties.submoduleMatrix_4 → NumberFieldIsCMCondition → inlInr_2 → SubmoduleSymCondition → SubalgebraSubmoduleCondition_4 → NumberFieldValuationCondition → NumberFieldValuationCondition_2 → MatrixSpanBoundCondition
def SubmoduleDenCondition_3 : Prop := ∀ (g : ℕ) (γ : submoduleAddSubmonoid g) (v z : submoduleInProof_9 g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (submoduleInProof_13 γ) v z) * den γ.1 (sym v) = sym z
def MatrixSubmoduleCondition_8 : Prop := U1Impl → SubmoduleSubalgebraSubringCondition → SubmoduleDenCondition_3
def MatrixSubmoduleCondition_17 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (f : matrixInProof_34 g → m) 𝓜, MatrixSubalgebraSubmoduleSymData U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : submoduleInProof_9 g → Pt g) (ι : submoduleInProof_9 g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (submoduleInProof_13 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (submoduleInProof_13 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, snocLast U 𝓜 v1 X G
def MatrixInjectiveCondition_2 : Prop := U1Impl → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → SubmoduleDenCondition_3 → MatrixSubmoduleCondition_17
def MatrixInjectiveCondition_5 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (f : matrixInProof_34 g → m) 𝓜, MatrixSubalgebraSubmoduleSymData U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, snocLast U 𝓜 v1 X G →
    ∃ C : submonoidMatrix U v1, C.f = f ∧ C.subgroupInProof_15 = G ∧ C.μ = 1
def InlInrSpanBoundCondition : Prop := U1Impl → SubmoduleSubalgebraSubringCondition → inlInr_2 → MatrixInjectiveCondition_5
def ClosureIsPreconnectedCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ c₀, ∀ v1 ∈ submoduleInProof_11 g, spanBound M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : IooCarrierCondition g (Option (toLexInProof g L))) (C : submonoidMatrix U v1) (f : matrixInProof_34 g → toLexInProof g M), U.Ω ⊆ submoduleInProof_11 g ∧
    ∀ v p, U.x v (C.f p) = matrixIdentity_3 M c₀ (sym v) (f p)
def InlInrSubringCondition : Prop := EtaleCoordinatesIsOpenCondition → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → SymSubmoduleCondition_2 → SpanBoundArithmeticActionCondition_3 → AlgebraicNumbersIsCMCondition → M3Impl → MatrixSpanBoundCondition → MatrixSubmoduleCondition_17 → MatrixInjectiveCondition_5 → ClosureIsPreconnectedCondition
def SubmoduleConditionUniformBounds_2 : Prop := EtaleCoordinatesIsOpenCondition → NumberFieldIsCMCondition → LieSubalgebraSubmoduleCondition → SpanBoundArithmeticActionCondition → ClosureIsPreconnectedCondition → SubmoduleSubmonoidMatrixCondition_9 → SiegelModularVarieties.SequenceOfBlowupsCondition

theorem locConn (overSpec : CoreConditionRingEquivCondition) (maxIdentity : EtaleCoordinatesIsOpenCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (a7 : LieVanishingIdealCondition) (loc : IsCompactSpanBoundCondition) (u1 : U1Impl) (j1Impl : LamAlgebraicNumbersCondition) (j2Impl : NumberFieldIsCMCondition)
    (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : IdealCondition) (coreInProof_32 : IsOpenIsConnectedCondition_3) (coreInProof_36 : IsOpenIsConnectedCondition_4) (coreInProof_44 : SubmoduleOfRealCondition) (n0 : inlInr_2) (coreInProof_60 : NormedAddCommGroupNormedSpace_7) (coreInProof_43 : SubmoduleSymCondition_4) (coreInProof_12 : AnalyticOnNhdUnivCondition_3)
    (coreInProof_53 : AnalyticOnNhdUnivCondition_2) (coreInProof_59 : IdealConditionSubmoduleCondition) (coreInProof_61 : IdealConditionIntermediateField) (coreInProof_42 : IntermediateFieldInrSubmodule) (coreInProof_46 : SymInrSubmoduleCondition) (coreInProof_62 : SymSubmoduleCondition) (coreInProof_54 : SpanBoundArithmeticActionCondition_2)
    (coreInProof_64 : SubmoduleMatrixSpanBoundCondition_2) (maxLeMaxRightMap : SubmoduleMatrixIdealCondition) (prodEqMul : LieSubringCondition) (full : MatrixSpanBoundCondition_2) (modelInProof : SubmoduleMatrixSubmoduleCondition_3) (sizeInProof : SubmoduleMatrixMatrixCondition) (lieInProof_5 : SubmoduleMatrixInlInrCondition)
    (symInProof_9 : MatrixSubmoduleCondition_8) (symInProof_14 : MatrixInjectiveCondition_2) (symInProof_13 : InlInrSpanBoundCondition) (conn : InlInrSubringCondition) : ClosureIsPreconnectedCondition ∧ AlgebraicNumbersIsCMCondition ∧ SubmoduleSymCondition :=
  have b := coreInProof_43 coreInProof_60
  have c := coreInProof_12 b
  have complexInProof_20 := prodEqMul a2 loc j2Impl exactsSubmoduleIdentity hValuationSubringGtPowerSeries c (maxLeMaxRightMap j2Impl c)
  ⟨conn maxIdentity j2Impl exactsSubmoduleIdentity (coreInProof_54 b c coreInProof_42 (coreInProof_46 overSpec j2Impl exactsSubmoduleIdentity b coreInProof_53) (coreInProof_62 b coreInProof_53)) (coreInProof_64 a2) complexInProof_20 (maxLeMaxRightMap j2Impl c)
    (lieInProof_5 a2 j2Impl n0 c (coreInProof_59 hValuationSubringGtPowerSeries) (modelInProof a2 a7 (full j1Impl j2Impl coreInProof_32 coreInProof_36 coreInProof_44)) (sizeInProof a2 j2Impl exactsSubmoduleIdentity (coreInProof_61 j2Impl hValuationSubringGtPowerSeries)))
    (symInProof_14 u1 j2Impl exactsSubmoduleIdentity (symInProof_9 u1 exactsSubmoduleIdentity)) (symInProof_13 u1 exactsSubmoduleIdentity n0), complexInProof_20, c⟩
end SiegelModularVarieties.SequenceOfBlowupsCondition
