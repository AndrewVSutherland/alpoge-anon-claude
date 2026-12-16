import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAnalyticAt
import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.Dt PureShimura.H
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5 totalDegreeEqAeval)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)

def BaseCondition_4 (P : ∀ (D : Dt) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : Dt) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.subringInProof_4 3 k fun y => θ y i) → P D κ θ 𝒯 k
def MatrixSubmoduleCondition_2 : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set →
  ‖arithmeticAction γ y‖ ≤ C * (1 + ‖y‖)
def SubringSubCondition_3 : Prop := ∀ (D : Dt) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (a : D.IsCompactIndLinearIndependentYData), 0 < M →
  (∀ i, D.subringInProof_4 M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def CanonicalHeightsSubMembership_4 : Prop := SubringSubCondition_3 → MatrixSubmoduleCondition_2 → BaseExpCondition
def CanonicalHeightsSubMembership_3 : Prop := F.CanonicalHeightsImpl → SubMembershipArithmeticAction_2 → MatrixSubmoduleCondition_2 → BaseExpCondition → TotalDegreeIdealCondition
def supportMonomialSubalgebraCondition_2 : Prop := ∀ D : Dt, ∃ (e : ℕ) (u : D.subMembership 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.subMembership 3, cardEqT D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def SubmoduleSubmoduleAnalyticAt : Prop := ∀ (D : Dt) U y₁, D.SubSubmoduleCondition U y₁ → ∀ y ∈ D.submoduleSubmodule U y₁, ∃ t, StarCastGtCondition D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.submoduleSubmodule U y₁, t *ᵥ x ∈ D.submoduleSubmodule U y₁
def AnalyticAtFderivCondition_4 : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D) t, StarCastGtCondition D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.castGt (t.map ofReal) (c.pt v) = 1
def mvPolynomialIffEval {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) {s i ρ ρ' : ℕ} (g : Fin ρ → FlipCondition D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : ColDetAbsoluteValueColData s i ≃ Fin ρ ⊕ Fin ρ') (z : CsImpl s → CsImpl c.N) (μ : ColDetAbsoluteValueColData s i) : CsImpl s → ℂ :=
  Sum.elim (fun a w => D.castGt (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def IsAlgClosedRangeCondition : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D) U y₁, D.SubSubmoduleCondition U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → FlipCondition D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.submoduleSubmodule U y₁, ∑ a, b a * D.castGt (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : ColDetAbsoluteValueColData s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.submoduleSubmodule U y₁, ∃ t, StarCastGtCondition D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.submoduleSubmodule U y₁) → 1 ≤ x →
      (∀ j, FrameValuationCondition A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖pderivDivisibility A (mvPolynomialIffEval c g P σ z) w‖ ^ 2 ≤ C * cardEqT D y * x ^ e
def ballInProof_2 : Prop := BaseCondition_4 fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3,
  castSubsemiringDep D θ 𝒯 y * ((1 + ‖arithmeticAction γ y‖) * (1 + ‖θ y‖ ^ 2 * cardEqT D y ^ k)) ^ c ≤ C
def ballInProof_4 : Prop := BaseCondition_4 fun D κ _ θ 𝒯 _ => ∀ (c : MatrixIsOpenConvexIsConnectedData D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, StarCastGtCondition D t →
  r = ε * castSubsemiringDep D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def SubmoduleInrInlCondition : Prop := BaseCondition_4 fun D κ _ θ 𝒯 _ => ∀ (c : MatrixIsOpenConvexIsConnectedData D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, StarCastGtCondition D t →
  ∃ (α : FlipCondition D.n ℚ) (i₀ : κ), SubalgebraEndFilterRelData D q α ∧ (∀ j, ‖totalDegreeEqAeval θ i₀ (valuationStrictBound D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : CsImpl s → Fin s → CsImpl s) (v : CsImpl s → CsImpl c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, FrameValuationCondition A i (fun w' => totalDegreeEqAeval θ i₀ (valuationStrictBound D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, FrameValuationCondition A i (fun w' => v w' j - v₁ j) w x') ∧ castSubsemiringDep D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def CardAlgOfSizeCondition : Prop := BaseCondition fun D _ κ _ θ => ∀ (c : MatrixIsOpenConvexIsConnectedData D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (totalDegreeEqAeval θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (totalDegreeEqAeval θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (totalDegreeEqAeval θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ x = u) → totalDegreeEqAeval θ c₀ (c.pt (ψ u)) = u
def BaseConditionAnalyticAtCondition : Prop := BaseCondition fun D _ κ _ θ => ∀ (c : MatrixIsOpenConvexIsConnectedData D) s (η : κ → ℂ) (I : Fin s → κ) (z : CsImpl s → CsImpl c.N) c₁, ∀ p ∈ D.X, MvPolynomialMemEvalIsPrimeData η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → mvPowerSeries_2 η I (fun w => totalDegreeEqAeval θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.SubSubmoduleCondition U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.submoduleSubmodule U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → FlipCondition D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.castGt (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.submoduleSubmodule U p, ∑ a, b a * D.castGt (g a) x = 0
section
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (M : ℕ) {a : ℕ} (𝒜 : Fin a → FlipCondition D.n ℚ)
def subringMembership (c₀ : Fin (C.r M)) (x : MatrixMvPolynomialCondition D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (totalDegreeEqAeval (C.θ M) c₀ x) fun j => totalDegreeEqAeval (C.θ 3) j.2.1 (valuationStrictBound D (𝒜 j.1) x) j.2.2
def MatrixZModCondition : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, SubalgebraEndFilterRelData D q (𝒜 i) ∧ SubalgebraEndFilterRelData D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.subMembership M, ∃ δ ∈ D.subMembership 3, 𝒜 i * algebraMapIffMul γ = algebraMapIffMul δ * 𝒜 i
end
def IsDomainIsIntegrallyClosedCondition : Prop := ∀ (D : Dt) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → MatrixZModCondition M 𝒜) ∧ ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i
def FiniteDimensionalFinrankCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M a (𝒜 : Fin a → FlipCondition D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, MatrixZModCondition M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.SrcTgtCoreConditionToRData σ x x' u → expSym M (u M) 1 → ∀ c₀ j, σ (subringMembership C M 𝒜 c₀ x j) = subringMembership C M 𝒜 c₀ x' j
def SubringSubCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M a (𝒜 : Fin a → FlipCondition D.n ℚ) c₀, MatrixZModCondition M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ Yv (subringMembership C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ subringMembership C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (totalDegreeEqAeval (C.θ 3) c₁ p))) (subringMembership C M 𝒜 c₀ p j)
def PrimeOddCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.subMembership 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ notInPrime C x O → C.θ M x c₀ ≠ 0 → C.θ M (arithmeticAction γ x) c₀ ≠ 0 →
    (∀ b, totalDegreeEqAeval (C.θ M) c₀ x b ∈ O ∧ O.valuation (totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction γ x) b - totalDegreeEqAeval (C.θ M) c₀ x b) < 1) → γ ∈ D.subMembership M
def IsIntegralComapCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M a (𝒜 : Fin a → FlipCondition D.n ℚ), MatrixZModCondition M 𝒜 → ∃ c : ℕ,
  ∀ y (k : snocLast) [NumberField k] (R : ℝ), C.subalgebraInProof k y → ToMultisetCondition C k y R → ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : snocLast) (_ : NumberField k'), (∀ j, subringMembership C M 𝒜 c₀ x j ∈ k') ∧
      OptimalSubvarieties.ThetaGaloisOrbits.logDiscr_2 k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def AlgebraicNumbersCondition_4 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ MatrixZModCondition M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ MvPolynomialMemEvalIsPrimeData (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    MvPolynomialEvalCondition_26 (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def AnaConditionCondition : Prop := SubmoduleIsConnectedCondition → MinpolyIdentityPderivDivisibility → ValuationConditionSubCondition → MonodromyFramework.BasisDifferentiableCondition → MonodromyFramework.CharZeroCardCondition → AutomorphicForms.BasisAevalIdentityCondition → AutomorphicForms.SubalgebraCastGtCondition → F.CanonicalHeightsImpl → OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2 → supportMonomialSubalgebraCondition_2 → AnalyticAtFderivCondition_4 → IsAlgClosedRangeCondition → ballInProof_2 → SubmoduleInrInlCondition →
  CardAlgOfSizeCondition → BaseConditionAnalyticAtCondition → IsDomainIsIntegrallyClosedCondition → SubringSubCondition → AlgebraicNumbersCondition_4
def SubmoduleFieldHscalarCondition : Prop := OptimalSubvarieties.SubringCharZeroCondition_2 → OptimalSubvarieties.ThetaGaloisOrbits.submoduleField → SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3 → ThetaFunctions.hscalarImpl → IdealIdentityAlgebraicNumbers → AlgebraicNumbersCondition_4 → SubringSubCondition → IsIntegralComapCondition → ∀ S, NumberFieldSubalgebraCondition S

end PureShimura.Z
