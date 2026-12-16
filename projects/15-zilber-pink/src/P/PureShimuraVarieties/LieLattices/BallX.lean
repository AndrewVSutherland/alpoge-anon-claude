import P.PureShimuraVarieties.LieLattices.UY
import P.SiegelModularVarieties.AnalyticGerms.AnalyticAtGerm

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open Matrix Complex Filter Topology PureShimura.Dt
variable (D : Dt)

def colIdentity (R : Type) [CommRing R] (x x' : MatrixMvPolynomialCondition D.n R) : MatrixMvPolynomialCondition D.n R := ad D.L R x *ᵥ x'
def IsUnitCondition {R : Type} [CommRing R] (g : FlipCondition D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def ComapIdentitySubmoduleCondition (g : FlipCondition D.n ℂ) (x y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ D.natDegreeNeEval_2 y *ᵥ (comapIdentity y - g *ᵥ comapIdentity x) = comapIdentity y - g *ᵥ comapIdentity x
def polynomialMvPolynomial (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev submoduleInProof_4 (n : ℕ) := Fin n → Fin n → ℂ

def EqvSymCondition : Prop := ∀ D : Dt, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.subringInProof_7 (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : MatrixMvPolynomialCondition D.n ℝ, IsUnitCondition D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def SubfieldCountableCondition : Prop := ∀ D : Dt, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → IsUnitCondition D (D.e2 Z)) ∧
  (∀ (a : D.IsCompactIndLinearIndependentYData) z z', D.e2 (a.subringExt (z + z')) = D.e2 (a.subringExt z) * D.e2 (a.subringExt z')) ∧ ∀ x ∈ D.X, IsUnitCondition D (polynomialMvPolynomial D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : FlipCondition D.n ℝ, D.DifferentiableOnIccCondition (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, IsUnitCondition D g → ComapIdentitySubmoduleCondition D g x y →
      (∀ y', ComapIdentitySubmoduleCondition D g x y' → y' = y) ∧ (∀ g' y', IsUnitCondition D g' → (ComapIdentitySubmoduleCondition D g' y y' ↔ ComapIdentitySubmoduleCondition D (g' * g) x y')) ∧
      ∀ v, D.DifferentiableOnIccCondition v y ↔ D.DifferentiableOnIccCondition (g⁻¹ * v * g) x
def NumberFieldSubmoduleCondition : Prop := ∀ D : Dt, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : submoduleInProof_4 D.n → MatrixMvPolynomialCondition D.n ℂ, AnalyticAt ℂ Φ (1 : FlipCondition D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : FlipCondition D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : FlipCondition D.n ℂ), IsUnitCondition D g → ∃ y ∈ O, ComapIdentitySubmoduleCondition D g y₁ y ∧ D.co y₀ y = Φ g
def IsProbabilityMeasureCondition : Prop := EqvSymCondition → SubfieldCountableCondition → NumberFieldSubmoduleCondition
def SubringExtCondition : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    ComapIdentitySubmoduleCondition D (D.e2 (a.subringExt p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    ComapIdentitySubmoduleCondition D (D.e2 (a.subringExt p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → ComapIdentitySubmoduleCondition D (D.e2 (a.subringExt p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def SubringSubringExtCondition : Prop := EqvSymCondition → SubfieldCountableCondition → NumberFieldSubmoduleCondition → SubringExtCondition
def subringSubringExt {D : Dt} (a : D.IsCompactIndLinearIndependentYData) (B : ℝ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.subringInProof_7 (a.subringExt fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def AnalyticOnNhdMetricCondition : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData), ∃ B, a.set ⊆ subringSubringExt a B
def AnalyticOnNhdMetricCondition_2 : Prop := BaseCondition fun D M κ _ θ => ∀ a : D.IsCompactIndLinearIndependentYData, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × MatrixMvPolynomialCondition D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.subringInProof_7 (a.subringExt z) x y →
      SiegelModularVarieties.IdealIndRenameBindData (Θ (fun j => SiegelModularVarieties.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def onePosMvPolynomial : Prop := SiegelModularVarieties.CountImpl.ClosureAnalyticAtCondition → SiegelModularVarieties.F.ModelClosedConditionCondition → SubfieldCountableCondition → NumberFieldSubmoduleCondition → SubringExtCondition → AnalyticOnNhdMetricCondition → AnalyticOnNhdMetricCondition_2 → IsAlgClosedIdealCondition

def UltrafilterFilterCondition_3 : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure filterPadicAlgCl (W : ℤ → CoeffConstantZeroCondition D.n) : Prop where
  anti : Antitone W
  topIdentity : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  colIdentity : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, colIdentity D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x' = 0
structure InjInjectivePadicValNatData (W : ℤ → CoeffConstantZeroCondition D.n) (y H : MatrixMvPolynomialCondition D.n ℝ) (f : ℤ →₀ MatrixMvPolynomialCondition D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  grImpl : ∀ b, ∀ x ∈ submoduleInProof_2 (W b), colIdentity D ℝ H x - (b : ℝ) • x ∈ submoduleInProof_2 (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, colIdentity D ℝ H (f b) = (b : ℝ) • f b
def UltrafilterFilterCondition : Prop := ∀ (D : Dt) P (c : ℝ) (𝒰 : Ultrafilter (MatrixMvPolynomialCondition D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.KillingFormToSubmoduleCondition P c y) →
  ∃ W y₁ H f, filterPadicAlgCl D W ∧ InjInjectivePadicValNatData D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ submoduleInProof_2 (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def MatrixColIdentityCondition : Prop := SiegelModularVarieties.matrixInProof_59 → EqvSymCondition → SubfieldCountableCondition → NumberFieldSubmoduleCondition → UltrafilterFilterCondition_3 → UltrafilterFilterCondition
structure ColIdentityBallData (y : MatrixMvPolynomialCondition D.n ℝ) {ι : Type} [Fintype ι] (e : ι → MatrixMvPolynomialCondition D.n ℝ) : Prop where
  mvPolynomialNeAeval : ∀ i j, colIdentity D ℝ (e i) (e j) = 0 ∧ (i ≠ j → colIdentity D ℝ (e i) (polynomialMvPolynomial D y *ᵥ e j) = 0)
  sumMemSubmodule_2 : ∀ i, colIdentity D ℝ (y - ∑ j, (e j + polynomialMvPolynomial D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, colIdentity D ℝ (colIdentity D ℝ (e i) (polynomialMvPolynomial D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, polynomialMvPolynomial D y *ᵥ e i) ^ 3 = 0
def IsDomainFiniteTypeCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → MatrixMvPolynomialCondition D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ ColIdentityBallData D y e ∧ H = ∑ i, (-2 * l i) • colIdentity D ℝ (e i) (polynomialMvPolynomial D y *ᵥ e i)
def ColIdentityCondition : Prop := ∀ (D : Dt) (ι : Type) [Fintype ι] (e : ι → MatrixMvPolynomialCondition D.n ℝ), ∀ y ∈ D.X, ColIdentityBallData D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, colIdentity D ℝ ((-4 : ℝ) • colIdentity D ℝ (e i) (polynomialMvPolynomial D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → colIdentity D ℝ (e i) x ≠ 0)
def SubringComapIdentityCondition : Prop := ∀ (D : Dt) (ι : Type) [Fintype ι] (e : ι → MatrixMvPolynomialCondition D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, ColIdentityBallData D y e →
  (∀ i, 0 < t i) → D.subringInProof_7 (I • comapIdentity (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • polynomialMvPolynomial D y *ᵥ e i))
def top {D : Dt} (f : ℤ →₀ MatrixMvPolynomialCondition D.n ℝ) (b : ℤ) : MatrixMvPolynomialCondition D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def MatrixPosDefCondition_3 : Prop := ∀ (D : Dt) W y H f, filterPadicAlgCl D W → InjInjectivePadicValNatData D W y H f → ∃ (U : ℤ → CoeffConstantZeroCondition D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, colIdentity D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ submoduleInProof_2 (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, colIdentity D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ submoduleInProof_2 (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ submoduleInProof_2 (U 1), ‖Y'‖ < η → ∃ y', D.subringInProof_7 (I • comapIdentity (Y + Y')) y y'
def LinearIndependentCondition_4 : Prop := SubfieldCountableCondition → IsDomainFiniteTypeCondition → ColIdentityCondition → SubringComapIdentityCondition → MatrixPosDefCondition_3
def BallCondition_13 : Prop := EqvSymCondition → SubfieldCountableCondition → NumberFieldSubmoduleCondition → UltrafilterFilterCondition → IsDomainFiniteTypeCondition → SubringComapIdentityCondition → MatrixPosDefCondition_3 → ∀ (D : Dt) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.IsCompactIndLinearIndependentYData) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.KillingFormToSubmoduleCondition P c y → ∃ a ∈ 𝒞, y ∈ subringSubringExt a B

def PtsMatrixCondition : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end PureShimura.N
