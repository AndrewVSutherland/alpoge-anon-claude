import P.PureShimuraVarieties.LieLattices.BallX
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra
import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.LieLattices.SymFderiv
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties (IdealIndRenameBindData ex)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof zilberPinkHeightsIdentity AnalyticOnNhdMatrixCondition matrixInProof_35 PolynomialMvPolynomialCondition_2)

section
variable (D : Dt)
def adjoinEqA (γ : memPts D.n) : FlipCondition D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def StarCastGtCondition (g : FlipCondition D.n ℝ) : Prop := N.IsUnitCondition D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def kroneckerMapEqTrace (x : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def cardEqT (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := ‖D.castGt (kroneckerMapEqTrace D y) y‖
def Bd (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * cardEqT D y ^ k ≤ C
def idealInProof (γ : memPts D.n) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := f (arithmeticAction γ y) / D.castGt (adjoinEqA D γ) y ^ k
def LinearIndependentEvalCondition (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := ∀ (a : D.IsCompactIndLinearIndependentYData), ∀ x ∈ D.X, ∀ j (y : ℝ → MatrixMvPolynomialCondition D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.subringInProof_7 (a.subringExt (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.castGt (D.e2 (a.subringExt (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def SubmoduleCondition (a : D.IsCompactIndLinearIndependentYData) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x y → ε * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ k ≤ ‖f y‖
structure MemTriSubalgebraGtAtTopData (a : D.IsCompactIndLinearIndependentYData) (x h : MatrixMvPolynomialCondition D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  triImpl : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  subalgebraGt : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => isAdicCompleteIdeal (zeroLocusGt (a.N j)))
end

def BasisAevalIdentityCondition : Prop := ∀ D : Dt,
  (∀ g, N.IsUnitCondition D g → ∀ x ∈ D.X, ∀ y, N.ComapIdentitySubmoduleCondition D g x y → D.castGt g x ≠ 0 ∧ (∀ g', D.castGt (g' * g) x = D.castGt g' y * D.castGt g x) ∧
    cardEqT D y * ‖D.castGt g x‖ ^ 2 = ‖D.castGt (kroneckerMapEqTrace D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, StarCastGtCondition D g → StarCastGtCondition D g⁻¹ ∧ ∀ y ∈ D.X, N.ComapIdentitySubmoduleCondition D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → StarCastGtCondition D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → cardEqT D x * cardEqT D y < ‖D.castGt (kroneckerMapEqTrace D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < cardEqT D y ∧ cardEqT D y ≤ 1 ∧ ‖y‖ * cardEqT D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * cardEqT D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, StarCastGtCondition D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def MapsToAnalyticOnNhdCondition : Prop := ∀ (D : Dt) (β : ℂ → MatrixMvPolynomialCondition D.n ℝ), Set.MapsTo β HsInProof D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) HsInProof → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ HsInProof, ‖β u‖ ≤ C * zilberPinkHeightsIdentity u ^ c
def UltrafilterFilterCondition_2 : Prop := ∀ (D : Dt) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (MatrixMvPolynomialCondition D.n ℝ)), 0 < c → D.SubSubmoduleCondition U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.submoduleSubmodule U y₁ ∧ D.KillingFormToSubmoduleCondition P c y) → ∃ (a b : D.IsCompactIndLinearIndependentYData) (x₀ h : MatrixMvPolynomialCondition D.n ℝ), MemTriSubalgebraGtAtTopData b x₀ h ∧
    (∀ j, zeroLocusGt (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ isAdicCompleteIdeal (zeroLocusGt (a.N j)) = isAdicCompleteIdeal (zeroLocusGt (a.N j))) ∧ a.K ⊆ D.submoduleSubmodule U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.submoduleSubmodule U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.subringInProof_7 (a.subringExt fun j => I * t j) x y
def MinpolyIdentitySliceCondition : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData) U x₀, D.SubSubmoduleCondition U x₀ → (∀ j, zeroLocusGt (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ),
  a.m + k = D.minpolyIdentity U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.submoduleSubmodule U x₀ → D.subringInProof_7 (a.subringExt z) x y → y ∈ D.submoduleSubmodule U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.submoduleSubmodule U x₀] x₀, ∃ p ∈ O,
    N.ComapIdentitySubmoduleCondition D (D.e2 (a.subringExt p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def submoduleInProof_10 : Prop := ∀ (D : Dt) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : FlipCondition D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.castGt g y ≠ 0) ∧ ∀ f ∈ D.castGtDet, ∃ E : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.subringInProof_4 M k (E k) ∧ Bd D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.subMembership M => f (arithmeticAction γ.1 y) / D.castGt (g * adjoinEqA D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.castGt g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.subMembership M, arithmeticAction γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (cardEqT D y * cardEqT D y₁) ^ k) atTop (𝓝 0)
def AtTopDetCondition : Prop := ∀ (D : Dt) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.castGtDet) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.natDegreeNeEval_2 y) * G y * D.natDegreeNeEval_2 D.y₀ = 0 ∧
    ∀ γ ∈ D.subMembership M, G (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k • (adjoinEqA D γ * G y)
def CastGtCardCondition : Prop := ∀ (D : Dt) (ι : Type) (g : ι → FlipCondition D.n ℂ) (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.OpensDifferentiableAtToMulData (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.castGt (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.castGt (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.castGt (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.castGt (g i) y ^ k) ∈ D.castGtDet ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.castGt (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.castGt (g i) y ^ k‖ ≤ ε
def SubringExtCastGtCondition : Prop := ∀ (D : Dt) (b : D.IsCompactIndLinearIndependentYData) x₀ h, MemTriSubalgebraGtAtTopData b x₀ h → ∃ (g : FlipCondition D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.natDegreeNeEval_2 D.y₀ * g * D.e2 (b.subringExt z) = D.natDegreeNeEval_2 D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.castGt (g * adjoinEqA D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ (φ = fun x => D.castGt (g * adjoinEqA D γ) x.1) ∧ ‖D.castGt (g * adjoinEqA D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def SubmoduleSubmoduleSubringCondition : Prop := ∀ (D : Dt) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.SubSubmoduleCondition U y₁ → ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧
  (∀ y ∈ D.submoduleSubmodule U y₁, D.KillingFormToSubmoduleCondition P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.submoduleSubmodule U y₁ ∧ (∀ j, zeroLocusGt (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.subringInProof_4 M k f ∧ SubmoduleCondition a k f
def SubalgebraCastGtCondition : Prop := ∀ D : Dt, (∃ 𝓜 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.castGtDet) ∧ (∀ g, D.castGt g ∈ D.castGtDet) ∧
  ∀ γ k f, ArithmeticActionCondition_2 D.L D.y₀ γ → (f ∈ D.castGtDet → idealInProof D γ k f ∈ D.castGtDet) ∧ (∀ M, D.subringInProof_4 M k f → D.subringInProof_4 M k (idealInProof D γ k f)) ∧
    (Bd D k f → Bd D k (idealInProof D γ k f))
def IsCompactIsOpenCondition : Prop := ∀ (D : Dt) (M : ℕ) (a : D.IsCompactIndLinearIndependentYData) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.subringInProof_7 (a.subringExt z) x y) ∧
  ∀ k f, D.subringInProof_4 M k f → ∃ Θ : (Fin a.m → ℂ) × MatrixMvPolynomialCondition D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.subringInProof_7 (a.subringExt z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.castGt (D.e2 (a.subringExt z)) x ^ k = f y) ∧
    (LinearIndependentEvalCondition D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def ComputableUniformlyCondition : Prop := ∀ (D : Dt) k f, 0 < k → Bd D k f → LinearIndependentEvalCondition D k f

end PureShimura.AutomorphicForms
