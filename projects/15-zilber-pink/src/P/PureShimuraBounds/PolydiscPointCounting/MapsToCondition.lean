import P.PureShimuraBounds.PolydiscPointCounting.AnalyticOnNhdTail
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt
import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExtFderiv

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting
open PureShimura PureShimura.Dt Matrix MvPolynomial Complex Filter Topology
open scoped Real

def SubmoduleCardCondition_13 {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 J)) (K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (MaxSynthPendingDepthDifferentiableTheory.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = submoduleInProof_39 a ∧ ∀ i, SiegelOptimalBounds.StdElimCondition L b fun t => g (z t) i
def MatrixDimContainsSpecialLinear : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → matrixDim n q) G' T (κ : PrimrecConstCondition n), ContainsSpecialLinearImpl R → m ≤ R → PrimrecPredEncCondition R (RangeIsAlgClosedCondition 1000 a) f →
  (∀ i, ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition 1000 a) (f · i)) → distLeAdd R G G' T → EvenAevalIdentityValuationData R (fun z => Fin.append (f (eeImpl z)) (eeImpl z)) G → κ.det ≠ 0 →
  (∀ i k, valuationSubringInProof R (matrixInProof_55 (3 / 4) a) (fun z => f (eeImpl z)) fun z => ((G z)ᵀ * κ * G z : PrimrecConstCondition q) i k) →
  SubmoduleCardCondition_13 (fun z => Sum.elim (f (eeImpl z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def finrankEqSubmodule (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : Dt)
def isSaturatedComapDistinct (y : MatrixMvPolynomialCondition D.n ℝ) (e : MatrixMvPolynomialCondition D.n ℂ) : ℝ := (star e ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ e).re
structure MatrixMvPolynomialMatrixZeroLocus (b : ℕ) : Prop where
  smImpl : ContainsSpecialLinearImpl b ∧ MatrixDerivationCondition D.L b
  subringInProof_42 : ∀ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  injectivePolynomial : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, isSaturatedComapDistinct D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * isSaturatedComapDistinct D y (D.pm y *ᵥ e)
structure matrixInProof_61 (K : GaloisActionOnPoints.HasDerivAtCondition D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  fromBlocksIdentity : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (finrankEqSubmodule b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : FlipCondition D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.ofRealIdentity_2 D.y₀ = 0 ∧
    Ψ * ((isKillingDistinct D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.natDegreeNeEval_2 D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def dualNumber {q : ℕ} (S₀ : PrimrecConstCondition q) (S₁ : matrixDim q D.n) (y : MatrixMvPolynomialCondition D.n ℝ) (G : matrixDim D.n q) : Prop := S₁ * D.natDegreeNeEval_2 D.y₀ = S₁ ∧
  (∀ v, D.natDegreeNeEval_2 y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure castInProof_2 (M : ℕ) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (MatrixMvPolynomialCondition D.n ℝ))
    (ψ : MatrixMvPolynomialCondition D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, GaloisActionOnPoints.AnalyticAtCondition_2 D (ψ · i) y
  inv : ∀ γ ∈ D.subMembership M, ∀ y ∈ O, arithmeticAction γ y ∈ O ∧ ψ (arithmeticAction γ y) = ψ y
  polynomialMvPolynomial : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, MvPolynomialAevalCondition_8 ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  isOpenMemTarget : ∀ y ∈ O, ∃ γ ∈ D.subMembership M, ‖arithmeticAction γ y‖ ≤ finrankEqSubmodule b ‖ψ y‖
structure frameInProof (M b : ℕ) {r q : ℕ} (O : Set (MatrixMvPolynomialCondition D.n ℝ)) (ψ : MatrixMvPolynomialCondition D.n ℝ → V r) (G : MatrixMvPolynomialCondition D.n ℝ → matrixDim D.n q) (G' : MatrixMvPolynomialCondition D.n ℝ → matrixDim q D.n)
    (S₀ : PrimrecConstCondition q) (S₁ : matrixDim q D.n) : Prop where
  differentiableAtGtTop : q ≤ b ∧ ∀ y ∈ O, ∀ i k, GaloisActionOnPoints.AnalyticAtCondition_2 D (G · i k) y ∧ GaloisActionOnPoints.AnalyticAtCondition_2 D (G' · k i) y
  inv : ∀ γ ∈ D.subMembership M, (AutomorphicForms.adjoinEqA D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (arithmeticAction γ y) = AutomorphicForms.adjoinEqA D γ * G y ∧ G' (arithmeticAction γ y) * AutomorphicForms.adjoinEqA D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ dualNumber D S₀ S₁ y (G y)
  aevalEqPolynomial : ∃ Ω : Fin r → FlipCondition q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → MatrixMvPolynomialCondition D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : matrixDim D.n q) i k
  idealIdentity : ∃ Γ : FlipCondition q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * isKillingDistinct D.L ℂ * G y = Γ.map (eval (ψ y))
  grImpl : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ finrankEqSubmodule b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ finrankEqSubmodule b (‖y‖ + ‖ψ y‖)
def InsertRangeCondition (M : ℕ) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (MatrixMvPolynomialCondition D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : MatrixMvPolynomialCondition D.n ℝ → V r) (G : _ → matrixDim D.n q), ∃ G' S₀ S₁,
    castInProof_2 D M θ ζ b O ψ ∧ frameInProof D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def PderivGtCondition (M : ℕ) (y : V a → MatrixMvPolynomialCondition D.n ℝ) (T : Fin a → memPts D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (matrixInProof_55 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (matrixInProof_55 1 a) ∧
    ∀ j, T j ∈ D.subMembership M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ matrixInProof_55 1 a, y (z + Pi.single j 1) = arithmeticAction (T j) (y z)
def subringExt (N : Fin a → MatrixMvPolynomialCondition D.n ℚ) (z : V a) : MatrixMvPolynomialCondition D.n ℂ := ∑ j, z j • comapIdentity (isAdicCompleteIdeal (N j))
def ConeConditionCastAddCondition (R : ℕ) (N : Fin a → MatrixMvPolynomialCondition D.n ℚ) : Prop := a ≤ R ∧ subalgebraInProof_3 R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def ElimInrCondition_2 (e : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.subringInProof_7 (w • comapIdentity e) x y
def ConstVarSaturationData {K : Type} [Field K] (e h f : MatrixMvPolynomialCondition D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def DetSubmoduleCondition (h : MatrixMvPolynomialCondition D.n ℝ) (l : ℤ) (w : MatrixMvPolynomialCondition D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def subringInProof_35 (R : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : FlipCondition D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, SiegelModularVarieties.submoduleInProof_3 (1 / R) ((SiegelModularVarieties.matrixInProof_33 P)ᵀ * D.summableGtExp y * SiegelModularVarieties.matrixInProof_33 P) χ
end

def SubringMatrixCondition_3 : Prop := BaseCondition fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), castInProof_2 D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (RangeIsAlgClosedCondition 1000 a) → Set.MapsTo g (RangeIsAlgClosedCondition 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, PderivGtCondition M y T ∧ y 0 = y₁ ∧ ∀ z ∈ matrixInProof_55 1 a, y z ∈ O ∧ ψ (y z) = g (eeImpl z)
def MatrixAnalyticOnNhdCondition : Prop := ∀ (D : Dt) M R a (y : V a → MatrixMvPolynomialCondition D.n ℝ) T, MatrixMvPolynomialMatrixZeroLocus D R → a ≤ R → PderivGtCondition M y T → ‖y 0‖ ≤ R → ∃ N, ConeConditionCastAddCondition (A 1 R) N ∧
  (∀ j, AutomorphicForms.adjoinEqA D (T j) = D.e2 (comapIdentity (isAdicCompleteIdeal (N j))) ∧ subringMvPolynomial (A 1 R) (T j)) ∧ ∀ z ∈ matrixInProof_55 (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def MatrixPosDefCondition_3 : Prop := ∀ (D : Dt) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.subringInProof_7 (w • comapIdentity e) x y) → ElimInrCondition_2 e
def MvPolynomialMonicCondition_2 : Prop := ∀ (D : Dt) M R R' a q (y : V a → MatrixMvPolynomialCondition D.n ℝ) T N (G : _ → matrixDim D.n q) G' S₀ S₁, MatrixMvPolynomialMatrixZeroLocus D R → PderivGtCondition M y T → ‖y 0‖ ≤ R → ConeConditionCastAddCondition R N →
  (∀ j, AutomorphicForms.adjoinEqA D (T j) = D.e2 (comapIdentity (isAdicCompleteIdeal (N j)))) → distLeAdd R' G G' (fun j => AutomorphicForms.adjoinEqA D (T j)) →
  (∀ z ∈ matrixInProof_55 (3 / 4) a, dualNumber D S₀ S₁ (y z) (G z)) → (∀ j, ElimInrCondition_2 (isAdicCompleteIdeal (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.subringInProof_7 (subringExt N fun j => I * (z j).im) x (y z)
def submoduleMatrix_9 : Prop := ∀ (D : Dt) R e, MatrixMvPolynomialMatrixZeroLocus D R → ad D.L ℝ e ^ 3 = 0 → ElimInrCondition_2 e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.subringInProof_7 ((I * t) • comapIdentity e) x y →
  (∀ v, isSaturatedComapDistinct D y (D.pm y *ᵥ D.e2 ((I * t) • comapIdentity e) *ᵥ v) ≤ R * isSaturatedComapDistinct D x v) ∧ t ^ 2 * isSaturatedComapDistinct D y (comapIdentity e) ≤ A 1 R
def matrixInProof_59 : Prop := ∀ (D : Dt) (R : ℕ) (e h f y : MatrixMvPolynomialCondition D.n ℝ) (t : ℝ), ContainsSpecialLinearImpl R → MatrixDerivationCondition D.L R → y ∈ pts D.L → ConstVarSaturationData e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, isSaturatedComapDistinct D y (D.pm y *ᵥ D.e2 ((I * t) • comapIdentity e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, DetSubmoduleCondition h l w → isSaturatedComapDistinct D y (comapIdentity w) * (1 + t) ^ l ≤ iteratedTower 4 R * ‖w‖ ^ 2
def subgroupSubalgebra : Prop := ∀ (D : Dt) (e h f : MatrixMvPolynomialCondition D.n ℝ), ConstVarSaturationData e h f → ElimInrCondition_2 e → ∀ x ∈ D.X, ∃ w₁ w₂, DetSubmoduleCondition h 1 w₁ ∧ DetSubmoduleCondition h 2 w₂ ∧
  ∀ u y, DetSubmoduleCondition h 2 u → D.subringInProof_7 (I • comapIdentity u) x y → PureShimura.N.polynomialMvPolynomial D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def ColIdentityCondition : Prop := ∀ (D : Dt) R a (N : Fin a → MatrixMvPolynomialCondition D.n ℚ), ContainsSpecialLinearImpl R → MatrixDerivationCondition D.L R → ConeConditionCastAddCondition R N → (∀ j, ElimInrCondition_2 (isAdicCompleteIdeal (N j))) →
  ∃ (h f : Fin a → MatrixMvPolynomialCondition D.n ℚ) (P : FlipCondition D.n ℤ) (l : Fin a → Fin D.n → ℤ), subalgebraInProof_3 (A 1 R) (Matrix.of h) ∧ subalgebraInProof_3 (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, ConstVarSaturationData (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, DetSubmoduleCondition (isAdicCompleteIdeal (h k)) 2 (isAdicCompleteIdeal (N j))) ∧ (∀ j, DetSubmoduleCondition (isAdicCompleteIdeal (h k)) 0 (isAdicCompleteIdeal (h j))) ∧
        ∀ i, DetSubmoduleCondition (isAdicCompleteIdeal (h k)) (l k i) (isAdicCompleteIdeal (zeroLocusGt (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def NumberFieldSubmoduleCondition : Prop := ∀ (D : Dt) R a (N : Fin a → MatrixMvPolynomialCondition D.n ℚ), MatrixMvPolynomialMatrixZeroLocus D R → ConeConditionCastAddCondition R N → (∀ j, ElimInrCondition_2 (isAdicCompleteIdeal (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.subringInProof_7 (subringExt N fun j => I * t j) x y → subringInProof_35 (A 3 R) y
def LinearMapRangeCondition : Prop := ∀ n R (Q : FlipCondition n ℝ) (U : FlipCondition n ℤ) χ χ', ContainsSpecialLinearImpl R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → SiegelModularVarieties.submoduleInProof_3 (1 / R) Q χ →
  SiegelModularVarieties.submoduleInProof_3 (1 / R) ((SiegelModularVarieties.matrixInProof_33 U)ᵀ * Q * SiegelModularVarieties.matrixInProof_33 U) χ' → ∀ i j, |U i j| ≤ A 1 R
def BaseConditionContainsSpecialLinear : Prop := BaseCondition fun D M _ _ θ => ∀ R 𝔉 c P, ContainsSpecialLinearImpl R → D.n ≤ R → subringMvPolynomial R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.subMembership M, 𝔉 (arithmeticAction γ y) ∧ subringInProof_35 R (arithmeticAction γ y)) → PureShimuraBounds.F.UnivCastCondition D θ 𝔉 c → PureShimuraBounds.F.UnivCastCondition D θ (D.KillingFormToSubmoduleCondition P (1 / R)) fun δ e => A 3 R * c δ e
def MvPowerSeriesOrderCondition : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → MatrixMvPolynomialCondition D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → matrixDim D.n q) S₀ S₁, ContainsSpecialLinearImpl b → D.n ≤ b → PderivGtCondition M y T → AnalyticOnNhd ℂ g (submoduleInProof_39 a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (submoduleInProof_39 a)) →
  (∀ z ∈ submoduleInProof_39 a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ dualNumber D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  SubmoduleCardCondition_13 (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  PureShimuraBounds.F.UnivCastCondition D θ (· ∈ y '' submoduleInProof_39 a) fun δ e => iteratedTower (D.n ^ 2 + 40) (δ + e + b)
def HImageDisjointAckConditionCondition : Prop := BaseCondition fun D M _ _ θ => ∀ s (ζ : V s) F b, SubmoduleCompletionMvPolynomialData ζ F → MatrixMvPolynomialMatrixZeroLocus D b → InsertRangeCondition D M θ ζ b →
  ∀ P, subringMvPolynomial b P → PureShimuraBounds.F.UnivCastCondition D θ (D.KillingFormToSubmoduleCondition P (1 / b)) (pderivDivisibility D.n (mvPolynomialPolynomial (casesZero F) b))
def MatrixIsHomogeneousCondition : Prop := ∀ (D : Dt) (K : GaloisActionOnPoints.HasDerivAtCondition D) M b k r (θ : MatrixMvPolynomialCondition D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), ContainsSpecialLinearImpl b → MatrixDerivationCondition D.L b → matrixInProof_61 D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.subringInProof_4 M k (θ · i)) →
  (∀ j f, D.subringInProof_4 M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ finrankEqSubmodule b ‖y‖ ∧ 1 ≤ finrankEqSubmodule b ‖y‖ * ‖θ y‖) → let W := AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData fun i x => θ x (J i)
  D.subringInProof_4 M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → matrixDim D.n q), ∃ G' S₀ S₁, frameInProof D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def GeneralTypeIsAlgebraicCondition : Prop := ∀ (D : Dt) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → matrixDim D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), ContainsSpecialLinearImpl b → M ∣ M' → O' ⊆ O → frameInProof D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, GaloisActionOnPoints.AnalyticAtCondition_2 D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ finrankEqSubmodule b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → frameInProof D M' b' O' ψ' G G' S₀ S₁
def ClosedConditionSubmoduleCondition_2 : Prop := ∀ D : Dt, ∃ K, ∀ᶠ b in atTop, MatrixMvPolynomialMatrixZeroLocus D b ∧ matrixInProof_61 D K b
def SubmoduleSubmoduleMinpolyIdentity : Prop := BaseCondition fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, InsertRangeCondition D M θ ζ b
def MatrixCondition_39 : Prop := HImageDisjointAckConditionCondition → ContainsSpecialLinearCondition_9 → ClosedConditionSubmoduleCondition_2 → SubmoduleSubmoduleMinpolyIdentity → PureShimura.SubmoduleIsHomogeneousCondition → PureShimura.LieDerivationCondition → PderivDivisibilityCondition
def IdealMvPolynomialCondition_13 (F : ℕ → ℕ) : Prop := ∀ D R b, mvPowerSeries_3 D R → F R ≤ b → MatrixMvPolynomialMatrixZeroLocus D b ∧ ∃ K : GaloisActionOnPoints.HasDerivAtCondition D, MvPolynomialMatrixCondition ℂ b K.B ∧ matrixInProof_61 D K b
def MapsToCondition_2 (F : ℕ → ℕ) : Prop := FinrankConditionDimCondition fun D C M R => ∃ ζ : ℂ, IsAlgebraicSubringCondition (F R) ζ ∧ ∀ b, F R ≤ b → InsertRangeCondition D M (C.θ M) ![ζ] b

end PureShimuraBounds.PolydiscPointCounting
