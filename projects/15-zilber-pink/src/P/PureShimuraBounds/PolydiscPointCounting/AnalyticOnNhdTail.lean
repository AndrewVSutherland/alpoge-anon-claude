import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev PrimrecConstCondition (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def RangeIsAlgClosedCondition (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def subalgebraInProof (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def MvPolynomialAevalCondition_8 {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, TotalDegreeCondition R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure SubmoduleCompletionMvPolynomialData (F : ℕ → ℕ) : Prop where
  grImpl : submoduleCompletion F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), TotalDegreeCondition R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def ValuationAlgebraMapCondition (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, MvPolynomialAevalCondition_8 ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def valuationSubringInProof (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def PrimrecPredEncCondition (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, valuationSubringInProof R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def Lst (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, PrimrecPredEncCondition R (RangeIsAlgClosedCondition ρ a) f ∧
  (∀ i, ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ RangeIsAlgClosedCondition ρ a, φ x k = f x i
def MatrixDimDimData (ρ : ℝ) (φ : V a → V r) : Prop := Lst ζ R ρ φ ∧ ∀ x ∈ RangeIsAlgClosedCondition ρ a, Function.Injective (fderiv ℂ φ x)
def MvPolynomialSubmoduleSubgroupData (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, MatrixDimDimData ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ subalgebraInProof (a i), φ i x = p
def DifferentiableExpCondition_2 (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, MvPolynomialAevalCondition_8 ζ R Q →
  (∀ x ∈ RangeIsAlgClosedCondition 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ RangeIsAlgClosedCondition 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def ringHomBound (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def subringInProof_3 (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, SubmoduleCompletionMvPolynomialData ζ F → ContainsSpecialLinearImpl R → P ζ R (F^[k] R)

def SubringComapIdentityCondition : Prop := subringInProof_3 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (RangeIsAlgClosedCondition ρ a) → AnalyticOnNhd ℂ h (RangeIsAlgClosedCondition ρ a) → (∀ i, ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition ρ a) (g · i)) → MvPolynomialAevalCondition_8 ζ R Q →
  (∀ x ∈ RangeIsAlgClosedCondition ρ a, (ringHomBound Q (g x)).eval (h x) = 0) → (∃ x ∈ RangeIsAlgClosedCondition ρ a, ringHomBound Q (g x) ≠ 0) → ValuationAlgebraMapCondition ζ R' (RangeIsAlgClosedCondition ρ a) h
def IntermediateFieldGeneralType : Prop := subringInProof_3 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), Lst ζ R ρ φ → AnalyticOnNhd ℂ φ (RangeIsAlgClosedCondition ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → Lst ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), Lst ζ R ρ' ψ → Set.MapsTo ψ (RangeIsAlgClosedCondition ρ' a') (RangeIsAlgClosedCondition ρ a) → Lst ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), Lst ζ R ρ φ' → Lst ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (RangeIsAlgClosedCondition ρ a) →
    (∀ i, MvPolynomialAevalCondition_8 ζ R (Q i) ∧ ∀ x ∈ RangeIsAlgClosedCondition ρ a, (ringHomBound (Q i) (φ x)).eval (h x i) = 0 ∧ (ringHomBound (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      Lst ζ R' ρ h
def ForAllDataMatrixCondition_2 : Prop := subringInProof_3 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (RangeIsAlgClosedCondition 1000 a) → ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition 1000 a) f →
  ∀ x ∈ RangeIsAlgClosedCondition 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def SubringAnalyticOnNhdCondition : Prop := subringInProof_3 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (RangeIsAlgClosedCondition 1000 a) → ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition 1000 a) f →
  (∀ x ∈ RangeIsAlgClosedCondition 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ RangeIsAlgClosedCondition 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def AnalyticOnNhdSubringCondition : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (RangeIsAlgClosedCondition 3 a) → (∀ x ∈ RangeIsAlgClosedCondition 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ RangeIsAlgClosedCondition 2 a, ∀ y ∈ RangeIsAlgClosedCondition 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def SubringSubalgebraCondition_5 : Prop := subringInProof_3 1 fun ζ R R' => ∀ a ≤ R, MvPolynomialSubmoduleSubgroupData ζ R' (subalgebraInProof a) fun a' ψ =>
  Set.MapsTo ψ (RangeIsAlgClosedCondition 1000 a') (RangeIsAlgClosedCondition (1 + 1 / R) a) ∧ ∀ x ∈ RangeIsAlgClosedCondition 1000 a', ∀ y ∈ RangeIsAlgClosedCondition 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def BasisIntermediateFieldCondition : Prop := subringInProof_3 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → MatrixDimDimData ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ subalgebraInProof a, ∃ M ∈ 𝒜, ∃ w ∈ subalgebraInProof a, mono M w = x
def SubmoduleTransposeCondition : Prop := subringInProof_3 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, MvPolynomialAevalCondition_8 ζ R Q → ∀ p p' : V r,
  (∀ P, MvPolynomialAevalCondition_8 ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (ringHomBound Q p).degree = (ringHomBound Q p').degree ∧ (ringHomBound Q p).roots.toFinset.card = (ringHomBound Q p').roots.toFinset.card
def PolynomialSubringCondition : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (RangeIsAlgClosedCondition (ρ ^ d.factorial) a)) →
  (∀ x ∈ RangeIsAlgClosedCondition (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (RangeIsAlgClosedCondition ρ a) ∧
    ∀ w ∈ RangeIsAlgClosedCondition ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def IdealMvPolynomialCondition_3 : Prop := subringInProof_3 60 fun ζ R R' => ∀ a k (r : V a → V k), Lst ζ R 1000 r → (∀ x ∈ RangeIsAlgClosedCondition 1000 a, Function.Injective (r x)) →
  MvPolynomialSubmoduleSubgroupData ζ R' {p : V (a + 1) | Fin.tail p ∈ subalgebraInProof a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ RangeIsAlgClosedCondition 1000 a', Fin.tail (ψ w) ∈ RangeIsAlgClosedCondition 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def SubmoduleIsSaturatedCondition : Prop := ∀ s (ζ : V s) F R R₁ r, SubmoduleCompletionMvPolynomialData ζ F → ContainsSpecialLinearImpl R → r ≤ R → F^[5] R ≤ R₁ →
  MvPolynomialSubmoduleSubgroupData ζ R₁ (Set.univ : Set (V r)) (DifferentiableExpCondition_2 ζ (F^[5] R)) → MvPolynomialSubmoduleSubgroupData ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (DifferentiableExpCondition_2 ζ R)
def ContainsSpecialLinearUnivCondition : Prop := ∀ s (ζ : V s) F R r, SubmoduleCompletionMvPolynomialData ζ F → ContainsSpecialLinearImpl R → r ≤ R → MvPolynomialSubmoduleSubgroupData ζ (F^[115 * r] R) (Set.univ : Set (V r)) (DifferentiableExpCondition_2 ζ R)
def ContainsSpecialLinearCondition_9 : Prop := ∀ s (ζ : V s), ∃ F, SubmoduleCompletionMvPolynomialData ζ F
def ContainsSpecialLinearCondition_7 : Prop := ∀ s (ζ : V s) R, ContainsSpecialLinearImpl R → s ≤ R → (∀ i, IsAlgebraicSubringCondition R (ζ i)) → SubmoduleCompletionMvPolynomialData ζ fun t => A 10 (t + R)

def matrixInProof_55 (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def submoduleInProof_39 (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def eeImpl {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def rangeEval_2 (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def SubringPullCondition_2 : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, rangeEval_2 (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖rangeEval_2 (n * (K + 2) + 1) p g z‖ ≤ iteratedTower 3 (n + K + 9) * B ∧
      ‖deriv (rangeEval_2 (n * (K + 2) + 1) p g) z‖ ≤ iteratedTower 3 (n + K + 9) * B * Real.exp (-π * z.im)
def SubmoduleCardCondition_2 : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (matrixInProof_55 (3 / 4) a) →
  (∀ z ∈ matrixInProof_55 (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ matrixInProof_55 (1 / 2) a, ‖f z - eval (eeImpl z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev matrixDim (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure distLeAdd (R : ℕ) {a n q : ℕ} (G : V a → matrixDim n q) (G' : V a → matrixDim q n) (T : Fin a → PrimrecConstCondition n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  analyticAtGtPolynomial : ∀ i k, AnalyticOnNhd ℂ (G · i k) (matrixInProof_55 (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (matrixInProof_55 (3 / 4) a)
  aevalIdentity : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  mapsToIdentity : ∀ z ∈ matrixInProof_55 (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  grImpl : ∀ z ∈ matrixInProof_55 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def EvenAevalIdentityValuationData (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → matrixDim n q) : Prop := ∀ j, ∃ Ω : V a → PrimrecConstCondition q,
  (∀ i k, valuationSubringInProof R (matrixInProof_55 (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ matrixInProof_55 (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : matrixDim n q) i k
def IsAlgClosedMvPolynomialCondition : Prop := ∀ R a n q m (f : V a → V m) (G : V a → matrixDim n q) G' T, ContainsSpecialLinearImpl R → distLeAdd R G G' T → PrimrecPredEncCondition R (matrixInProof_55 (3 / 4) a) f → EvenAevalIdentityValuationData R f G →
  (∀ j, valuationSubringInProof R (matrixInProof_55 (3 / 4) a) f (· j) ∧ valuationSubringInProof R (matrixInProof_55 (3 / 4) a) f (eeImpl · j) ∧ valuationSubringInProof R (matrixInProof_55 (3 / 4) a) f fun z => (eeImpl z j)⁻¹) →
  ∃ B : V a → matrixDim q n, (∀ i k, valuationSubringInProof (A 1 R) (matrixInProof_55 (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ submoduleInProof_39 a, ∀ i k, ‖(G z * B z - 1 : PrimrecConstCondition n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : PrimrecConstCondition n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end PureShimuraBounds.PolydiscPointCounting
