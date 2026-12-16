import P.TranscendenceValuations.ErgodicHeights.NeBotIsPrime
import P.TranscendenceValuations.ConstructibleSets.BorelSpaceCondition
import P.TranscendenceValuations.ErgodicHeights.BallEncard

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.V
open MvPolynomial Filter Topology Classical DynamicalSetting ErgodicHeights.A Metric
open Function (Injective)
open Module (finrank)

def AevalMatrixCondition {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : valuationSubringInProof ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def ValuationSubringEvalCondition_3 {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : valuationSubringInProof (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def LieCardCondition : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), ValuationSubringEvalCondition_3 Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, ValuationSubringEvalCondition_3 Z c) ∧
  (∀ Z', Z' ⊆ AevalMatrixCondition Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (valuationSubringInProof ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → elimInr p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : valuationSubringInProof ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → ValuationHeightToolkit.algebraicIndependentEqZero ℂ (Set.range y) = dim Z
def ValuationSubringIsHomogeneous_8 : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : valuationSubringInProof ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → ValuationHeightToolkit.algebraicIndependentEqZero ℂ (ValuationHeightToolkit.totalDegreeEqAeval y) + 1 = dim Z
def MvPolynomialSubringCondition_3 (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def DifferentiableAnalyticOnNhdCondition : Prop := MvPolynomialSubringCondition_3 fun E _ _ _ => (MvPolynomialSubringCondition_3 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def finrankLeMinpoly {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def DifferentiableAnalyticAtCondition : Prop := MvPolynomialSubringCondition_3 fun E _ _ _ => MvPolynomialSubringCondition_3 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (finrankLeMinpoly f p) → ℂ) (h : (Fin (finrankLeMinpoly f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def DifferentiableDimCondition : Prop := MvPolynomialSubringCondition_3 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, finrankLeMinpoly f p ≤ dim (Set.range f)
def IsAlgebraicSubringCondition {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (valuationSubringInProof ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def DifferentiableIdealCondition : Prop := MvPolynomialSubringCondition_3 fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (valuationSubringInProof ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, IsAlgebraicSubringCondition f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, IsAlgebraicSubringCondition f (w · k)) ∧
  ∀ k, IsAlgebraicSubringCondition f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : valuationSubringInProof ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def CharZeroIsAlgClosedCondition_5 : Prop := MvPolynomialSubringCondition_3 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)), elimInr p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ idealMvPolynomial_9 p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[idealMvPolynomial_9 p] γ z

abbrev BsImpl (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev submoduleInProof_19 {g : ℕ} (b : BsImpl g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section existsSubalgebraIsAlgebraic
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : BsImpl g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def intermediateFieldAlgebraicClosure (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure DifferentiableExpSubmoduleDimData : Prop where
  differentiableAtGtTop : Differentiable ℂ Ψ
  mulEqDiagonal_2 : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  mapsToIdentity : ∀ l ∈ submoduleInProof_19 b, ∃ a, intermediateFieldAlgebraicClosure Ψ l a
def Bd (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end existsSubalgebraIsAlgebraic
def SubalgebraEndCondition (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], BsImpl g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : BsImpl g) (χ : ι → τ → ℤ) Ψ, DifferentiableExpSubmoduleDimData b χ Ψ → P b χ Ψ
def SubmonoidCondition : Prop := ∀ g (τ ι : Type) (b : BsImpl g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, intermediateFieldAlgebraicClosure Ψ (b l) a) → ∀ l ∈ submoduleInProof_19 b, ∃ a, intermediateFieldAlgebraicClosure Ψ l a
def ValuationSubringClosedBallCondition : Prop := SubalgebraEndCondition fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : valuationSubringInProof ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def DimRangeCondition : Prop := SubalgebraEndCondition fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ finrankLeMinpoly Ψ p
def InjectiveFderivCondition_2 : Prop := LieCardCondition → DifferentiableAnalyticOnNhdCondition → DifferentiableAnalyticAtCondition → ValuationSubringClosedBallCondition → DimRangeCondition
def InjectiveFderivCondition : Prop := SubalgebraEndCondition fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  DifferentiableExpSubmoduleDimData b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def ClosureRangeCondition : Prop := SubalgebraEndCondition fun b χ Ψ => ∀ x, Bd χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ submoduleInProof_19 b, ∃ a, intermediateFieldAlgebraicClosure Ψ l a ∧ (z + l, u + a z) ∈ K
def DimRangeCondition_2 : Prop := SubalgebraEndCondition fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ AevalMatrixCondition (Set.range Ψ), Bd χ Ψ x) → AevalMatrixCondition (Set.range Ψ) ⊆ closure (Set.range Ψ)
def InjectiveSubmoduleCondition_2 : Prop := LieCardCondition → DifferentiableAnalyticOnNhdCondition → DifferentiableIdealCondition → CharZeroIsAlgClosedCondition_5 → DimRangeCondition → InjectiveFderivCondition → ClosureRangeCondition → Z.ClosureIsPreconnectedCondition → DimRangeCondition_2
def InjectiveSubmoduleCondition : Prop := ∀ g (b : BsImpl g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ submoduleInProof_19 b, ψ l ∈ submoduleInProof_19 b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ submoduleInProof_19 b → N • z ∈ submoduleInProof_19 b
def SubmoduleCondition_73 : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def SubmoduleExpCondition_5 : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ AevalMatrixCondition (e '' L)

def ValuationSubringIsHomogeneous_5 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → valuationSubringInProof ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : valuationSubringInProof ι →ₐ[ℂ] valuationSubringInProof ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def SubringPullCondition : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (valuationSubringInProof ι)), Q.IsPrime → ∃ Q' : Ideal (valuationSubringInProof ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def TwoFamGenSymData {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def PtsTailGtCondition : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ TwoFamGenSymData φ'
def PpImpl {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def ContainsSpecialLinearCardCondition_3 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → TwoFamGenSymData φ → m.IsMaximal → PpImpl (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → PpImpl (Ideal.comap φ) P
def IsDomainFiniteTypeCondition_11 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : valuationSubringInProof κ →ₐ[ℂ] R) (θ : κ → valuationSubringInProof κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : valuationSubringInProof κ →ₐ[ℂ] valuationSubringInProof κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), PpImpl (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ PpImpl (Ideal.comap φ) P
def ValuationSubringIdealCondition_12 : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → PtsTailGtCondition → ContainsSpecialLinearCardCondition_3 → IsDomainFiniteTypeCondition_11
def ValuationSubringIdealCondition_11 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → valuationSubringInProof ι) (p : Ideal (valuationSubringInProof ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ idealMvPolynomial_9 p, ∀ c : ℂ, c • x ∈ idealMvPolynomial_9 p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def IdealValuationSubringCondition_7 : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (p : Ideal (valuationSubringInProof (Fin (N + 1)))), 2 ≤ d → p.IsPrime → PpImpl (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.cardLeFinrank, eval x A ≠ 0 ∧ x ∈ AevalMatrixCondition {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ idealMvPolynomial_9 p}
def MaximalInrCondition_2 : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → SubringPullCondition → ValuationSubringIdealCondition_11 → IdealValuationSubringCondition_7
def MaximalInrCondition : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, IrredElimCondition Γ → IrredInlCondition S → Maximal (fun Z' => IrredElimCondition Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (valuationSubringInProof _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def SubringPrimeCondition : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → IrredInlCondition Y → (MvPolynomialEvalCondition_8 f.cardLeFinrank Y → MvPolynomialEvalCondition_8 {x | PpImpl f.eNNRealIdentity x} Y) ∧
  ∀ n, MvPolynomialEvalCondition_8 f.cardLeFinrank (AevalMatrixCondition (f.eNNRealIdentity^[n] '' Y)) → MvPolynomialEvalCondition_8 f.cardLeFinrank Y
def IsNoetherianRingSubmoduleCondition : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def DimCondition_8 : Prop := IsNoetherianRingSubmoduleCondition → AtTopSubmoduleCondition
end ErgodicHeights.V
