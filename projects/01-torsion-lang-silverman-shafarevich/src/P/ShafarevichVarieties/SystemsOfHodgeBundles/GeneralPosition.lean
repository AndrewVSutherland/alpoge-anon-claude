import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def existsIdealMvPolynomial (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def AevalLagrangeCondition (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (existsIdealMvPolynomial n)) = 0

def degreeOfEqMinpoly (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (existsIdealMvPolynomial n) k)

def linearMapIff (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, degreeOfEqMinpoly n j T

def mvPolynomialPolynomial_3 (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • degreeOfEqMinpoly n k T

def submoduleInProof_3 (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure SubmoduleNilIsNilpotentPeriodData (L Λ h : A) : Prop where
  hMulEqH : L * Λ - Λ * L = h
  hL : submoduleInProof_3 h L 2
  hΛ : submoduleInProof_3 h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def NormedAddCommGroupNormedSpace_18 : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def ProjectiveVarietiesCondition_7 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, degreeOfEqMinpoly n k T' * X = X * degreeOfEqMinpoly n k T) ∧ mvPolynomialPolynomial_3 n T' * X = X * mvPolynomialPolynomial_3 n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (degreeOfEqMinpoly n k T) (degreeOfEqMinpoly n k T')) ∧ R (mvPolynomialPolynomial_3 n T) (mvPolynomialPolynomial_3 n T')) ∧
  (AevalLagrangeCondition n T → (∀ j k, degreeOfEqMinpoly n j T * degreeOfEqMinpoly n k T = if j = k then degreeOfEqMinpoly n k T else 0) ∧ (∀ k, n < k → degreeOfEqMinpoly n k T = 0) ∧
    linearMapIff n (n + 1) T = 1 ∧ (∀ k, T * degreeOfEqMinpoly n k T = existsIdealMvPolynomial n k • degreeOfEqMinpoly n k T) ∧ mvPolynomialPolynomial_3 n T * mvPolynomialPolynomial_3 n T = 1 ∧
    (∀ k, mvPolynomialPolynomial_3 n T * degreeOfEqMinpoly n k T = (-1 : ℂ) ^ k • degreeOfEqMinpoly n k T) ∧
    (∀ X, submoduleInProof_3 T X (-2) → degreeOfEqMinpoly n 0 T * X = 0 ∧ (∀ k, degreeOfEqMinpoly n (k + 1) T * X = X * degreeOfEqMinpoly n k T) ∧ mvPolynomialPolynomial_3 n T * X = -(X * mvPolynomialPolynomial_3 n T)) ∧
    (∀ X, submoduleInProof_3 T X 2 → X * degreeOfEqMinpoly n 0 T = 0 ∧ (∀ k, X * degreeOfEqMinpoly n (k + 1) T = degreeOfEqMinpoly n k T * X) ∧ mvPolynomialPolynomial_3 n T * X = -(X * mvPolynomialPolynomial_3 n T)) ∧
    (∀ l : List A, (∀ X ∈ l, submoduleInProof_3 T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = existsIdealMvPolynomial n k • v → (∀ j, j ≤ n → ρ (degreeOfEqMinpoly n j T) v = if j = k then v else 0) ∧ ρ (mvPolynomialPolynomial_3 n T) v = (-1 : ℂ) ^ k • v

def CommuteSubmoduleCondition : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), SubmoduleNilIsNilpotentPeriodData L Λ h → Commute L X →
  submoduleInProof_3 h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure MatrixAlgCondition {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  grImpl : ∀ t ∈ O, AevalLagrangeCondition n (N t)
  wt : ∀ t ∈ O, ∀ v, submoduleInProof_3 (N t) (θ t v) (-2) ∧ submoduleInProof_3 (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure BijectiveCondition {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  grImpl : ∀ t ∈ O, AevalLagrangeCondition n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, submoduleInProof_3 (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * mvPolynomialPolynomial_3 n (N t) * U' t = star (U' s) * mvPolynomialPolynomial_3 n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def ExpLogCondition_2 {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def ProjectiveVarietiesCondition_45 {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def AnalyticAtCondition_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure AddSubmonoidMatrixCommCommuteData (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  grImpl : ∀ t ∈ O, ∃ N, AevalLagrangeCondition n N ∧ Nᴴ = N ∧ ∀ v, submoduleInProof_3 N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, DetIdentityCondition (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, AnalyticAtCondition_2 (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, AnalyticAtCondition_2 (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive GeneralPositionImpl {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → GeneralPositionImpl θ 𝓗 s Ω
  | field (x) (v : B) : GeneralPositionImpl θ 𝓗 s x → GeneralPositionImpl θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : GeneralPositionImpl θ 𝓗 s x → GeneralPositionImpl θ 𝓗 s y → GeneralPositionImpl θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : AnalyticAtCondition_2 f s → GeneralPositionImpl θ 𝓗 s x → GeneralPositionImpl θ 𝓗 s fun t => f t • x t

end Period

def NormedAddCommGroupNormedSpace_21 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def NormedRingNormedAlgebraCondition_2 : Prop := NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), MatrixAlgCondition n O N θ θ' → ∀ k, ∀ s ∈ O,
    ExpLogCondition_2 (fun t => linearMapIff n k (N t) - linearMapIff n k (N s) - ((1 - linearMapIff n k (N s)) * θ s (t - s) * linearMapIff n k (N s) +
      linearMapIff n k (N s) * θ' s (t - s) * (1 - linearMapIff n k (N s)))) s

def NormedRingNormedAlgebraCondition : Prop := NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, ExpLogCondition_2 (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def CStarAlgebraBijectiveCondition : Prop := NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), BijectiveCondition ExpLogCondition_2 n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, AnalyticAtCondition_2 (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * degreeOfEqMinpoly n 0 (N t) = degreeOfEqMinpoly n 0 (N s) * U' s * U t * degreeOfEqMinpoly n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def NormedRingNormedAlgebraCondition_3 : Prop := NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), MatrixAlgCondition n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def MatrixBijectiveConditionCondition : Prop := NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), BijectiveCondition ProjectiveVarietiesCondition_45 n O N θ U U' →
    AddSubmonoidMatrixCommCommuteData n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ AnalyticAtCondition_2 (fun t => U t *ᵥ Ω t) s}

def ProjectiveVarietiesCondition_56 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (setInProof_9 : Set B)
    (matrixInProof_961 : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (setInProof_17 : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ n r O θ 𝓗, AddSubmonoidMatrixCommCommuteData n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def GeneralPositionContinuousAtCondition : Prop := ProjectiveVarietiesCondition_56 fun _ _ _ _ n r O θ 𝓗 => AddSubmonoidMatrixCommCommuteData n r O θ (fun s => {x | GeneralPositionImpl θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪inlIdentity (θ t v), inlIdentity (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def AnalyticAtMatrixGramCondition_2 : Prop := ProjectiveVarietiesCondition_56 fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < matrixGram (fun a => ev (x a (Φ t₀))) → AnalyticAtExpCondition (fun t => matrixGram fun a => ev (x a (Φ t))) t₀ 0

def MatrixSubmoduleCondition_11 : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), AevalLagrangeCondition n N →
  Nᴴ = N → submoduleInProof_3 N T (-2) → Orthonormal ℂ (fun a => inlIdentity (Y a)) → inlIdentity T ∈ Submodule.span ℂ (Set.range fun a => inlIdentity (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖inlIdentity T‖ ^ 2 / r) ≤ ∑ a, ‖inlIdentity (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def AnalyticAtMatrixGramCondition : Prop := ProjectiveVarietiesCondition_56 fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < matrixGram (fun a => inlIdentity (θ (Φ t₀) (ξ a t₀))) →
      AnalyticAtExpCondition (fun t => matrixGram fun a => inlIdentity (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        AnalyticAtExpCondition (fun t => matrixGram fun a => inlIdentity (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖inlIdentity (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def DifferentiableOnBallCondition_6 : Prop := ProjectiveVarietiesCondition_56 fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖inlIdentity (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end ProjectiveVarieties.Hodge
