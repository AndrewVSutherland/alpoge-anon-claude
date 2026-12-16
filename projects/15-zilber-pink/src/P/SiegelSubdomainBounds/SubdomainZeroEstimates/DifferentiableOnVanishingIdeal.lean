import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def DifferentiableOnMatrixCondition (u : Pt g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ pNeEval g}
structure SpanBoundBddAevalIdentityData (M b : ℕ) (u : Pt g → ℂ) : Prop where
  differentiableAtGtTop : DifferentiableOnMatrixCondition u
  inv : ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, ∀ s : ℂ, spanBound M τ' = s • spanBound M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ pNeEval g, ‖u τ‖ ≤ C * ‖spanBound M τ‖ ^ b
def aevalIdentity_3 (M : ℕ) (T : Finset (toLexInProof g M)) (τ : Pt g) : ℂ := ∏ i ∈ T, spanBound M τ i
def SubmoduleMatrixCondition_3 (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (matrixSymplecticGroup g ℝ)) (J₀ : matrixSymplecticGroup g ℝ), ∃ R : ℝ,
  ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ → ofRealIdentity τ - J₀ ∈ U → R ≤ relBoundArithmeticAction τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    aevalEqZero_2 S ∈ U ∧ η * relBoundArithmeticAction τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ MatrixIsSymmHermiteHermiteData c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def MatrixZModCondition (g M : ℕ) (𝒯 : Finset (Finset (toLexInProof g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) ∧ SubmoduleMatrixCondition_3 g c c' η ∧ Base g M c' 𝒯
def EtaleCoordinatesIsOpenCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ 𝒯, MatrixZModCondition g M 𝒯
structure EtaleCoordinates (X : Set (Pt g)) (τ₀ : Pt g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → Pt g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  differentiableAtGtTop : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  evalDistinct : Φ '' D = X
  inv : ∃ Ψ : Pt g → Fin m → ℂ, ContinuousOn Ψ (pNeEval g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  imm : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def coneImpl {κ : Type} (b : κ → ℕ) (u : κ → Pt g → ℂ) (X : Set (Pt g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def IsOpenDifferentiableOnCondition_3 : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def SubmoduleMatrixSpanBoundCondition : Prop := IsOpenDifferentiableOnCondition_3 → IdealMvPolynomialCondition_4
def submoduleMatrix_10 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ SubmoduleMatrixCondition_3 g c c' η
def SubmoduleMatrixSpanBoundCondition_3 : Prop := SubringBaseCondition → SubmoduleIsHomogeneousCondition → submoduleMatrix_10 → EtaleCoordinatesIsOpenCondition
def submoduleMatrix_4 : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 →
  (∀ γ : submoduleAddSubmonoid g, γ ∈ adjoinLeSubmodule g M ↔ ∀ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M (arithmeticActionImpl γ.1 τ))) ∧
  (adjoinLeSubmodule g M).Normal ∧ (adjoinLeSubmodule g M).FiniteIndex ∧ (∀ τ ∈ pNeEval g, spanBound M τ ≠ 0) ∧
  (∀ (γ : submoduleAddSubmonoid g) W, ClosedImpl (univSubgroup M) W → ClosedImpl (univSubgroup M) (arithmeticActionImpl γ.1 '' W)) ∧
  (∀ W, ClosedImpl (univSubgroup M) W → fixedFieldMemIcc (adjoinLeSubmodule g M) W = W) ∧
  (∀ (γ : submoduleAddSubmonoid g), ∀ τ ∈ pNeEval g, ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖spanBound M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (toLexInProof g M) ℂ), P.IsHomogeneous k → SpanBoundBddAevalIdentityData M k fun τ => eval (spanBound M τ) P
def BallEncardCondition : Prop := ∀ g (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∃ D Φ, EtaleCoordinates (submoduleSubmodule 𝔩 τ₀) τ₀ (minpolyIdentity 𝔩 τ₀) D Φ
def BallSigCondition : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def BallDifferentiableOnCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ submoduleSubmodule 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : Pt g → ℂ) (s : ℝ), SpanBoundBddAevalIdentityData M k u → 0 ≤ s →
    (∀ τ ∈ submoduleSubmodule 𝔩 τ₀, ‖aevalIdentity_3 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, τ ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) K ∨
      ‖aevalIdentity_3 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖spanBound M τ‖ ^ (4 ^ g * (k + 1) + k)
def DifferentiableOnMetricCondition_4 : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def CardBallCondition : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def LieCardCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (Pt g), ↑E ⊆ submoduleSubmodule 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ minpolyIdentity 𝔩 τ₀ ∧
    ∀ u, SpanBoundBddAevalIdentityData M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, u τ = 0
def LieVanishingIdealCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → Pt g → ℂ), (∀ i, SpanBoundBddAevalIdentityData M (b i) (u i)) → (vanishingIdeal ℂ (coneImpl b u (submoduleSubmodule 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (minpolyIdentity 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (minpolyIdentity 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (coneImpl b u (submoduleSubmodule 𝔩 τ₀))
def IsCompactSpanBoundCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ pNeEval g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ pNeEval g, ε * ‖spanBound M τ‖ ^ 4 ^ g ≤ ‖aevalIdentity_3 M T τ‖ → τ ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) K
def EtaleCoordinatesDifferentiableOn : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (X : Set (Pt g)) τ₀ m D Φ, X ⊆ pNeEval g → EtaleCoordinates X τ₀ m D Φ →
  (∀ u, DifferentiableOnMatrixCondition u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • spanBound M (Φ (Fin.tail w))) 0)
def BasisAevalIdentityCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → Pt g → ℂ), (∀ i, SpanBoundBddAevalIdentityData M (b i) (u i)) →
  let A := coneImpl (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => spanBound M τ i) u) (submoduleSubmodule 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def DifferentiableOnMetricCondition : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end SiegelModularVarieties
