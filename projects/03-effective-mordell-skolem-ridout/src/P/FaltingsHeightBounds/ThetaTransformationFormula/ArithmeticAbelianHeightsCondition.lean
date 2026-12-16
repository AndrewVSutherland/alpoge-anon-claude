module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

def ArithmeticAbelianHeightsCondition_29 {g : ℕ} (T : arithmeticAbelianHeights g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : arithmeticAbelianHeights g, (T p : ℝ) * x p.1.1 * x p.1.2

def leReflInProof {g : ℕ} (T : arithmeticAbelianHeights g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def SymplecticGroupToEmbeddingCondition_3 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T → BijOnCondition M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
          ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c)

def SymplecticGroupToEmbeddingCondition_2 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T → BijOnCondition M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
          (∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c)) ∧
          ∀ f : Frame g M, genFinsuppMembership M (matrixInProof_70 γ τ) f =
            h ^ arithmeticAbelianHeights_2 g * (∏ s, ζ (f s)) * genFinsuppMembership M τ (fun s => σ (f s))

def ArithmeticAbelianHeightsCondition_310 : Prop :=
  SymplecticGroupToEmbeddingCondition_3 → MvPolynomialEvalDualCondition → MatrixExpCondition → MatrixSymplecticGroupCondition →
    MatrixSiegelCondition_125 → SymplecticGroupToEmbeddingCondition_2

def MatrixSymplecticGroupCondition_21 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ((matrixInProof_70 γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(matrixInProof_79 γ τ).det‖ ^ 2

def LeReflCardCondition : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (arithmeticAbelianHeights g → ℤ),
    (∀ T, ArithmeticAbelianHeightsCondition_29 T → (leReflInProof T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def MvPolynomialIsHomogeneousCondition_72 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (arithmeticAbelianHeights g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → ArithmeticAbelianHeightsCondition_29 T ∧ ρ * k ≤ leReflInProof T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
          HasSum (fun T : arithmeticAbelianHeights g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * expInProof M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → eval (expInProof M τ) G = 0

def MvPolynomialFrameCondition_5 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (frameInProof_22 g M) k →
    (∀ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (arithmeticAbelianHeights g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → ArithmeticAbelianHeightsCondition_29 T ∧ ρ * k ≤ leReflInProof T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
          HasSum (fun T : arithmeticAbelianHeights g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * expInProof M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * genFinsuppMembership M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → aeval (frameInProof_23 M τ) G = 0

def MvPolynomialIsHomogeneousCondition_105 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} =>
      eval (expInProof M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def ArithmeticAbelianHeightsCondition_341 : Prop :=
  MatrixSiegelCondition_94 → MatrixSiegelCondition_81 → MatrixSiegelCondition_93 → MatrixExpCondition_2 →
    SubgroupClosureCondition → MatrixSymplecticGroupCondition → SymplecticGroupToEmbeddingCondition_3

def ArithmeticAbelianHeightsCondition_417 : Prop :=
  SymplecticGroupToEmbeddingCondition_2 → MatrixSymplecticGroupCondition → MatrixSymplecticGroupCondition_21 → MatrixPosDefCondition_6 →
    MatrixSiegelCondition_65 → MatrixSiegelCondition_8 → MatrixMvPolynomialCondition_12 → MvPolynomialMatrixCondition_4 → MatrixExpCondition →
      MvPolynomialFrameCondition_5

def ArithmeticAbelianHeightsCondition_318 : Prop := MvPolynomialFrameCondition_5 → MvPolynomialIsHomogeneousCondition_72

def ArithmeticAbelianHeightsCondition_247 : Prop :=
  MvPolynomialFrameCondition_4 → LeReflCardCondition → MvPolynomialFrameCondition_5 → MvPolynomialFrameCondition

def ArithmeticAbelianHeightsCondition_379 : Prop :=
  MvPolynomialFrameCondition_4 → LeReflCardCondition → MvPolynomialIsHomogeneousCondition_72 → MvPolynomialIsHomogeneousCondition_105

def ArithmeticAbelianHeightsCondition_223 : Prop := MvPolynomialIsHomogeneousCondition_105 → MvPolynomialAevalCondition_12

theorem arithmeticAbelianHeights_328 (hF : MvPolynomialFrameCondition_4) (hC : LeReflCardCondition)
    (hV : MvPolynomialFrameCondition_5) (hN : ArithmeticAbelianHeightsCondition_318) (hB : ArithmeticAbelianHeightsCondition_379)
    (h : ArithmeticAbelianHeightsCondition_223) : MvPolynomialAevalCondition_12 :=
  h (hB hF hC (hN hV))

theorem arithmeticAbelianHeights_303 (hF : MvPolynomialFrameCondition_4) (hC : LeReflCardCondition)
    (hV : MvPolynomialFrameCondition_5) (h : ArithmeticAbelianHeightsCondition_247) : MvPolynomialFrameCondition :=
  h hF hC hV

def frameInProof_42 {g M : ℕ} (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ζ : CharZeroDerivationRankGermData g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * expInProof M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * genFinsuppMembership M τ (fun s => σ (f s)))

def LeReflMatrixCondition (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (arithmeticAbelianHeights g → ℤ) → ℂ, (∀ T, a T ≠ 0 → ArithmeticAbelianHeightsCondition_29 T ∧ t ≤ leReflInProof T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      HasSum (fun T : arithmeticAbelianHeights g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def detInProof_5 {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def SymplecticGroupMatrixCondition_5 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ' : CharZeroDerivationRankGermData g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
          ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (frameInProof_22 g M) k →
              aeval (frameInProof_42 σ ζ (matrixInProof_70 γ τ)) G =
                h ^ k * aeval (frameInProof_42 σ' ζ' τ) G

def MvPolynomialFrameCondition_10 : Prop :=
  ∀ (g M : ℕ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (frameInProof_42 σ ζ τ) G) {τ | SiegelImpl τ}

def MatrixSiegelCondition_130 : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, MinCondition c (matrixInProof_70 γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | SiegelImpl τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ‖F i (matrixInProof_70 γ τ)‖ * ((matrixInProof_70 γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
      MinCondition c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ₀ ∧ MinCondition c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def MatrixSiegelCondition_126 : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → LeReflMatrixCondition g L (ρ₀ * k) F → SiegelImpl τ₀ →
    MinCondition c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → detInProof_5 k F τ ≤ detInProof_5 k F τ₀) →
    F τ₀ = 0

def MvPolynomialIsHomogeneousCondition_51 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      LeReflMatrixCondition g L (ρ * k) (fun τ => eval (fun c => ζ c * expInProof M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → eval (expInProof M τ) G = 0

def MvPolynomialFrameCondition_7 : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, MvPolynomialIsHomogeneousCondition_51 g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (frameInProof_22 (g + 1) M) k →
      (∀ (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M)
        (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        LeReflMatrixCondition (g + 1) L (ρ * k) (fun τ => aeval (frameInProof_42 σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M)
        (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, SiegelImpl τ → MinCondition c τ →
          R ≤ ∑ j, (τ j j).im → detInProof_5 k (fun τ => aeval (frameInProof_42 σ ζ τ) G) τ ≤ ε

def ArithmeticAbelianHeightsCondition_274 : Prop :=
  SymplecticGroupMatrixCondition_5 → MvPolynomialFrameCondition_10 → MatrixSymplecticGroupCondition → MatrixSymplecticGroupCondition_21 → MatrixSiegelCondition_8 →
    MatrixSiegelCondition_130 → MatrixSiegelCondition_126 → MvPolynomialFrameCondition_7 → MvPolynomialFrameCondition_5

def ArithmeticAbelianHeightsCondition_391 : Prop := SymplecticGroupToEmbeddingCondition_2 → SymplecticGroupMatrixCondition_5

def ArithmeticAbelianHeightsCondition_292 : Prop := ExpContinuousOnCondition → MatrixContinuousOnCondition → MvPolynomialFrameCondition_10

def ArithmeticAbelianHeightsCondition_351 : Prop :=
  MvPolynomialMatrixCondition_4 → MatrixExpCondition → MatrixMvPolynomialCondition_12 → MvPolynomialFrameCondition_7

theorem hTsubC_2 (hJImpl : SymplecticGroupToEmbeddingCondition_2) (hG : ExpContinuousOnCondition)
    (hP : MatrixContinuousOnCondition) (hA : MatrixSymplecticGroupCondition) (hI : MatrixSymplecticGroupCondition_21)
    (hR : MatrixSiegelCondition_8)
    (hM : MatrixSiegelCondition_130) (hL : MatrixSiegelCondition_126) (hS : MvPolynomialMatrixCondition_4)
    (hD : MatrixExpCondition) (symplecticGroupInProof_20 : MatrixMvPolynomialCondition_12) (symplecticGroupInProof_18 : ArithmeticAbelianHeightsCondition_391)
    (hTsubC : ArithmeticAbelianHeightsCondition_292) (hC : ArithmeticAbelianHeightsCondition_351) (h : ArithmeticAbelianHeightsCondition_274) :
    MvPolynomialFrameCondition_5 :=
  h (symplecticGroupInProof_18 hJImpl) (hTsubC hG hP) hA hI hR hM hL (hC hS hD symplecticGroupInProof_20)

end Arithmetic.AbelianHeights
