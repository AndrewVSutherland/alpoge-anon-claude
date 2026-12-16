import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev snocLast := IntermediateField ℚ ℂ
abbrev mulEqDiagonal (𝔩 : Lie g) : Set (matrixSymplecticGroup g ℚ) := (𝔩 : Set (matrixSymplecticGroup g ℚ))
def intermediateFieldInProof_9 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def subalgebraInProof (M : ℕ) (k : snocLast) (τ : Pt g) : Prop := τ ∈ pNeEval g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, matrixIdentity_3 M c₀ τ c ∈ k
def DerivationMvPolynomialCondition (M : ℕ) (k : snocLast) (τ : Pt g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * spanBound M τ i ∈ k ∧ IsIntegral ℤ (s * spanBound M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * spanBound M τ i)‖ ≤ Real.exp η
def submoduleMatrix_2 (k : snocLast) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def SubDepLieCondition (𝔥 : Lie g) (τ : Pt g) : Prop := IntegralIdentityLogCondition 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ subDep τ
def EncArrTopEncData (τ : Pt g) (N : ℕ) : Prop := ∃ 𝔥, SubDepLieCondition 𝔥 τ ∧ MatrixSubmoduleCondition (mulEqDiagonal 𝔥) N
def PlaceSubmoduleCondition (𝔩 : Lie g) (τ : Pt g) : Prop := valuationPrimes 𝔩 τ ∧ 𝔩 ≤ subDep τ ∧ submoduleSubmodule 𝔩 τ = submoduleSubmodule (subDep τ) τ
def IntermediateFieldMatrixSubmoduleData (𝔫 : Lie g) (t : matrixSymplecticGroup g ℤ) (τ : Pt g) : Prop := derivationInProof t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * derivationInProof t = derivationInProof t * A → ofRealIdentity τ * toR A = toR A * ofRealIdentity τ

def ContainsSpecialLinearCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ (τ : Pt g) k η, subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η →
  ∃ N, EncArrTopEncData τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def ContainsSpecialLinearPderivCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ (τ : Pt g) k 𝔫 X, subalgebraInProof M k τ → valuationPrimes 𝔫 τ → 𝔫 ≤ subDep τ → 𝔫 ≠ ⊥ →
  MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X → ∃ (τ₁ : Pt g) (k₁ : snocLast), subalgebraInProof M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (subDep τ₁) < Module.finrank ℚ (subDep τ) ∧ ∀ N₁, EncArrTopEncData τ₁ N₁ → ∃ N, EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ c
def AffineHeightInlIdentityCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ (τ : Pt g) k N, subalgebraInProof M k τ → EncArrTopEncData τ N →
  DerivationMvPolynomialCondition M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    ThetaFunctions.SubmoduleSpanCondition_19 (mulEqDiagonal 𝔫) ∧ 𝔫 ≤ subDep τ ∧ SubSubmoduleCondition 𝔫 τ ∧ MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def oneBound_21 : Prop := ∀ g, ∀ τ ∈ pNeEval g, ThetaFunctions.OpensDifferentiableAtToMulData (-J (Fin g) ℤ) (-ofRealIdentity τ) (intermediateFieldInProof_9 τ)
def StdIntermediateFieldCondition : Prop := ∀ g, ThetaFunctions.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ pNeEval g, ThetaFunctions.intermediateFieldInProof (-J (Fin g) ℤ) (-ofRealIdentity τ) (intermediateFieldInProof_9 τ) ∧
  ∀ y : idealMvPowerSeries_2 g → ℚ, intermediateFieldInProof_9 τ (fun i => (y i : ℝ)) = polynomialMvPolynomial τ y
def HasDerivAtCondition_2 : Prop := ∀ g, ∀ τ ∈ pNeEval g, ThetaFunctions.SubringCondition_5 g (-J (Fin g) ℤ) (intermediateFieldInProof_9 τ)
def submonoidInProof : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (τ : Pt g) k σ, subalgebraInProof M k τ → submoduleMatrix_2 k σ →
  ∃ u, SrcTgtCoreConditionToRData σ τ τ u ∧ (CoreCondition 4 (u 4) 1 ∨ CoreCondition 4 (u 4) (-1))
def idealMvPowerSeries_3 : Prop := ∀ g σ (τ : Pt g) u, SrcTgtCoreConditionToRData σ τ τ u → (CoreCondition 4 (u 4) 1 ∨ CoreCondition 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → ThetaFunctions.MatrixMatrixCondition_7 (-ofRealIdentity τ) N (u N)
def MvPolynomialIdealCondition : Prop := ∀ g σ (τ : Pt g) u (N : ℕ), SrcTgtCoreConditionToRData σ τ τ u → 0 < N →
  ThetaFunctions.FinrankIdentitySubringCondition (-J (Fin g) ℤ) (intermediateFieldInProof_9 τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, PlaceSubmoduleCondition 𝔩 τ → ThetaFunctions.MatrixCoreConditionCondition_3 (mulEqDiagonal 𝔩) N (u N)
def subgroupInProof_6 : Prop := ∀ g (γ : submoduleAddSubmonoid g) (τ : Pt g), (∀ N, EncArrTopEncData τ N → EncArrTopEncData (arithmeticActionImpl γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  subalgebraInProof M k τ → subalgebraInProof M k (arithmeticActionImpl γ.1 τ) ∧ ∀ η, DerivationMvPolynomialCondition M k τ η → DerivationMvPolynomialCondition M k (arithmeticActionImpl γ.1 τ) η
def AddValuationCondition : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData c τ → subalgebraInProof M k τ →
  DerivationMvPolynomialCondition M k τ η → ∀ i j, |ofRealIdentity τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def MvPolynomialTotalDegreeCondition_6 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, SubSubmoduleCondition 𝔩 τ →
  (∀ N, MatrixIsSymmHermiteHermiteData c τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔩) N → ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔩) X → ∃ N : ℕ, MatrixSubmoduleCondition (mulEqDiagonal 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def MinpolyIdentitySubDepCondition : Prop := ∀ g, ∀ τ ∈ pNeEval g, (∃ N, EncArrTopEncData τ N) ∧ (∀ 𝔥, SubDepLieCondition 𝔥 τ → minpolyIdentity 𝔥 τ = sd τ) ∧ (∃ 𝔩, PlaceSubmoduleCondition 𝔩 τ) ∧
  (∀ 𝔩, PlaceSubmoduleCondition 𝔩 τ → ∀ A ∈ subDep τ, ∃ B ∈ 𝔩, ofRealIdentity τ * toR (A - B) = toR (A - B) * ofRealIdentity τ) ∧
  ∀ 𝔫 : Lie g, ThetaFunctions.SubmoduleSpanCondition_19 (mulEqDiagonal 𝔫) → 𝔫 ≤ subDep τ → SubSubmoduleCondition 𝔫 τ → valuationPrimes 𝔫 τ
def DivisorsCardCondition_3 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), MatrixIsSymmHermiteHermiteData c τ → PlaceSubmoduleCondition 𝔩 τ →
  MatrixSubmoduleCondition (mulEqDiagonal 𝔩) N → N ≤ X → ThetaFunctions.MatrixDerivationCondition (ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ)) X → ∃ N', EncArrTopEncData τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def FullConditionSubmonoidCondition : Prop := SubringBaseCondition → SubmoduleIsHomogeneousCondition → TendstoFilterCondition → LieSubmoduleCondition → LieValuationPrimesCondition → StdIntermediateFieldCondition → HasDerivAtCondition_2 → ThetaFunctions.D0Impl → ThetaFunctions.MatrixIntermediateFieldCondition_2 → ThetaFunctions.FullCondition →
  submonoidInProof → idealMvPowerSeries_3 → MvPolynomialIdealCondition → subgroupInProof_6 → AddValuationCondition → MinpolyIdentitySubDepCondition → DivisorsCardCondition_3 → ContainsSpecialLinearCondition

def LieCastCondition : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : matrixSymplecticGroup g ℤ), SubSubmoduleCondition 𝔫 τ → 0 < X → derivationInProof t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • derivationInProof (J (Fin g) ℤ) - derivationInProof t) * Y).trace = 0) → ∃ τ₁ ∈ submoduleSubmodule 𝔫 τ, IntermediateFieldMatrixSubmoduleData 𝔫 t τ₁
def submoduleMatrix_9 : Prop := ∀ g (u u' : ℕ → matrixSymplecticGroup g ℤ) (𝔩 lieInProof_138 : Lie g), (∀ N, 0 < N → CoreCondition N (u' N * u N) 1) →
  SupportMonomialCondition u (mulEqDiagonal 𝔩) (mulEqDiagonal lieInProof_138) → Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 →
  SupportMonomialCondition u' (mulEqDiagonal lieInProof_138) (mulEqDiagonal 𝔩) ∧ ∀ X D, MatrixSubmoduleCondition (mulEqDiagonal 𝔩) X → MatrixSubmoduleCondition (mulEqDiagonal lieInProof_138) D → MatrixSubmoduleCondition (mulEqDiagonal lieInProof_138) X
def T2Impl : Prop := ∀ g σ (τ τ₁ : Pt g) u 𝔫 t X, SrcTgtCoreConditionToRData σ τ τ u → valuationPrimes 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X → τ₁ ∈ submoduleSubmodule 𝔫 τ →
  IntermediateFieldMatrixSubmoduleData 𝔫 t τ₁ → ∃ hAckBound_7 t' τ₁' u₁, valuationPrimes hAckBound_7 τ ∧ MatrixSubmoduleCondition (mulEqDiagonal hAckBound_7) X ∧ τ₁' ∈ submoduleSubmodule hAckBound_7 τ ∧ SrcTgtCoreConditionToRData σ τ₁ τ₁' u₁ ∧
    IntermediateFieldMatrixSubmoduleData hAckBound_7 t' τ₁' ∧ (t' * t').trace = (t * t).trace
def IntermediateFieldCountableCondition_2 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : submoduleAddSubmonoid g) D v, MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔫 τ →
  SubSubmoduleCondition 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ submoduleSubmodule 𝔫 τ → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ') → AddSubmonoidFormIsHomogeneousData 𝔷 D v →
  ∀ a b i j, |((γ.1 * eNNRealIdentity v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def IntermediateFieldAlgebraicCondition_3 : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, SubSubmoduleCondition 𝔫 τ₁ → τ₂ ∈ submoduleSubmodule 𝔫 τ₁ → IntermediateFieldMatrixSubmoduleData 𝔫 t τ₁ → IntermediateFieldMatrixSubmoduleData 𝔫 t τ₂ → τ₂ = τ₁
def SpanBoundArithmeticActionCondition : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : Pt g) (X Y : ℕ), MatrixIsSymmHermiteHermiteData c τ → ∃ S : Finset (Pt g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : submoduleAddSubmonoid g), valuationPrimes 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X → τ' ∈ submoduleSubmodule 𝔫 τ → IntermediateFieldMatrixSubmoduleData 𝔫 t τ' →
    |(t * t).trace| ≤ Y → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ') → arithmeticActionImpl γ.1 τ' ∈ S
def ArithmeticActionSpanBoundCondition : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : Pt g) (k : snocLast) (S : Finset (Pt g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, submoduleMatrix_2 k σ → ∃ (τ' : Pt g) (u : _) (γ : submoduleAddSubmonoid g), SrcTgtCoreConditionToRData σ τ τ' u ∧ arithmeticActionImpl γ.1 τ' ∈ S) →
  ∃ k₁, subalgebraInProof M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def PrimesIntegralIdentityCondition : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, valuationPrimes 𝔫 τ → 𝔫 ≤ subDep τ → 𝔫 ≠ ⊥ → τ₁ ∈ submoduleSubmodule 𝔫 τ → IntermediateFieldMatrixSubmoduleData 𝔫 t τ₁ → subDep τ₁ < subDep τ
def PrimesSubCondition : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ subDep τ → τ₁ ∈ submoduleSubmodule 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
  EncArrTopEncData τ₁ N₁ → ∃ N, EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def CanonicalHeightsModelCondition : Prop := SubringBaseCondition → SubmoduleIsHomogeneousCondition → TendstoFilterCondition → SymplecticGroupSubDepCondition → LieDerivationCondition → submonoidInProof → subgroupInProof_6 → LieCastCondition → T2Impl → SpanBoundArithmeticActionCondition → ArithmeticActionSpanBoundCondition → PrimesIntegralIdentityCondition → PrimesSubCondition → ContainsSpecialLinearPderivCondition
def AddValuationWithTopCondition : Prop := (∀ g M d (τ : Pt g), 0 < M → τ ∈ pNeEval g → (IntermediateFieldFiniteDimensional ⊥ M d τ → 0 < d ∧ ∃ k, subalgebraInProof M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def NumberFieldDifferentiableOnCondition_2 : Prop := MinpolyIdentitySubDepCondition → AddValuationWithTopCondition → ContainsSpecialLinearCondition → ContainsSpecialLinearPderivCondition → AffineHeightInlIdentityCondition → ToRCondition

end SiegelModularVarieties.MumfordTateBounds
