import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def LieClosedConditionCondition (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, SubSubmoduleCondition 𝔩 τ →
  ClosedCondition (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) ∧ dim (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) = minpolyIdentity 𝔩 τ
def MvPolynomialEvalCondition_6 (B : Set (Pt g)) : Prop := ∀ M', ∀ f ∈ univSubgroup M', ∀ f' ∈ univSubgroup M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def LieArithmeticActionCondition_3 (M : ℕ) (B : Set (Pt g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ univSubgroup M', ∀ f' ∈ univSubgroup M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def MonoFamIsClosedIInterData (M : ℕ) (B : Set (Pt g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → submoduleAddSubmonoid g),
    (∀ i, γ i ∈ adjoinLeSubmodule g M ∧ ∀ τ ∈ B, arithmeticActionImpl (γ i).1 τ ∈ B) ∧ ∀ Y : matrixSymplecticGroup g ℚ, SubringIsHomogeneousOneData Y →
      A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y)
def ClosedConditionLieCondition_2 (g M : ℕ) : Prop := ∀ W : Set (Pt g), ClosedCondition (univSubgroup M) W →
  ∃ (B : Set (Pt g)) (h : Pt g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ univSubgroup M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) B) ∧ MvPolynomialEvalCondition_6 B ∧ (∀ τ ∈ B, valuationPrimes 𝔩 τ ∧ B ⊆ submoduleSubmodule 𝔩 τ) ∧ MonoFamIsClosedIInterData M B 𝔩
theorem subalgebraCarrierCoreConditionEq_2 : CharZeroFamCondition = ∀ g, PrimesPminLogPminData (LieClosedConditionCondition g) := rfl
theorem subalgebraCarrierCoreConditionEq : TorCondition = ∀ g, PrimesPminLogPminData (ClosedConditionLieCondition_2 g) := rfl
def SubalgebraCarrier (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, MatrixZModCondition g M' 𝒯
def CoreConditionGeneralPosition (σ : ℂ ≃+* ℂ) (u : ℕ → matrixSymplecticGroup g ℤ) (N : ℕ) (τ τ' : Pt g) : Prop :=
  ∃ u₁, SrcTgtCoreConditionToRData σ τ τ' u₁ ∧ CoreCondition N (u₁ N) (u N)
def GeneralPositionArithmeticAction (σ : ℂ ≃+* ℂ) (u : ℕ → matrixSymplecticGroup g ℤ) (B X : Set (Pt g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, CoreConditionGeneralPosition σ u N τ τ'
def GeneralPositionImpl (X : Set (Pt g)) (x : Pt g) : Prop := x ∈ X ∧ ∀ γ : submoduleAddSubmonoid g, arithmeticActionImpl γ.1 x ∈ X → arithmeticActionImpl γ.1 '' X = X

def InlInrCondition_3 : Prop := ∀ g σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ pNeEval g, ∃ τ₁', CoreConditionGeneralPosition σ u N τ₁ τ₁'
def InlInrCondition_2 : Prop := ∀ g, (∀ (τ : Pt g) (y : idealMvPowerSeries_2 g → ℚ) (m : idealMvPowerSeries_2 g → ℤ), polynomialMvPolynomial τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * polynomialMvPolynomial τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (univSubgroup M : Set (Pt g → ℂ)) ⊆ univSubgroup M' ∧ adjoinLeSubmodule g M' ≤ adjoinLeSubmodule g M
def CharZeroCardCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → F.ModelInProof (pNeEval g) (spanBound M) 𝒯
def LieSubmoduleSubmoduleCondition_6 : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → LieClosedConditionCondition g M ∧ ∀ (𝔩 : Lie g) τ, SubSubmoduleCondition 𝔩 τ → ∀ f ∈ univSubgroup M, ∀ f' ∈ univSubgroup M,
  (∀ x ∈ submoduleSubmodule 𝔩 τ, f x * f' x = 0) → (∀ x ∈ submoduleSubmodule 𝔩 τ, f x = 0) ∨ ∀ x ∈ submoduleSubmodule 𝔩 τ, f' x = 0
theorem coreCondition_5 (h : EtaleCoordinatesIsOpenCondition) (h' : LieSubmoduleSubmoduleCondition_6) : CharZeroFamCondition := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def addSubgroupToAffine : Prop := ∀ g σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u →
  (∃ u', SrcTgtCoreConditionToRData σ.symm τ' τ u' ∧ ∀ N, 0 < N → CoreCondition N (u' N * u N) 1 ∧ CoreCondition N (u N * u' N) 1 ∧
    ∀ x x', CoreConditionGeneralPosition σ u N x x' ↔ CoreConditionGeneralPosition σ.symm u' N x' x) ∧
  ∀ (γ : submoduleAddSubmonoid g) τ'' u'', SrcTgtCoreConditionToRData σ (arithmeticActionImpl γ.1 τ) τ'' u'' → ∃ β : submoduleAddSubmonoid g, τ'' = arithmeticActionImpl β.1 τ' ∧
    ∀ N, 0 < N → CoreCondition N (u'' N * γ.1) (β.1 * u N)
def MvPolynomialAlgebraicNumbers : Prop := ∀ g σ (τ τ' : Pt g) u (M N : ℕ), SrcTgtCoreConditionToRData σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.SubInfinitePlaceBasicTagCases (pNeEval g) (univSubgroup M) (CoreConditionGeneralPosition σ u N)
def MatrixIntermediateFieldCondition : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def C2Impl : Prop := ∀ g (𝔩 : Lie g) τ (β : submoduleAddSubmonoid g), valuationPrimes 𝔩 τ → arithmeticActionImpl β.1 '' submoduleSubmodule 𝔩 τ = submoduleSubmodule 𝔩 τ → numberFieldHeight (derivationInProof β.1) 𝔩 𝔩 ∧
  (CoreCondition 4 β.1 1 ∨ CoreCondition 4 β.1 (-1) → ∀ z : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → derivationInProof β.1 * z = z * derivationInProof β.1)
def MatrixCoreConditionCondition_2 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def fEqFinrank : Prop := ∀ g (u : ℕ → matrixSymplecticGroup g ℤ), (∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, CoreCondition N (u N * v) 1) → ∀ U U' : Submodule ℚ (matrixSymplecticGroup g ℚ), SupportMonomialCondition u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ hGt_10 : Submodule ℚ (matrixSymplecticGroup g ℚ), SupportMonomialCondition u U hGt_10 → SupportMonomialCondition u U (U' ⊓ hGt_10 : Submodule ℚ (matrixSymplecticGroup g ℚ))) ∧
    SupportMonomialCondition u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (matrixSymplecticGroup g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (matrixSymplecticGroup g ℚ))
def logHeightDistinct : Prop := ∀ g M ρ (x' x : Pt g) u (𝔩 : Lie g) τ₀ (B : Set (Pt g)), SubalgebraCarrier g M → SrcTgtCoreConditionToRData ρ x' x u → SubSubmoduleCondition 𝔩 τ₀ →
  x' ∈ B → LieArithmeticActionCondition_3 M B → (∀ τ' ∈ B, ∃ τ ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ₀), CoreConditionGeneralPosition ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ adjoinLeSubmodule g M, x ∈ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ ∧ GeneralPositionArithmeticAction ρ u B (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀)
def matrixLeSubmodule : Prop := ∀ g M 𝒯 ρ (x' x : Pt g) u (𝔩 lieInProof_138 : Lie g) (B : Set (Pt g)), MatrixZModCondition g M 𝒯 → SrcTgtCoreConditionToRData ρ x' x u →
  valuationPrimes 𝔩 x → GeneralPositionImpl (submoduleSubmodule 𝔩 x) x → x' ∈ B → GeneralPositionArithmeticAction ρ u B (submoduleSubmodule 𝔩 x) → valuationPrimes lieInProof_138 x' → MonoFamIsClosedIInterData M B lieInProof_138 → SupportMonomialCondition u lieInProof_138 𝔩
def evalNeEvalEval : Prop := ∀ g M ρ (y' y : Pt g) u₀ (𝔩 : Lie g) τ₀, SubalgebraCarrier g M → ClosedConditionLieCondition_2 g M → SrcTgtCoreConditionToRData ρ y' y u₀ → valuationPrimes 𝔩 τ₀ →
  ∃ (lieInProof_138 : Lie g) (x' x : Pt g) (u : ℕ → matrixSymplecticGroup g ℤ), valuationPrimes lieInProof_138 x' ∧ GeneralPositionImpl (submoduleSubmodule 𝔩 τ₀) x ∧ SrcTgtCoreConditionToRData ρ x' x u ∧ SupportMonomialCondition u lieInProof_138 𝔩 ∧
    F.evalDistinct (flip (CoreConditionGeneralPosition ρ u₀ (2 * M ^ 2))) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ₀)) ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule lieInProof_138 x')
def xMemCard : Prop := ∀ g M σ (τ τ' : Pt g) u (𝔩 : Lie g), SubalgebraCarrier g M → ClosedConditionLieCondition_2 g M → SrcTgtCoreConditionToRData σ τ τ' u → valuationPrimes 𝔩 τ →
  ∃ lieInProof_138 : Lie g, valuationPrimes lieInProof_138 τ' ∧ Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 ∧ minpolyIdentity lieInProof_138 τ' = minpolyIdentity 𝔩 τ ∧
    GeneralPositionArithmeticAction σ u (submoduleSubmodule 𝔩 τ) (submoduleSubmodule lieInProof_138 τ')
def derivativeEqSubmodule : Prop := ∀ g M σ (τ τ' : Pt g) u (𝔩 lieInProof_138 : Lie g), SubalgebraCarrier g M → ClosedConditionLieCondition_2 g M → SrcTgtCoreConditionToRData σ τ τ' u → valuationPrimes 𝔩 τ →
  valuationPrimes lieInProof_138 τ' → Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 → GeneralPositionArithmeticAction σ u (submoduleSubmodule 𝔩 τ) (submoduleSubmodule lieInProof_138 τ') → SupportMonomialCondition u 𝔩 lieInProof_138 ∧
    ∀ τ₁ ∈ submoduleSubmodule 𝔩 τ, ∃ τ₁' ∈ submoduleSubmodule lieInProof_138 τ', ∃ u₁, SrcTgtCoreConditionToRData σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : submoduleAddSubmonoid g,
      CoreCondition 4 γ.1 1 ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule lieInProof_138 τ' = submoduleSubmodule lieInProof_138 τ' ∧ CoreCondition N (u₁ N) (γ.1 * u N)
def CardMvPolynomialCondition : Prop := ∀ g σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u → FiniteDimensionalStarCondition τ → FiniteDimensionalStarCondition τ'
def CountableConditionCondition : Prop := EtaleCoordinatesIsOpenCondition → TorCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → LieSubmoduleSubmoduleCondition_3 → LieClosureCondition → CountableCondition → addSubgroupToAffine → fEqFinrank → xMemCard → derivativeEqSubmodule → CardMvPolynomialCondition → LieValuationPrimesCondition_2

end SiegelModularVarieties
