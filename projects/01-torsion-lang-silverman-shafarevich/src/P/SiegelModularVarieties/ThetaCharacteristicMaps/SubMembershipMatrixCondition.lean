import P.SiegelModularVarieties.ThetaCharacteristicMaps.FromBlocksCondition
import P.SiegelModularVarieties.ThetaCharacteristicMaps.CanonicalHeights

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.N
open Matrix Complex

def MatrixDiagonalCondition {g : ℕ} (τ : Pt g) : Prop := τ ∈ pNeEval g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def polynomialIdentity (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def ArithmeticActionPolynomialIdentity : Prop := ∀ g, (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixDiagonalCondition (arithmeticActionImpl γ.1 τ)) ∧ ∀ τ : Pt g, MatrixDiagonalCondition τ → MatrixIsSymmHermiteHermiteData (1 / polynomialIdentity g) τ

def tsumLeOfSumLe (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def tsumLeOfSumLe_2 (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def polynomialIdentityFactorial_2 (g : ℕ) : ℕ := 2 * tsumLeOfSumLe_2 g (polynomialIdentity g) * (2 * tsumLeOfSumLe g (polynomialIdentity g))
def polynomialIdentityFactorial (g : ℕ) : ℕ := 2 * (4 * g + 3) * polynomialIdentity g ^ 2 + 1
def submonoidEnd_5 (g : ℕ) : ℕ := ((2 * polynomialIdentityFactorial g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * polynomialIdentityFactorial g) ^ 2) ^ g) + 16
def xLeJ (g : ℕ) : ℕ := 2 * polynomialIdentityFactorial g * (submonoidEnd_5 g).factorial
def relInProof_3 (g n : ℕ) : ℕ := polynomialIdentityFactorial_2 g * xLeJ g * tsumLeOfSumLe g n
def mulEqSubring (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def SpanBoundUnivFilterCondition (g M n : ℕ) : Prop := ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData (1 / n) τ → (∃ i, 1 / (mulEqSubring g n : ℝ) ≤ ‖spanBound M τ i‖) ∧
  (∀ i, ‖spanBound M τ i‖ ≤ mulEqSubring g n) ∧
  ∀ T ∈ univFilter_2 g M, ‖∏ i ∈ T, spanBound M τ i‖ ≤ mulEqSubring g n * Real.exp (-(1 / (mulEqSubring g n : ℝ) * ∑ i, (τ i i).im))

def BaseUnivFilterCondition : Prop := ∀ g n M, 0 < n → 0 < M → relInProof_3 g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (univFilter_2 g M) ∧ SpanBoundUnivFilterCondition g M n

def FromBlocksCondition_2 : Prop := ∀ g L, 0 < L → polynomialIdentityFactorial_2 g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ pNeEval g, ∃ τ' ∈ pNeEval g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : idealMvPowerSeries_2 g → ℤ, σ (polynomialMvPolynomial τ fun i => (y i : ℚ) / L) =
      κ * polynomialMvPolynomial τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : matrixSymplecticGroup g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def SubMembershipSubIffCondition (subMembership : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < subMembership g ∧ ∀ M, 0 < M → subMembership g ∣ M →
  ∀ (τ : Pt g) (k : MumfordTateBounds.snocLast) [NumberField k] (c₀ : toLexInProof g M) (y : toLexInProof g M → k),
    MumfordTateBounds.subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = matrixIdentity_3 M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def SubMembershipMatrixCondition_2 (subMembership : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < subMembership g ∧ ∀ M, 0 < M → subMembership g ∣ M →
  (∀ f : Option (Option (SequenceOfBlowupsCondition.matrixInProof_34 g)) → toLexInProof g M, ∃ R : MvPolynomial (Option (Option (SequenceOfBlowupsCondition.matrixInProof_34 g))) ℤ, R ≠ 0 ∧
    IntegralClosureBounds.submoduleInProof_10 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ pNeEval g, MvPolynomial.aeval (fun o => s * spanBound M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → toLexInProof g M) (f : Option (SequenceOfBlowupsCondition.matrixInProof_34 g) → toLexInProof g M), ∃ R : MvPolynomial (Option (Option (SequenceOfBlowupsCondition.matrixInProof_34 g))) ℤ, R ≠ 0 ∧
    IntegralClosureBounds.submoduleInProof_10 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ pNeEval g, MvPolynomial.aeval (fun o : Option (Option (SequenceOfBlowupsCondition.matrixInProof_34 g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => SequenceOfBlowupsCondition.inrSubmodule τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * spanBound M τ (f i)) R = 0

theorem polynomialIdentityPos (g : ℕ) : 0 < polynomialIdentity g := by unfold polynomialIdentity; positivity

theorem valuePos_99 (g : ℕ) : 0 < polynomialIdentityFactorial_2 g := by unfold polynomialIdentityFactorial_2 tsumLeOfSumLe_2 tsumLeOfSumLe; positivity

theorem valuePos_71 (g n : ℕ) : 0 < relInProof_3 g n := by
  have := valuePos_99 g
  unfold relInProof_3 xLeJ polynomialIdentityFactorial tsumLeOfSumLe; positivity

end SiegelModularVarieties.N
