module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def chartDomain (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M) :
    Set (Fin g → ℂ) :=
  {z | expInProof_2 M τ z b ≠ 0}

def chartDomain_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : CharZeroDerivationRankGermData g M) :
    chartDomain M τ b → ℂ :=
  fun z => expInProof_2 M τ z c / expInProof_2 M τ z b

def subalgebraChartDomain (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M) :
    Subalgebra ℂ (chartDomain M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (chartDomain_2 M τ b))

def idealInProof_29 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z₀ : chartDomain M τ b) : Ideal (subalgebraChartDomain M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : chartDomain M τ b => ℂ) z₀).comp
    (subalgebraChartDomain M τ b).val.toRingHom)

instance instIdealIsPrime_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : CharZeroDerivationRankGermData g M) (z₀ : chartDomain M τ b) : (idealInProof_29 M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev LocalizationAtPrimeCarrier (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z₀ : chartDomain M τ b) : Type :=
  Localization.AtPrime (idealInProof_29 M τ b z₀)

def chartDomainSubsetAdjoin (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z₀ : chartDomain M τ b) (I : Fin g → CharZeroDerivationRankGermData g M) (j : Fin g) :
    subalgebraChartDomain M τ b :=
  ⟨chartDomain_2 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (subalgebraChartDomain M τ b) (chartDomain_2 M τ b (I j) z₀)

def matrixFderiv_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (I : Fin g → CharZeroDerivationRankGermData g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => expInProof_2 M τ w (I j) / expInProof_2 M τ w b) z (Pi.single k 1)).det

def MatrixSiegelCondition_90 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (b c : CharZeroDerivationRankGermData g M) (k : Fin g),
      ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ, ∀ z, expInProof_2 M τ z b ≠ 0 →
        fderiv ℂ (fun w => expInProof_2 M τ w c / expInProof_2 M τ w b) z (Pi.single k 1) =
          eval (fun a => expInProof_2 M τ z a / expInProof_2 M τ z b) P

def MatrixSiegelCondition_85 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ b : CharZeroDerivationRankGermData g M,
      Algebra.trdeg ℂ (subalgebraChartDomain M τ b) ≤ Fintype.card (Fin g)

def IsLocalRingMaximalIdealCondition_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z₀ : chartDomain M τ b) (I : Fin g → CharZeroDerivationRankGermData g M) : Prop :=
  IsLocalRing.maximalIdeal (LocalizationAtPrimeCarrier M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (subalgebraChartDomain M τ b) (LocalizationAtPrimeCarrier M τ b z₀)
      (chartDomainSubsetAdjoin M τ b z₀ I j))

def MatrixSiegelCondition_91 : Prop :=
  MatrixSiegelCondition_90 → MatrixSiegelCondition_85 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (b : CharZeroDerivationRankGermData g M)
        (z₀ : chartDomain M τ b) (I : Fin g → CharZeroDerivationRankGermData g M),
        matrixFderiv_3 M τ b I z₀ ≠ 0 → IsLocalRingMaximalIdealCondition_2 M τ b z₀ I

def ChartDomainAlgebraMapCondition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z₀ : chartDomain M τ b) : Prop :=
  (∀ (k : ℕ) (a : subalgebraChartDomain M τ b),
    (fun z : chartDomain M τ b => (a : chartDomain M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : chartDomain M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (subalgebraChartDomain M τ b) (LocalizationAtPrimeCarrier M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (LocalizationAtPrimeCarrier M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : subalgebraChartDomain M τ b,
    (fun z : chartDomain M τ b => H z - (a : chartDomain M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : chartDomain M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def MatrixSiegelCondition_84 : Prop :=
  MatrixSiegelCondition → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (b : CharZeroDerivationRankGermData g M) (z₀ : chartDomain M τ b) (I : Fin g → CharZeroDerivationRankGermData g M),
      matrixFderiv_3 M τ b I z₀ ≠ 0 → IsLocalRingMaximalIdealCondition_2 M τ b z₀ I →
        ChartDomainAlgebraMapCondition M τ b z₀

def AnalyticAtChartDomainCondition (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z₀ : chartDomain M τ b) : Prop :=
  ∀ s t : subalgebraChartDomain M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : chartDomain M τ b → ℂ) z = (t : chartDomain M τ b → ℂ) z * H z) →
    ∃ u v : subalgebraChartDomain M τ b, (u : chartDomain M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def MatrixSiegelCondition_79 : Prop :=
  MatrixSiegelCondition → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
    ∀ (b : CharZeroDerivationRankGermData g M) (z₀ : chartDomain M τ b),
      ChartDomainAlgebraMapCondition M τ b z₀ → AnalyticAtChartDomainCondition M τ b z₀

def MatrixSiegelCondition_78 : Prop :=
  MatrixSiegelCondition → MatrixSiegelCondition_31 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (b : CharZeroDerivationRankGermData g M)
        (z₀ : chartDomain M τ b), AnalyticAtChartDomainCondition M τ b z₀) →
    MatrixSiegelCondition_30

end Arithmetic.AbelianHeights
