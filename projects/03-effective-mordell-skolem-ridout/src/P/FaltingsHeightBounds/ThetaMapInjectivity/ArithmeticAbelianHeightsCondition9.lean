module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField MeasureTheory

def MatrixSiegelCondition_148 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
          ∀ (b : CharZeroDerivationRankGermData g M) (φ : coordBlowupChartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def MatrixSiegelCondition_159 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
      ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
        RingHomKerCondition L i τ M F ρ →
          ∀ (b : CharZeroDerivationRankGermData g M) (φ : coordBlowupChartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
              ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : intermediateFieldInProof_4 hM ρ) : F) z = φ k) →
            expInProof_2 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                expInProof_2 M τ z₀ c / expInProof_2 M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : coordBlowupChartRing hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (coordBlowupChartRing hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (coordBlowupChartRing hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : intermediateFieldInProof_4 hM ρ) / (t : intermediateFieldInProof_4 hM ρ) :
                      intermediateFieldInProof_4 hM ρ) : F) z = H z) →
              φ t ≠ 0

def ArithmeticAbelianHeightsCondition_273 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    MatrixSiegelCondition_148 g M hM ∧ MatrixSiegelCondition_159 g M hM) → MatrixSiegelCondition_30

end Arithmetic.AbelianHeights
