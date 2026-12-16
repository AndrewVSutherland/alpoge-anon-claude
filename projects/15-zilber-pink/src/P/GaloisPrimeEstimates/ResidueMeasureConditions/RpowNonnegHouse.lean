module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def SubalgebraIdealCondition (ω : TotalDegreeRegularCondition) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.ValFrameCondition Y ζ ∧ w.subalgebraInProof ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.algebraMapInProof ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.algebraMapInProof * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.algebraMapInProof * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.fractionRingAlgebraMap P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.fractionRingAlgebraMap P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.fractionRingAlgebraMap P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem SubalgebraIdealCondition.mono {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.SubalgebraIdealCondition ω Y ζ) :
    w.SubalgebraIdealCondition ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, hembImpl, hP⟩ := h
  refine ⟨fun P errInProof_14 => ⟨(hT P errInProof_14).1, (hT P errInProof_14).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, hembImpl,
    fun P errInProof_14 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨hNeInProof, u, hu, h1, h2⟩ := hP P errInProof_14
    exact ⟨hNeInProof, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem SubalgebraIdealCondition.totalDegreeEqZero {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ} (h : w.SubalgebraIdealCondition ω Y ζ) : ω.ValFrameCondition Y ζ := h.1

theorem SubalgebraIdealCondition.subalgebraInProof_10 {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ} (h : w.SubalgebraIdealCondition ω Y ζ) : w.subalgebraInProof ω := h.2.1

def AlgebraMapCondition_4 (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (T' : ℝ) : Prop :=
  SubringOrderExponentTestData c sc g T' ∧ w.SubalgebraIdealCondition sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.algebraMapInProof ^ 10 ≤ T'

def RpowNonnegCondition (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) : Prop := ParWidthFactorialBoundTestData c sc g ∧ w.AlgebraMapCondition_4 c sc g sc.T

theorem AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe {c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {T' : ℝ} (hW : w.AlgebraMapCondition_4 c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.AlgebraMapCondition_4 c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩, hPowIdentity_14, hAlgebraMapLeT⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have logInProof_149 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ logInProof_149 hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, h6Impl, fun P hP => ?_, h8Impl⟩, SubalgebraIdealCondition.mono w hinv hPowIdentity_14, hAlgebraMapLeT⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
