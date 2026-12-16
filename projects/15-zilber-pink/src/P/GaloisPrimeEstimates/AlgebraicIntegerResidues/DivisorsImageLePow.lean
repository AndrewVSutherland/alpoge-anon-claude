module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExpIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MeasurableSetNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

theorem divisorsImageLePow (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (hvImpl : v ≤ P) :
    eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 divisorsImage.X (fun o => ((v : ℤ) : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o)) o ≠
      w.submoduleInProof_5 1 divisorsImage.X o + ((v : ℤ) : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (IsGaloisNeZeroTheory_6.submoduleLeCard divisorsImage (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := divisorsImage.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := divisorsImage.hAlgebraicNumbersLeCard.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hPowEqPolynomial : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ hPowEqPolynomial]
  push_cast
  have hQ : (0 : ℝ) ≤ AlgebraicNumbersImpl (.inr divisorsImage.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * AlgebraicNumbersImpl (.inr divisorsImage.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * AlgebraicNumbersImpl (.inr divisorsImage.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * AlgebraicNumbersImpl (.inr divisorsImage.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * AlgebraicNumbersImpl (.inr divisorsImage.j) := by ring
    _ ≤ sc.T ^ c * AlgebraicNumbersImpl (.inr divisorsImage.j) := by gcongr
    _ = AlgebraicNumbersImpl (.inr divisorsImage.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MeasurableSetNNRealTheory
