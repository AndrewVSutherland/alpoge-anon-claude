module
public import P.GaloisPrimeEstimates.ProfileRealization.SqrtIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.PrimesNumberField
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.LeSqrtSqrt
public import P.GaloisPrimeEstimates.BumpProfiles.Iterate

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace MvPolynomialReflMoveIntegerCases

def CuspFormCondition {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => e (μ / l)) β (fun _ => q) B err

theorem sqrtIdentity (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Ls ^ c ≤ S → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.MeasurableIccCondition l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ Ls ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * Ls → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    CuspFormCondition w ω S l e β q₀ B err →
    CuspFormCondition w ω S l (measurableNNReal k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (measurableNNReal k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * Ls ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.sqrtIdentity_2 L
  refine ⟨c, fun w ω β S G Ls l B err k b q q₀ _ _ e hreg hAlgebraMapLeT hL hLc hS hP hl hPowLeG_3 he hValueNonneg_30 hk3 hKStrictBound hb hbL hbq hq hB
    hErrBound hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hAlgebraMapNeZero : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, uniformPoints⟩ := he
  have hfunImpl : (fun μ => ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e μ / l.toNNReal) = fun μ => e (μ / l) :=
    funext (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealIdentity_8 hAlgebraMapNeZero e)
  have hElimIdentity_6 : (fun μ => measurableNNReal k (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e) μ / l.toNNReal) = fun μ => measurableNNReal k e (μ / l) := by
    rw [ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.measurableNNRealEqToNNReal hAlgebraMapNeZero]; exact funext (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealIdentity_8 hAlgebraMapNeZero _)
  have hmeas : Measurable (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e) := by
    unfold ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have hbdImpl : ∀ μ, (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16, NNReal.coe_mul, Real.coe_toNNReal l hAlgebraMapNeZero.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have hmuImpl : ∀ μ, 0 ≤ μ → (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ hAlgebraMapNeZero.le)
    simp only [ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16, NNReal.coe_mul, Real.coe_toNNReal l hAlgebraMapNeZero.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this hAlgebraMapNeZero.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have hNeInProof : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16, h0])
    obtain ⟨h1, h2⟩ := uniformPoints _ hNeInProof
    constructor
    · exact (div_le_div_iff_of_pos_right hAlgebraMapNeZero).mp h1
    · have := (div_le_iff₀ hAlgebraMapNeZero).mp h2; linarith
  have hinImpl : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) =>
      digitsInProof fun μ => ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e μ / l.toNNReal) β (fun _ => q₀) B err := by
    rw [hfunImpl]; exact h
  have h1 := hc w ω β S G Ls l B err k b q q₀ (ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealInProof_16 l e) hreg hAlgebraMapLeT hL hLc hS hP hl hPowLeG_3 hmeas hbdImpl hmuImpl
    hsupp hValueNonneg_30 hk3 hKStrictBound hb hbL hbq hq hB hErrBound hq₀ hinImpl
  rw [hElimIdentity_6] at h1
  unfold CuspFormCondition
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.MvPolynomialReflMoveIntegerCases.monoInProof w h1 (le_of_eq ?_) le_rfl
  rw [ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.measurableNNRealEqToNNReal hAlgebraMapNeZero, ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealEqIntegral hAlgebraMapNeZero, ZeroFreeHalfPlane.MvPolynomialReflMoveIntegerCases.toNNRealEqIntegral hAlgebraMapNeZero]
  field_simp

end MvPolynomialReflMoveIntegerCases

end ZeroFreeHalfPlane.Field.QuantitativeImpl
