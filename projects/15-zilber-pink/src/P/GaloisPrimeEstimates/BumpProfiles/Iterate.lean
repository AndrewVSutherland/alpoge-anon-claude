module
public import P.GaloisPrimeEstimates.BumpProfiles.SqrtIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.ToNNReal
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.LeSqrtSqrt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MvPolynomialReflMoveIntegerCases
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def CuspFormCondition (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => e (μ / l)) (fun _ => q) B err

def MeasurableIccCondition (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem MeasurableIccCondition.measurableNNReal {l : ℝ} {e : ℝ → ℝ≥0} (h : MeasurableIccCondition l e) (k : ℕ) : MeasurableIccCondition l (measurableNNReal k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurableInProof_2 k hm, fun x => (maxLeTsubLeSelfLe k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (maxLeTsubLeSelfLe k e x)).trans (hx x hx0), fun x hNeInProof => hs x ?_⟩
  intro h0
  apply hNeInProof
  exact le_antisymm ((maxLeTsubLeSelfLe k e x).trans h0.le) (by positivity)

theorem MeasurableIccCondition.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : MeasurableIccCondition l e) (k n : ℕ) :
    MeasurableIccCondition l ((ZeroFreeHalfPlane.measurableNNReal k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.measurableNNReal k)

theorem sqrtIdentity : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → MeasurableIccCondition l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    CuspFormCondition w ω S l e q₀ B err →
    CuspFormCondition w ω S l (measurableNNReal k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (measurableNNReal k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := sqrtIdentity_2
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl hPowLeG_3 he hValueNonneg_30 hk3 hKStrictBound hb hbL hbq hq hB
    hErrBound hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have hAlgebraMapNeZero : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, uniformPoints⟩ := he
  have hfunImpl : (fun μ => toNNRealInProof_16 l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (toNNRealIdentity_8 hAlgebraMapNeZero e)
  have hElimIdentity_6 : (fun μ => measurableNNReal k (toNNRealInProof_16 l e) μ / l.toNNReal) = fun μ => measurableNNReal k e (μ / l) := by
    rw [measurableNNRealEqToNNReal hAlgebraMapNeZero]; exact funext (toNNRealIdentity_8 hAlgebraMapNeZero _)
  have hmeas : Measurable (toNNRealInProof_16 l e) := by
    unfold toNNRealInProof_16
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have hbdImpl : ∀ μ, (toNNRealInProof_16 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [toNNRealInProof_16, NNReal.coe_mul, Real.coe_toNNReal l hAlgebraMapNeZero.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have hmuImpl : ∀ μ, 0 ≤ μ → (toNNRealInProof_16 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ hAlgebraMapNeZero.le)
    simp only [toNNRealInProof_16, NNReal.coe_mul, Real.coe_toNNReal l hAlgebraMapNeZero.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this hAlgebraMapNeZero.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, toNNRealInProof_16 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have hNeInProof : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [toNNRealInProof_16, h0])
    obtain ⟨h1, h2⟩ := uniformPoints _ hNeInProof
    constructor
    · exact (div_le_div_iff_of_pos_right hAlgebraMapNeZero).mp h1
    · have := (div_le_iff₀ hAlgebraMapNeZero).mp h2; linarith
  have hinImpl : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => toNNRealInProof_16 l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [hfunImpl]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (toNNRealInProof_16 l e) hreg hL hLc hS hP hl hPowLeG_3 hmeas hbdImpl hmuImpl hsupp hValueNonneg_30 hk3 hKStrictBound
    hb hbL hbq hq hB hErrBound hq₀ hinImpl
  rw [hElimIdentity_6] at h1
  unfold CuspFormCondition
  refine monoInProof w h1 (le_of_eq ?_) le_rfl
  rw [measurableNNRealEqToNNReal hAlgebraMapNeZero, toNNRealEqIntegral hAlgebraMapNeZero, toNNRealEqIntegral hAlgebraMapNeZero]
  field_simp

end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane
