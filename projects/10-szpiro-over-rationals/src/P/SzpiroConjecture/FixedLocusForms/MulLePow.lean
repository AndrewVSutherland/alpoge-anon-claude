module
public import P.SzpiroConjecture.FixedLocusForms.ModularGroupGe
public import P.SzpiroConjecture.FixedLocusForms.ModularGroupDivisibility

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem mulLePow_55 (hE : CuspFormAnalyticOnNhdCondition) (hA : IsOpenDifferentiableOnCondition_5) (hL : PeriodPairAEMeasurableCondition)
    (hT : CuspFormENNRealCondition) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : QExpansionCoeffCondition f a)
    (hP : PeriodicQParamLatticeCondition (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, LatticeCondition_2 M a c L k w) :
    (k : ℝ) * starRingEndInProof L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * periodicQParam a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have hSLeUniv := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    modularGroupDivisibility hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (hSLeUniv σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact modularGroupGe hP (hk w hw)
  have hFilterIdentity_2 := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (modularGroupOut f) := by
    rw [lintegral_tsum fun σ => (hSLeUniv σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (hSLeUniv σ).2
  have hP0 : 0 ≤ modularGroupOut f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have hC0Impl : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul hC0Impl, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0Impl hP0)] at hFilterIdentity_2
  exact hFilterIdentity_2

end Corollaries
