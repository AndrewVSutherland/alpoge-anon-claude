module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem rationalPointSqrt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)]
    (ha : e.SignIdentityWittVectorCondition a q) (ha2Impl : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : FamImpl w (Box q)} {R₁ D₁ hScInProof_31 z S S₁ realInProof_39 : ℝ} (hr : FamilyOperations.ElimBoundHRData S S₁ realInProof_39)
    (hqa : ∀ α, Real.log (e.matrixInProof_10 a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : RationalPointInProof (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.famBox_2 (ν v) y) R₁ D₁ hScInProof_31) :
    RationalPointInProof (e.famBox_7 hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (hScInProof_31 + 20 * realInProof_39) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  have hMulNonnegIdentity : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hMulEqFieldSimp : 1 ≤ S₁ * realInProof_39 := by
    have := hr.hLe_9
    rw [div_le_iff₀ hMulNonnegIdentity] at this
    linarith
  have hValueNonneg : 0 < realInProof_39 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
  have hLogEqLogNonneg_37 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hMulNonnegIdentity]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have hCardEqOneLeMulOfOneLeOfOneLe_3 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have hOneLeSqrtIdentity : 1 ≤ sg := Real.one_le_sqrt.mpr hCardEqOneLeMulOfOneLeOfOneLe_3
  have hBox_16 : sg ≤ S₁ := by nlinarith
  have differentiableOnEqExp : Real.log (sg / realInProof_39) ≤ 2 * Real.log S₁ := by
    have h1 : sg / realInProof_39 ≤ S₁ * S₁ := by
      rw [div_le_iff₀ hValueNonneg]
      nlinarith
    calc Real.log (sg / realInProof_39) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) hValueNonneg) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hMulNonnegIdentity.ne' hMulNonnegIdentity.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / realInProof_39)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have hslImpl : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.matrixInProof_10 a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.matrixInProof_10 a q α))]
    calc ∑ α, Real.log (e.matrixInProof_10 a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have hNormLeX : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.matrixInProof_10 a q) → Φ) (X : MixedSampleSpace → Box (e.matrixInProof_10 a q)), IsUniformLocal X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (ArithmeticProofFramework.ResidueGeometry.logIdentityCardBoundLe hX.1 fun ω ω' h => by rw [h]).trans
      ((ZeroFreeHalfPlane.logBound_3 hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / realInProof_39)) + 1 with hgdef
  have hLogIdentity_137 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := rationalPointComapSubmodule (e.bijectiveBijectiveIffInjectiveAnd ha wi) h
  have h2 := rationalPointLog hr 1 hρ (e.boxInProof_6 a wi) hOneLeSqrtIdentity hBox_16 (hNormLeX _) (by linarith) (by linarith) h1
  have h3 := rationalPointLog hr 1 hρ e.boxInProof_4 hOneLeSqrtIdentity hBox_16 (hNormLeX _) (by linarith) (by linarith) h2
  have h4 := rationalPointLog hr 1 hρ e.mvPowerSeries_5 hOneLeSqrtIdentity hBox_16 (hNormLeX _) (by linarith) (by linarith) h3
  have h5 := rationalPointUnivCard hr 1 hρ hOneLeSqrtIdentity hBox_16 hcard (by linarith) (by linarith) (by linarith) h4
  refine rationalPoint h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
