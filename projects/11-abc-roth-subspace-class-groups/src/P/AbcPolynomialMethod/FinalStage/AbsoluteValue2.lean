import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData
import P.AbcPolynomialMethod.FinalStage.Valuation
import P.AbcPolynomialMethod.FinalStage.ValuationIdentityEqPadicValRat
import P.AbcPolynomialMethod.FinalStage.PowIdentityHcoord

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open NumberField IsDedekindDomain NumberFieldAbc.FinalStage
  NumberFieldAbc.primeAlgebraicNumbers

namespace ArithmeticVariantsCondition_30

section Base
variable {L : Type} [Field L] [NumberField L]

def nNReal_2 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 /
    (SharpInequalityReduction.sInfMatrixGt w (q : L) : ℝ)), by positivity⟩

theorem oneLtNNReal {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) : 1 <
    nNReal_2 w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIdentityPos hw))

theorem adicAbvEqPow {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) {y : L} (hy :
    y ≠ 0) :
    w.adicAbv (oneLtNNReal hw) y = (q : ℝ) ^ (-SharpInequalityReduction.clsInProof_2 w q y) := by
  have hvImpl : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (oneLtNNReal hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow]
  have h1 : (WithZero.unzero hvImpl).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero hvImpl]
    rfl
  rw [h1, show ((nNReal_2 w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (SharpInequalityReduction.sInfMatrixGt w (q : L) : ℝ))
      from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt]
  push_cast
  ring

end Base

section SubalgebraAbsoluteValueCondition
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def absoluteValueInProof_3 (ψ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) :
    AbsoluteValue F ℝ :=
  (w.adicAbv (oneLtNNReal hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem absoluteValueEqPow (ψ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w
    q) {y : F} (hy : y ≠ 0) :
    absoluteValueInProof_3 ψ hw y = (q : ℝ) ^ (-SharpInequalityReduction.clsInProof_2 w q (ψ y)) :=
  adicAbvEqPow hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem isNonarchimedeanAbsoluteValue_2 (ψ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw :
    SharpInequalityReduction.AlgebraMapDefsCondition w q) :
    IsNonarchimedean (absoluteValueInProof_3 ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (oneLtNNReal hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem absoluteValueEqPadicNorm (ψ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w
    q) (z : ℚ) :
    absoluteValueInProof_3 ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (SharpInequalityReduction.sInfMatrixGt w (q : L) : ℝ) ≠ 0 :=
      by exact_mod_cast (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIdentityPos hw).ne'
  rw [absoluteValueEqPow ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, SharpInequalityReduction.clsInProof_2,
      primeAlgebraicNumbers.IntValuationEqOneIffPrimePowTheory.valuationIdentityEqPadicValRat_2 hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem logbIdentity (ψ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw :
    SharpInequalityReduction.AlgebraMapDefsCondition w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (absoluteValueInProof_3 ψ hw y) = SharpInequalityReduction.clsInProof_2 w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [absoluteValueEqPow ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end SubalgebraAbsoluteValueCondition

theorem maxBound_35 (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤
    max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith

section BelowInProof
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem valuationIdentityIdentity_54 {ψ : F →ₐ[ℚ] L} {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition
    w q) {P : SharpInequalityReduction.heightOneSpectrum_3 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    SharpInequalityReduction.clsInProof_2 w q (ψ y) = (SharpInequalityReduction.sInfMatrixGt P y : ℝ) / (SharpInequalityReduction.sInfMatrixGt P
        (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have hValuationEqZeroLtIff_4 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have hValueNeZero : π ≠ 0 := (Valuation.ne_zero_iff _).1 hValuationEqZeroLtIff_4
  have hMapNeZeroIffDistinct_2 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 hValueNeZero
  have key : ∀ z : F, z ≠ 0 → SharpInequalityReduction.sInfMatrixGt w (ψ z) = SharpInequalityReduction.sInfMatrixGt P z *
      SharpInequalityReduction.sInfMatrixGt w (ψ π) := by
    intro z hz
    have hValuationEqOne_3 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ SharpInequalityReduction.sInfMatrixGt P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ hValueNeZero)
    have differentiableOnEqExp : WithZero.log (P.valuation F (z / π ^ SharpInequalityReduction.sInfMatrixGt P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div hValuationEqOne_3 (zpow_ne_zero _ hValuationEqZeroLtIff_4), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [SharpInequalityReduction.sInfMatrixGt]
    have hAsIdealIff : P.valuation F (z / π ^ SharpInequalityReduction.sInfMatrixGt P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), differentiableOnEqExp,
          WithZero.exp_zero]
    have hwu := (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIff_13 hP hu).1 hAsIdealIff
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have hValuationDistinct_5 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 hMapNeZeroIffDistinct_2
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ hValuationDistinct_5),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show SharpInequalityReduction.sInfMatrixGt w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show SharpInequalityReduction.sInfMatrixGt w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have hValuationEqBy_13 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < SharpInequalityReduction.sInfMatrixGt w (ψ π) := primeAlgebraicNumbers.OrderOfDvdCardNpowMemZpowersTheory_2.valuationIdentityPos_3 w hMapNeZeroIffDistinct_2 ((hP
      π).1 hValuationEqBy_13)
  have hq : SharpInequalityReduction.sInfMatrixGt w (q : L) = SharpInequalityReduction.sInfMatrixGt P (q : F) * SharpInequalityReduction.sInfMatrixGt w
      (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [SharpInequalityReduction.clsInProof_2, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem valuationIdentityPos_4 {ψ : F →ₐ[ℚ] L} {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition
    w q) {P : SharpInequalityReduction.heightOneSpectrum_3 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < SharpInequalityReduction.sInfMatrixGt P (q :
        F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIffAsIdeal w q).2 hw.2
  exact primeAlgebraicNumbers.OrderOfDvdCardNpowMemZpowersTheory_2.valuationIdentityPos_3 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem logBound_188 (ψ : F →ₐ[ℚ] L) {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition
    w q) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) :
    SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ y) ≤ max (SharpInequalityReduction.clsInProof_2 w q
        (ψ y)) (SharpInequalityReduction.clsInProof_2 w q (ψ (1 - y))) := by
  unfold SharpInequalityReduction.maxInProof_10
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply maxBound_35
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : absoluteValueInProof_3 ψ hw y < 1 := by
    rw [absoluteValueEqPow ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : absoluteValueInProof_3 ψ hw (1 - y) < 1 := by
    rw [absoluteValueEqPow ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := isNonarchimedeanAbsoluteValue_2 ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end BelowInProof

end ArithmeticVariantsCondition_30

open ArithmeticVariantsCondition_30 in
theorem oneLtFinrankPos : ArithmeticVariantsCondition_30 := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 lmulCharpoly_4 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have hq0Impl : (0 : ℝ) < q := by linarith
  have hd0Impl : 0 < d := hd ▸ Module.finrank_pos
  have logHeightLeNum := absoluteValueEqPadicNorm ψ hw
  set A := absoluteValueInProof_3 ψ hw with hA
  have hValuationIdentityIdentity_25 : ∀ f ∈ 𝒮, A (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [logHeightLeNum]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 lmulCharpoly_4 (Or.inl (isNonarchimedeanAbsoluteValue_2 ψ hw)) hValuationIdentityIdentity_25
  have hx1Impl : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = SharpInequalityReduction.clsInProof_2 w q (ψ x₀) := logbIdentity ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = SharpInequalityReduction.clsInProof_2 w q (ψ (1 - x₀)) :=
      logbIdentity ψ hw hx1Impl
  have lc : -Real.logb q (A (FinalStage.valuationIdentity_5 x₀ u)) = SharpInequalityReduction.clsInProof_2 w q (ψ (FinalStage.valuationIdentity_5 x₀
      u)) := logbIdentity ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos hx1Impl
  have pc : 0 < A (FinalStage.valuationIdentity_5 x₀ u) := A.pos hs
  have hcusp := logBound_188 ψ hw hx0 hx1
  have hminImpl : Real.logb q (min (A x₀) (A (1 - x₀))) ≤
      -max (SharpInequalityReduction.clsInProof_2 w q (ψ x₀)) (SharpInequalityReduction.clsInProof_2 w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (SharpInequalityReduction.clsInProof_2 w q (ψ x₀)) (SharpInequalityReduction.clsInProof_2 w q (ψ (1 -
        x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun hDLtQ => ?_, fun hDLtQ ρ hρ hcong hvalImpl P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, logHeightLeNum, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero),
          padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg hq0Impl.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have differentiableOnEqExp := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow,
        Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow hq0Impl hq.ne'] at differentiableOnEqExp
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 hDLtQ logHeightLeNum
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, absoluteValueEqPow ψ hw hx0]
      simp [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt, hvalImpl]
    have hlt := (h2 q hw.1 hDLtQ logHeightLeNum).2 ρ hρ hcong hA1
    have hpos : 0 < SharpInequalityReduction.clsInProof_2 w q (ψ (FinalStage.valuationIdentity_5 x₀ u)) := by
      rw [hA, absoluteValueEqPow ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have realInProof_31 : (0 : ℝ) < SharpInequalityReduction.sInfMatrixGt P (q : F) := by exact_mod_cast valuationIdentityPos_4 hw hP
    rw [valuationIdentityIdentity_54 hw hP hs] at hpos ⊢
    have hPs : 0 < SharpInequalityReduction.sInfMatrixGt P (FinalStage.valuationIdentity_5 x₀ u) :=
        by exact_mod_cast (div_pos_iff_of_pos_right realInProof_31).1 hpos
    have h1le : (1 : ℝ) ≤ SharpInequalityReduction.sInfMatrixGt P (FinalStage.valuationIdentity_5 x₀ u) :=
        by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right h1le realInProof_31.le

end ExplicitBounds.NumberFieldAbc.SymbolBound
