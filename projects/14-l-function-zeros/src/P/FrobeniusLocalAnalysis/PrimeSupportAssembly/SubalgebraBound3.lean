module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory.FloorEqIffFloorLtTheory

theorem expIff_6 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem expIff_2 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem expIffMul {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, expIff_6 ha, expIff_2 ha]
  exact and_comm

theorem iocIffLog {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have hSingleEqFinsupp : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := expIffMul (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [hSingleEqFinsupp] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem subalgebraNonneg {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (b : Fin subalgebraInProof.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ subalgebraInProof.repEqZero b τ u := by
  unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold polyInProof
  split_ifs <;> positivity

theorem subalgebraBound_4 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ bi : Fin subalgebraInProof.I × Fin R.evalIdentity_12, ∃ g : TendstoFinsetSumCondition, subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ subalgebraInProof.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ subalgebraInProof.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      MeasurableBddAboveCarrier.subringInProof_3 g subalgebraInProof.sc.n (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ 8, fun subalgebraInProof R hx bi => ?_⟩
  have hSubalgebraEqPowNonneg : (8 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, initInProof_2, -⟩ := hx₁ subalgebraInProof R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have hT : (100 : ℝ) ≤ subalgebraInProof.sc.T := subalgebraInProof.sc.tEqLeSelfPowLe
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (by positivity) subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have ha₀ : 0 < subalgebraInProof.a₀ := by unfold QuantitativeNeZeroStartScData.a₀; positivity
  have hValueNonneg_21 : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hValuePos_9
  have rEqZero : 0 < R.valuationBound_2 := by unfold SubalgebraGamPrimitiveElementData.valuationBound_2; positivity
  have hValuationBoundEqBy : R.valuationBound_2 ≤ 1 / 50 := by
    unfold SubalgebraGamPrimitiveElementData.valuationBound_2
    exact (div_le_self hValueNonneg_21.le hM).trans subalgebraInProof.hLe_3
  have hValuationBoundIdentity_5 : R.valuationBound_2 ≤ 1 / 10 := by linarith
  obtain ⟨hPolynomialGtAlgebraMap, hLogEqBy_42⟩ := logPos_22 rEqZero hValuationBoundIdentity_5
  have hAlgebraMapIdentity_40 : (0 : ℝ) < logInProof_59 R.valuationBound_2 := by exact_mod_cast hPolynomialGtAlgebraMap
  have hSubalgebraEqBy_2 : subalgebraInProof.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.hANonneg
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.hSubalgebraBound_2
  have hq0Impl : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.shiftLastCoord := by
    unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
    have h8Impl : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have hLogIdentity_84 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hLogIdentity_3 := Real.log_two_lt_d9
  have hEvalIdentityEqIsLt : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.evalIdentity_12 := by exact_mod_cast bi.2.isLt
  have hpc : (R.evalIdentity_12 : ℝ) * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) ≤ R.shiftLastCoord + 2 * Real.log 2 := by
    have hm : 0 < R.valuationBound_2 * logInProof_59 R.valuationBound_2 := mul_pos rEqZero hAlgebraMapIdentity_40
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.shiftLastCoord) hm.le)
    have hEvalIdentityEqShiftLastCoord : (R.evalIdentity_12 : ℝ) = ⌈R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2)⌉₊ + 1 := by
      unfold SubalgebraGamPrimitiveElementData.evalIdentity_12 logInProof_54
      push_cast
      ring
    rw [hEvalIdentityEqShiftLastCoord]
    have h1 : ((⌈R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2)⌉₊ : ℝ) + 1) * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) ≤
        (R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2) + 2) * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℤ, M = ⌈R.shiftLastCoord / R.valuationBound_2⌉ + ((bi.2 : ℕ) + 1) * (logInProof_59 R.valuationBound_2 : ℤ) := ⟨_, rfl⟩
  have hk1Impl : R.shiftLastCoord ≤ (⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℝ) * R.valuationBound_2 := (div_le_iff₀ rEqZero).mp (Int.le_ceil _)
  have hk2Impl : (⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℝ) * R.valuationBound_2 < R.shiftLastCoord + R.valuationBound_2 := by
    have := Int.ceil_lt_add_one (R.shiftLastCoord / R.valuationBound_2)
    have h := mul_lt_mul_of_pos_right this rEqZero
    rwa [add_mul, div_mul_cancel₀ _ rEqZero.ne', one_mul] at h
  have hMc : (M : ℝ) * R.valuationBound_2 =
      (⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℝ) * R.valuationBound_2 + (((bi.2 : ℕ) : ℝ) + 1) * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) := by
    rw [hMdefImpl]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) ≤ R.evalIdentity_12 * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) :=
    mul_le_mul_of_nonneg_right hEvalIdentityEqIsLt (mul_pos rEqZero hAlgebraMapIdentity_40).le
  have hULtSubalgebra : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.valuationBound_2 * logInProof_59 R.valuationBound_2) := by positivity
  have hE1 : R.shiftLastCoord ≤ (M : ℝ) * R.valuationBound_2 := by linarith
  have hE2Impl : (M : ℝ) * R.valuationBound_2 ≤ 3 * R.shiftLastCoord := by linarith
  have hExpPosIdentity : 0 < subalgebraInProof.a₀ * Real.exp (-((M : ℝ) * R.valuationBound_2)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨subalgebraInProof.a₀ * Real.exp (-((M : ℝ) * R.valuationBound_2)), R.valuationBound_2, logInProof_59 R.valuationBound_2, hExpPosIdentity, rEqZero, hValuationBoundEqBy⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.shiftLastCoord) := by
      unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log hq0Impl]
    show subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 ≤ subalgebraInProof.a₀ * Real.exp (-((M : ℝ) * R.valuationBound_2))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, expIff_2 ha₀]
    exact hE2Impl
  ·
    have hq1Impl : (R.q₀ : ℝ) = Real.exp R.shiftLastCoord := by unfold SubalgebraGamPrimitiveElementData.shiftLastCoord; rw [Real.exp_log hq0Impl]
    show subalgebraInProof.a₀ * Real.exp (-((M : ℝ) * R.valuationBound_2)) ≤ subalgebraInProof.a₀ / R.q₀
    rw [hq1Impl, div_eq_mul_inv, ← Real.exp_neg, expIff_2 ha₀]
    exact hE1
  ·
    show (logInProof_59 R.valuationBound_2 : ℝ) ≤ subalgebraInProof.x ^ (a + 12)
    have hW1Impl : (logInProof_59 R.valuationBound_2 : ℝ) ≤ Real.log 2 / R.valuationBound_2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) rEqZero.le)
    have hW2Impl : Real.log 2 / R.valuationBound_2 ≤ 1 / R.valuationBound_2 := div_le_div_of_nonneg_right (by linarith) rEqZero.le
    have hxa : (subalgebraInProof.x ^ (a + 7))⁻¹ ≤ R.valuationBound_2 := by
      have h1 : subalgebraInProof.x ^ (-a) * subalgebraInProof.x ^ (-7 : ℝ) ≤ subalgebraInProof.η * subalgebraInProof.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right subalgebraInProof.hPowBound_8 (by positivity)
      have h2 : subalgebraInProof.x ^ (-a) * subalgebraInProof.x ^ (-7 : ℝ) = (subalgebraInProof.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.hSubalgebraBound_8
      unfold SubalgebraGamPrimitiveElementData.valuationBound_2
      linarith
    have hinv : 1 / R.valuationBound_2 ≤ subalgebraInProof.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) rEqZero).mp hxa
    have hmono : subalgebraInProof.x ^ (a + 7) ≤ subalgebraInProof.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((logInProof_59 R.valuationBound_2 : ℝ) * R.valuationBound_2) ≤ 2
    calc Real.exp ((logInProof_59 R.valuationBound_2 : ℝ) * R.valuationBound_2) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have hSLeMul : ∀ τ u, R.S (.inr bi) τ u ≤ subalgebraInProof.sc.n := by
      intro τ u
      show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u ≤ subalgebraInProof.sc.n
      unfold logInProof_36
      split_ifs
      · exact nBound_6 (fun τ u => subalgebraNonneg subalgebraInProof bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, hBoxConditionGtAlgebraMap⟩ := initInProof_2 (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := hBoxConditionGtAlgebraMap τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show logInProof_63 subalgebraInProof.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold logInProof_63
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := hSLeMul τ (Real.log (subalgebraInProof.a₀ / μ))
      have h2 : (subalgebraInProof.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have hMinpolyIdentity_3 : 0 < μ := lt_trans (mul_pos hExpPosIdentity (Real.exp_pos _)) hμ.1
      have hLtTransIdentity_2 : 0 < μ' := lt_trans (mul_pos hExpPosIdentity (Real.exp_pos _)) hμ'.1
      have hc := (iocIffLog ha₀ rEqZero hMinpolyIdentity_3 M t).mp hμ
      have hc' := (iocIffLog ha₀ rEqZero hLtTransIdentity_2 M t).mp hμ'
      have hstepImpl := logInProof_98 (L := R.shiftLastCoord) (n := subalgebraInProof.sc.n) (F := subalgebraInProof.repEqZero bi.1) rEqZero (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (subalgebraInProof.a₀ / μ)) = R.S (.inr bi) τ (Real.log (subalgebraInProof.a₀ / μ')) := by
        show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ (Real.log (subalgebraInProof.a₀ / μ)) =
          logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ (Real.log (subalgebraInProof.a₀ / μ'))
        rw [hstepImpl (Real.log (subalgebraInProof.a₀ / μ)), hstepImpl (Real.log (subalgebraInProof.a₀ / μ')), hc, hc']
      show logInProof_63 subalgebraInProof.a₀ (R.S (.inr bi) τ) d μ = logInProof_63 subalgebraInProof.a₀ (R.S (.inr bi) τ) d μ'
      unfold logInProof_63
      rw [e1]
      simp only [hMinpolyIdentity_3, hLtTransIdentity_2, true_and]
    ·
      show logInProof_63 subalgebraInProof.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold logInProof_63
      rw [ite_eq_right_iff]
      rintro ⟨hMinpolyIdentity_3, hlt⟩
      exfalso
      have hNeInProof : R.S (.inr bi) τ (Real.log (subalgebraInProof.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have hinImpl : ((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * logInProof_59 R.valuationBound_2) * R.valuationBound_2 ≤
            Real.log (subalgebraInProof.a₀ / μ) ∧
          Real.log (subalgebraInProof.a₀ / μ) < ((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * logInProof_59 R.valuationBound_2) * R.valuationBound_2 := by
        by_contra hcon
        apply hNeInProof
        apply logEqZero_8 rEqZero hValuationBoundIdentity_5
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (subalgebraInProof.a₀ / μ) / R.valuationBound_2⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.shiftLastCoord / R.valuationBound_2⌉ + ((bi.2 : ℕ) : ℤ) * (logInProof_59 R.valuationBound_2 : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ rEqZero]
        push_cast
        exact hinImpl.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ rEqZero, hMdefImpl]
        push_cast
        exact hinImpl.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have htKImpl : t < logInProof_59 R.valuationBound_2 := by
        have : (t : ℤ) < (logInProof_59 R.valuationBound_2 : ℤ) := by rw [ht, hMdefImpl]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (subalgebraInProof.a₀ * Real.exp (-((M : ℝ) * R.valuationBound_2)) * Real.exp (t * R.valuationBound_2))
          (subalgebraInProof.a₀ * Real.exp (-((M : ℝ) * R.valuationBound_2)) * Real.exp ((t + 1) * R.valuationBound_2)) := by
        rw [iocIffLog ha₀ rEqZero hMinpolyIdentity_3 M t, ← hN]
        omega
      exact hoff t htKImpl hmem
    ·
      intro k μ
      show logInProof_63 subalgebraInProof.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold logInProof_63
      split_ifs <;> simp

end IsGaloisScTheory.FloorEqIffFloorLtTheory

end ArtinLSeries
