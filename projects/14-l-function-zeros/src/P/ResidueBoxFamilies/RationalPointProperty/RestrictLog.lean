module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.RationalPointFamZMod
public import P.ResidueBoxFamilies.UniformVariables.RangeLeCard
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard
public import P.ResidueBoxFamilies.UniformVariables.ComapSubmodule3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem bijectiveGt {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => zMod_2 a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => zMod_2 a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem zModGtRestrict_3 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : FamImpl w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (inrInProof_38 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (realInProof_98 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (p α)) (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α))
    (h₀ : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) y (δ * √(Fintype.card σ))) :
    Le zMod_2 (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (restrictImpl 1 q' y)
      ((δ + oneInProof sc 1) * √(Fintype.card σ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hT2Impl : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hM0Impl : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hAddBound_31 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have hPowEqBy_381 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT2Impl
  have hqQ : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact inrInProof_38 α
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hPosOfNeZeroIdentity_5 : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have hLogLePow_13 : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have hLogLeIffLeExp : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (hCastPosIdentity α).le (one_le_pow₀ coefficientNormInProof)) (inrInProof_38 α)
    exact le_trans (Real.log_le_log (hCastPosIdentity α) hLogLeIffLeExp) (le_trans (logInProof_167 α) hPowEqPowLePowRight_4)
  have h₁ := ValAddOfLtValCastOfLtTheory.zModGt_44 (sc := sc) q' J₀ y h₀ hPowEqBy_381 hAddBound_31 hqQ hLogLePow_13
  have hn := ValAddOfLtValCastOfLtTheory.comapSubmodule_6 hT hσ hQ logInProof_167 J₀ J
  have hMod := ValAddOfLtValCastOfLtTheory.famGtCard_3 hT hσ logInProof_167 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := ValAddOfLtValCastOfLtTheory.rangeLeCard (Q₀ := Q₀) coefficientNormInProof hq realInProof_98
  have inlInProof_57 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ coefficientNormInProof (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 hT0Impl.le
        _ = sc.T ^ 4 := by ring
    have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ hPowEqPowLePowRight_4
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := FamilyOperations.actInProof_5 (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => zMod_2 B V.1)
    (fun d => bijectiveGt (Q₀ := Q) d.1) (ValAddOfLtValCastOfLtTheory.zModGt_10 (Q₀ := Q₀) (Q := Q)) 1 hn hMod inlInProof_57 hτ1
    (by simpa only using hw) h₁
  have h₃ := pushInProof_2 (hMap_290 := zMod_2) (fun _ _ => rfl) h₂
  refine actInProof h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => logInProof_167 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := ValAddOfLtValCastOfLtTheory.sqrtLeAdd hT hM0Impl hσ inlInProof_57 (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem restrictLog (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : FamImpl w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)))
    (h : AlgebraMapCondition_2 sc p y lo U δ) : AlgebraMapCondition_2 sc p (restrictImpl 1 q' y) lo (U - 10 * Real.log sc.T) (δ + oneInProof sc 2) := by
  intro Q _ hQq mvPowerSeriesPderiv_2 J
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_42 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with maxInProof_129
  have hExpBound_15 : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have hPosOfNeZeroIdentity_5 : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (hCastPosIdentity α) (pow_pos hT0Impl 10)) (le_max_left _ _)) (hExpBound_15 α)
  have hNeZeroEqNe_2 : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (hPosOfNeZeroIdentity_5 α).ne'⟩
  have hMapDivIdentity_2 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (hExpBound_15 α)
  have hMapSubLeIdentity : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (hExpBound_15 α)
  have idealMvPolynomial_4 : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log hT0Impl]
  have hLogIdentity_61 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (hCastPosIdentity α)).mp (by linarith [hLogLeU α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (hQPos α)).mp (by linarith [(mvPowerSeriesPderiv_2 α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [idealMvPolynomial_4 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have hm2Impl : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [idealMvPolynomial_4 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have hE1 : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [hLogLeU α])
    have hT2Impl : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ coefficientNormInProof (by norm_num))
    have hSupportSupLeMul : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [idealMvPolynomial_4 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (hCastPosIdentity α) (pow_pos hT0Impl 10)).le (le_max_left _ _))
    have hmax := max_le hm1 hm2Impl
    refine (Real.log_le_iff_le_exp (hPosOfNeZeroIdentity_5 α)).mpr ?_
    rw [hSupportSupLeMul]
    nlinarith
  have hLogIdentity_132 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (mvPowerSeriesPderiv_2 α).1 (Real.log_le_log (hQPos α) ?_)
    refine le_trans ?_ (hMapSubLeIdentity α)
    exact le_mul_of_one_le_right (hQPos α).le (one_le_pow₀ coefficientNormInProof)
  have hCastGtIdentity := hex Q₀ hMapDivIdentity_2 (fun α => ⟨hLogIdentity_132 α, by linarith [hLogIdentity_61 α]⟩)
  let J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (p α) := fun α => (hCastGtIdentity α).some
  have h₀ := h Q₀ hMapDivIdentity_2 (fun α => ⟨hLogIdentity_132 α, hLogIdentity_61 α⟩) J₀
  have logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogIdentity_61 α]
  have realInProof_98 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have hPosOfNeZeroIdentity_2 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hPosOfNeZeroIdentity_2
      _ ≤ Q α := hQq α
  have he : oneInProof sc 1 ≤ oneInProof sc 2 := by
    unfold oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  exact actInProof (zModGtRestrict_3 hT hσ hq y hMapDivIdentity_2 hMapSubLeIdentity realInProof_98 logInProof_167 J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinLSeries.ResidueFamilyEstimates
