module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PowLeLog
public import P.ResidueBoxFamilies.OrderReduction.RLeCard
public import P.ResidueBoxFamilies.OrderReduction.RLeCard3
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

section Aux

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem matrixBound_287.matrixBound_237 {e : InjectiveElimCondition Pl rInProof_4 σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (hNeInProof : e.matrixInProof_10 2 q α ≠ 0) :
    (∃ j : ℕ, e.matrixInProof_10 2 q α = 2 ^ j) ∧ e.matrixInProof_10 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.matrixInProof_10 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold InjectiveElimCondition.matrixInProof_10 at hNeInProof ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at hNeInProof ⊢
    split_ifs at hNeInProof ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at hNeInProof
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at hNeInProof ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def NeZeroMatrixCondition (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : Prop :=
  ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.matrixInProof_10 2 q α)] {D R o ε S S₁ realInProof_39 : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.matrixInProof_10 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → realInProof_39 ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : mvPolynomialInProof_2 w sc h η (matrixInProof_118 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), AlgNumberFieldDegPadicValNatData 2 ν Hn wi ∧
        ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_118 (A - 2 * θ) f) (e.matrixInProof_10 2 q)
            (D + matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * realInProof_39 + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = famZMod_2 (A - 2 * θ) q'' (univCard θ (e.famBox_7 hH.inj wi t R' hH.completionIdentityGt s.y)) ∧
          ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_118 A f)) s.y lo U δ →
            ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_118 (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem shiftUncurry (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : NeZeroMatrixCondition hS := by
  obtain ⟨cS, hSt⟩ := powLeLog_17 hS
  obtain ⟨mvPolynomialBound, argumentInProof_3⟩ := rLeCard_4
  obtain ⟨countableMvPolynomial, functionInProof⟩ := rLeCard_2
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + mvPolynomialBound + countableMvPolynomial + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A θ q _ _ D R o ε S S₁ realInProof_39 k ν Hn J ϖ lam t hH
    hE tendstoFilter_6 hSup hθ hToLexIdentity hzcImpl hfl hqz qInProof_6 hz hAlgebraMapIdentity_11 hMBound_6 submoduleFrame_36 hRBound_2 submoduleFrame_37 hCardLeR hδr hMulNonnegIdentity_15 hPowEqLeSelfPow_27 hD hDS hONonneg_2 ho hε0 hSubMemPow
    qInProof_3 hlo hLogBound_56 hUT hG submoduleFrame_38 hσ hCardEqNames hLogBoundIdentity_2 mvPolynomialInProof_1059 hPowEqLeTrans_77 s
  have hcSImpl : cS ≤ c := by omega
  have hT := hE.subfieldIdentity_2.1
  have h10Impl : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hL0Impl : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hAlgebraMapNonneg : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hL0Impl
  have hOneStrictBound_2 : 1 ≤ Θ := hz.trans submoduleFrame_36
  have hLogIdentity_86 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcSImpl) hL0Impl
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.powLeCur; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have h1Impl : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have hLogEqLogNonneg_102 : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
  have hS1 : (1 : ℝ) ≤ S := by linarith [hCardLeR.hPowLeS]
  have hPowEqOneLePow_9 : (1 : ℝ) ≤ S₁ := by linarith [hCardLeR.hPowBound_6]
  have hLogBound_44 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hLogEqLogNonneg_42 : 0 ≤ Real.log S₁ := Real.log_nonneg hPowEqOneLePow_9
  have extInProof_4 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogBound_44
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) hLogEqLogNonneg_42
  have hValueNonneg : 0 ≤ realInProof_39 := (one_div_pos.mpr (by linarith)).le.trans hCardLeR.hLe_9
  have hDivLeDivOfNonnegRightIdentity_4 : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have listHeightLog : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.wLeV
  have hLamNonneg_2 : 0 ≤ lam := by linarith [hH.powBoundInProof_15]
  have hlc : matrixLog_4 sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    matrixLogBound hcSImpl hOneStrictBound_2 hLamNonneg_2 hε0 hH.hValueNonneg_7 listHeightLog
  have hPowLeT : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 hcSImpl
  have hLogIdentity_256 : (mvPolynomialBound : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show mvPolynomialBound ≤ c by omega)) hL0Impl
  have hLogIdentity_307 : (countableMvPolynomial : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show countableMvPolynomial ≤ c by omega)) hL0Impl
  have hSqrtBound_6 : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right hPowLeT
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.hValuePos_2.le _)) (Real.sqrt_nonneg _))
  have hab := mulBoundInProof_76 hE.subfieldIdentity_2 hδr
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hMatrixIdentity_101 : ∀ α, (0 : ℝ) < e.matrixInProof_10 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.matrixInProof_10 2 q α))
  have hqa : ∀ α, Real.log (e.matrixInProof_10 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.matrixInProof_10 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := matrixBound_287.matrixBound_237 hH.primrecGtPow_2 α (NeZero.ne (e.matrixInProof_10 2 q α))
    have h1Impl : ((e.matrixInProof_10 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.matrixInProof_10 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (hMatrixIdentity_101 α) h1Impl
    have a2 := Real.log_le_log (hCastPosIdentity α) h2'
    rw [Real.log_mul (by norm_num) (hCastPosIdentity α).ne'] at a1
    rw [Real.log_mul (by norm_num) (hMatrixIdentity_101 α).ne'] at a2
    constructor <;> linarith
  have hValuedStrictBound : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.matrixInProof_10 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.matrixInProof_10 2 q α ∧ (e.matrixInProof_10 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hL0Impl
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ coefficientNormInProof
    have hTraceIdentity : sc.T ^ n ≤ (e.matrixInProof_10 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos hLtOfLtOfLeIdentity n) (hMatrixIdentity_101 α), Real.log_pow]
      linarith [(hLogBoundIdentity_2 α).2]
    obtain ⟨p2, -, -⟩ := matrixBound_287.matrixBound_237 hH.primrecGtPow_2 α (NeZero.ne (e.matrixInProof_10 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := powLeMul_41 p2 hY hTraceIdentity
    have hDPos : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (hMatrixIdentity_101 α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos hLtOfLtOfLeIdentity n)).ne' hDPos.ne',
      Real.log_mul two_ne_zero (pow_pos hLtOfLtOfLeIdentity n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose q3Impl qInProof_2 hOfNatMem qInProof_13 qInProof_5 qInProof_7 using hValuedStrictBound mvPolynomialBound (by omega)
  choose q2Impl hNatDegreeEqNatDegreeCMul hMulNeZeroDistinct_5 hAddMemIdentity_2 qInProof_14 qInProof_4 using hValuedStrictBound 4 (by omega)
  have hCardEqMono_2 : padicAlgCl cS Θ sc h η (Fintype.card σ) := padicAlgCl.mono hcSImpl hE
  have hPowEqPowLePowRight_134 : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ coefficientNormInProof hcSImpl).trans tendstoFilter_6
  have hLogIdentity_352 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hSqrtIdentity_34 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have hMatrixLogBound : D + matrixLog_4 sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have hLogIdentity_370 : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have hLogIdentity_239 : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [qInProof_3 α]
  have hSqrtIdentity_36 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have hPowEqBy_573 : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowLeT (by positivity)) hH.hValueNonneg_7
    linarith
  have hLogBound_94 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.matrixInProof_10 2 q α) :=
    fun α => ⟨by linarith [(hLogBoundIdentity_2 α).1], by linarith [(hLogBoundIdentity_2 α).2]⟩
  have hLogIdentity_368 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hPowEqLeTrans_77 α]
  obtain ⟨wi, R', hEvalGtElim, -, -, s₁, hy1, hA1⟩ := hSt hH hCardEqMono_2 hPowEqPowLePowRight_134 hSup hLogIdentity_352 qInProof_6 hqz hz hAlgebraMapIdentity_11 hMBound_6 submoduleFrame_36 hRBound_2
    submoduleFrame_37 hCardLeR hδr hSqrtIdentity_34 hPowEqLeSelfPow_27 hD hMatrixLogBound hONonneg_2 ho hε0 hSubMemPow hLogIdentity_239 hLogIdentity_370 hUT hSqrtIdentity_36 submoduleFrame_38 hσ hPowEqBy_573 hLogBound_94 mvPolynomialInProof_1059 hLogIdentity_368 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := argumentInProof_3 (U := U - Real.log Hn - 20 * Real.log sc.T) (P := matrixInProof_148 e h η lam A f)
    θ q3Impl hE.subfieldIdentity_2 (padicAlgCl.mono (by omega) hE).addLeLog (NumberFieldFinrankCondition_9.mono hUle hSup) (lamInProof_21 hH)
    (fun α => by linarith [(hqa α).2, hfl α]) qInProof_6 hz hAlgebraMapIdentity_11 hCardLeR (by linarith) hPowEqLeSelfPow_27 (by linarith)
    (fun α => by linarith [(hqa α).1, qInProof_3 α]) (by linarith) hLogBound_56 (by linarith)
    (by have h8Impl : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast hToLexIdentity
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨qInProof_2 α, qInProof_13 α, qInProof_7 α⟩) hσ hzcImpl s₁
  have hAr : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.rBound_4
  have hToNNRealEqNNReal : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast hToLexIdentity
  have fderivInProof_25 : 2 * θ ≤ A := by
    have hAddNeZero : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast hAddNeZero
  have powLePowIffRightOfLtOne : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hMulEqBy_264 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub fderivInProof_25]; push_cast; linarith
  have hMulEqTsubLeSelf : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.powBoundInProof_5
  have hPowEqPowLePowRight_46 : ∀ α, (2 * sc.T ^ 4 * q2Impl α : ℝ) ≤ 2 * sc.T ^ 10 * q2Impl α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, hy3Impl, hA3⟩ := functionInProof (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := matrixInProof_194 θ (matrixInProof_148 e h η lam A f)) (A - 2 * θ) q2Impl
    hE.subfieldIdentity_2 (padicAlgCl.mono (by omega) hE).addLeLog (NumberFieldFinrankCondition_9.mono (by linarith) hSup)
    (fun α => tsubLeTsubRightTsubLeSelf θ (lamInProof_21 hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) qInProof_6 hz hAlgebraMapIdentity_11 hCardLeR (by linarith) hPowEqLeSelfPow_27 (by linarith)
    (fun α => by linarith [(hqa α).1, qInProof_3 α]) (by linarith) hLogBound_56 (by linarith)
    hMulEqBy_264 hMulEqTsubLeSelf hNatDegreeEqNatDegreeCMul (fun α => ⟨hAddMemIdentity_2 α, (qInProof_14 α).trans (hPowEqPowLePowRight_46 α)⟩) qInProof_4 hσ (by linarith) s₂
  have hQInProof_3 := lamEqMul_3 hH hθ fderivInProof_25
  obtain ⟨s₄, hy4Impl⟩ := mvPolynomialInProof_2.existsMvPolynomial hQInProof_3 s₃
  obtain ⟨s₅, hPowEqOneLePow_16⟩ := mvPolynomialInProof_2.mono
    (D' := D + matrixLog_4 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * realInProof_39 + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', q2Impl, hMulNeZeroDistinct_5, hEvalGtElim, s₅, ?_, ?_⟩
  · rw [hPowEqOneLePow_16, hy4Impl, hy3Impl, hy2, hy1]
  · intro δ hδ
    have a3 := hA3 _ (hA2 _ (hA1 δ hδ))
    rw [hPowEqOneLePow_16, hy4Impl]
    generalize s₃.y = Y at a3 ⊢
    rw [hQInProof_3] at a3
    exact artinLSeriesAct (by linarith) (by linarith) a3

end ArtinLSeries.BoxShearEstimates
