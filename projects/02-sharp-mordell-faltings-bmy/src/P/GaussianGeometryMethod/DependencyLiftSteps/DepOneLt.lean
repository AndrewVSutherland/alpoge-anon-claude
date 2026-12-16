import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n}

private theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstInProof : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hLe_97 : ℓ ≤ K.L) (hValuationIdentity_3 : 0 ≤ X₀) (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hValueNonneg_97 : 0 ≤ dstInProof) (hLamBound_9 : dstInProof ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.erImpl 50 * X₀ + K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50)) + 1) ≤
      N * ((K.erImpl 9 - 2 * K.erImpl 10) * K.lam * K.J) := by
  have hJImpl := h.valuePos_3
  have hlam := h.lamStrictBound
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJImpl.le)
  have hPowEqPowIdentity_2 : (K.Q : ℝ) ^ 8 * K.erImpl 50 = K.erImpl 42 :=
    h.powIdentity_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowIdentity : (K.Q : ℝ) ^ 31 * K.erImpl 73 = K.erImpl 42 :=
    h.powIdentity_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.erImpl 60 = K.erImpl 73 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.erImpl 50 * X₀) ≤ K.erImpl 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hValuationIdentity_3).trans hMulBound_39
    calc ℓ * (N * K.erImpl 50 * X₀) = (N * K.erImpl 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.erImpl 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valuePos_4 50).le)
      _ = K.erImpl 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowIdentity_2]; ring
  have b₂ : ℓ * (K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50))) ≤ K.erImpl 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.erImpl 50 ≤ K.lam := (h.powLePowOfLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
    have hinImpl : dstInProof + 2 * (N * K.erImpl 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Impl : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexInProof_2 := (h.valuePos_4 60).le
    have hLamIdentity_6 := (h.valuePos_4 73).le
    calc ℓ * (K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50)))
        ≤ K.L * (K.erImpl 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinImpl relIndexInProof_2)
            (mul_nonneg relIndexInProof_2 (add_nonneg hValueNonneg_97
              (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valuePos_4 50).le)))) hL.le
      _ = (K.erImpl 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.erImpl 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.erImpl 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.erImpl 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Impl hLamIdentity_6) hP
      _ = K.erImpl 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowIdentity]; ring
  have b₃ : ℓ ≤ K.erImpl 42 * (N * (K.lam * K.J)) := by
    have fieldRangeInProof_3 : K.L ≤ K.J := div_le_self hJImpl.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.erImpl 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeInProof_3
      _ ≤ (K.erImpl 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJImpl.le h1
      _ = K.erImpl 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.erImpl 10 + 3 * K.erImpl 42 ≤ K.erImpl 9 := by
    have c₁ := h.mulBoundInProof_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundInProof_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLePowOfLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valuePos_4 9, h.valuePos_4 10, h.valuePos_4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.erImpl 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valuePos_4 42).le hP
  have hsplit : ℓ * (N * K.erImpl 50 * X₀ + K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50)) + 1) =
      ℓ * (N * K.erImpl 50 * X₀) + ℓ * (K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50))) + ℓ := by ring
  have hgoal : N * ((K.erImpl 9 - 2 * K.erImpl 10) * K.lam * K.J) =
      K.erImpl 9 * (N * (K.lam * K.J)) - 2 * (K.erImpl 10 * (N * (K.lam * K.J))) := by ring
  have hResIdentity_2 : 2 * (K.erImpl 10 * (N * (K.lam * K.J))) + 3 * (K.erImpl 42 * (N * (K.lam * K.J))) ≤
      K.erImpl 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.erImpl 10 + 3 * K.erImpl 42) * (N * (K.lam * K.J)) =
        2 * (K.erImpl 10 * (N * (K.lam * K.J))) + 3 * (K.erImpl 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem depOneLt : DepConditionCondition_7 := by
  intro liouvilleInProof liouvilleInProof_4 liouvilleInProof_12 liouvilleInProof_26 liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have ratFuncEqTop := liouvilleInProof K dep τ h hs
  have subInProof_11 := liouvilleInProof_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have differentiableOnEqExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) differentiableOnEqExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleInProof_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepIdentity_9 : K.subsemiringMvPolynomial R.Z (K.mvPolynomialIffEval (toLexInProof K dep)) a y (N * K.erImpl 50) 10 (K.Q ^ 10) :=
    liouvilleInProof_26 K h (algebraMapIdentity K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hElimGt.1 ratFuncEqTop.injectiveInProof_2 ratFuncEqTop.kind.2
      hDst_5 hDst_2 hy
  have evalEqZero_3 : K.S.FamImpl R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleInProof_5 K h).2 R.Z (logHeightLeFinrank_2 K dep τ) R.hElimGt ratFuncEqTop.card.1).1 (fun α => (ratFuncEqTop.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundInProof_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleInProof_3 K h R.Z (K.mvPolynomialIffEval (toLexInProof K dep)) a (aevalEqCoeff K dep τ) y R.y₀ (N * K.erImpl 50) (K.erImpl 60)
    10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepIdentity_9 R.depInProof_9 le_rfl (by norm_num) hc).2.1
  have limUnderAtTop := ((A.natDegreeNeEval_2 q).matrixEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at limUnderAtTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * conePairing y.shiftByNegFirstMoment R.y₀.shiftByNegFirstMoment) ≤
      Real.log ((q : ℕ) : ℝ) * (A.natDegreeNeEval_2 q).b y (R.mvPolynomialEqAeval q m) :=
    mul_le_mul_of_nonneg_left limUnderAtTop differentiableOnEqExp
  have hValuationIdentity_3 : 0 ≤ valuationLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valuationLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valuationLtOne K.S a 0 := by unfold valuationLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (singleIdentityLeD K.S (fun x => (a x : ℝ))
      (fun x => (aevalEqCoeff K dep τ x : ℝ)) - (N * K.erImpl 50 * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 +
        K.erImpl 60 * (valuationLtOne K.S a 0 + 2 * (N * K.erImpl 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * conePairing y.shiftByNegFirstMoment R.y₀.shiftByNegFirstMoment :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBound := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValuationIdentity_3 subInProof_11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBound]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
