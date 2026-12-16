module
public import P.SmallPlaneModels.SectionLatticeNorms.RangeLagrangeLePow
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.OriginValueCondition
public import P.SmallPlaneModels.AdmissibleFamilies.AdjointNorm

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {i b : ℕ} {s : BasisBranchData}

private theorem cardLePow_83 (hG : ValuationCondition G) (h : s.SizePolyCentreClassesData (G^[i] b)) :
    2 ^ (s.σ.irredInProof * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) ≤ G^[i + 15] b := by
  have hn : s.σ.irredInProof * s.β.d ≤ G^[i + 4] b :=
    hG.mulLeMax (h.model.powBoundInProof_39 hG) (hG.up h.branch.degree (by omega))
  have hr2Impl : s.β.r + 2 ≤ G^[i + 2] b := hG.succLeCastSucc (hG.succLeCastSucc h.branch.values)
  have hpowImpl : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.derivIdealSheafIterate_pow_le hr2Impl (hG.up h.branch.values (by omega))
  have hF : Fintype.card (BranchCarrierCarrier s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact cardLePow_12 hG h.model.genusImpl
  have hE : s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2 ≤ G^[i + 13] b :=
    hG.add_memInProof (hG.up hn (by omega)) (hG.mulLeMax hF (hG.up (h.powBoundInProof_240 hG) (by omega)))
  exact hG.mulLeMax (hG.up (hG.powLeExp hn) (by omega)) (hG.derivIdealSheafIterate_pow_le (hG.up hpowImpl (by omega)) hE)

theorem BasisBranchData.SizePolyCentreClassesData.powBoundInProof_474 (hG : ValuationCondition G) (h : s.SizePolyCentreClassesData (G^[i] b)) :
    s.rangeLagrangeLog ≤ (G^[i + 40] b : ℕ) := by
  have hC : rangeLagrange s.logInProof_14 ≤ (G^[i + 30] b : ℕ) := by
    have := rangeLagrangeLePow hG (h.logLePow_30 hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.powBoundInProof_249 (i := i + 30) (hG.up (cardLePow_83 hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.powBoundInProof_249 (hG.up (hG.succLeCastSucc (hG.succLeCastSucc h.branch.values)) (by omega))
  have heq : s.rangeLagrangeLog = rangeLagrange s.logInProof_14 * ((2 ^ (s.σ.irredInProof * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [BasisBranchData.rangeLagrangeLog]; push_cast; ring
  rw [heq]
  exact hG.rLePow (hG.addLePow_32 (hG.mulLePow_59 hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem powBoundInProof_1066 (hG : ValuationCondition G) (h : s.SizePolyCentreClassesData (G^[i] b)) :
    (s.σ.irredInProof * s.β.d) ^ 2 * 2 ^ (s.σ.irredInProof * s.β.d) * ((s.σ.irredInProof * s.β.d * (4 * s.irredInProof_3) + 1) *
      (2 * (branchInProof s.σ.g 4 + 1)) ^ (s.σ.irredInProof * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.irredInProof * s.β.d ≤ G^[i + 4] b :=
    hG.mulLeMax (h.model.powBoundInProof_39 hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.irredInProof * s.β.d) ^ 2 * 2 ^ (s.σ.irredInProof * s.β.d) ≤ G^[i + 6] b :=
    hG.mulLeMax (hG.derivIdealSheafIterate_pow_le hn (hG.subalgebraBound (i := i + 2) (by norm_num))) (hG.powLeExp hn)
  have hP : 4 * s.irredInProof_3 ≤ G^[i + 13] b := hG.mulLeMax (hG.subalgebraBound (i := i + 10) (by norm_num)) (h.powBoundInProof_711 hG)
  have hB : s.σ.irredInProof * s.β.d * (4 * s.irredInProof_3) + 1 ≤ G^[i + 15] b :=
    hG.succLeCastSucc (hG.mulLeMax (hG.up hn (by omega)) hP)
  have hS : branchInProof s.σ.g 4 ≤ G^[i + 6] b :=
    powBoundInProof_100 hG (i := i + 2) (hG.up h.model.genusImpl (by omega)) (hG.subalgebraBound (i := i) (by norm_num))
  have hS2 : 2 * (branchInProof s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.mulLeMax (hG.subalgebraBound (i := i + 5) (by norm_num)) (hG.succLeCastSucc hS)
  have frameInProof_2 : (2 * (branchInProof s.σ.g 4 + 1)) ^ (s.σ.irredInProof * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.derivIdealSheafIterate_pow_le hS2 (hG.up (hG.coordLeWithZero hn) (by omega))
  exact hG.mulLeMax (hG.up hA (by omega)) (hG.mulLeMax (hG.up hB (by omega)) (hG.up frameInProof_2 (by omega)))

theorem BasisBranchData.SizePolyCentreClassesData.adjointNormLeExp_2 (hG : ValuationCondition G) (h : s.SizePolyCentreClassesData (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.adjointNorm Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.irredInProof * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.irredInProof_3) + 1) *
      (2 * (branchInProof s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hKle : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.powBoundInProof_249 (hG.up (by rw [hK, hn]; exact powBoundInProof_1066 hG h) (by omega))
  have heq : s.adjointNorm Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [BasisBranchData.adjointNorm, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.mulLeMax (h.model.powBoundInProof_39 hG) (hG.up h.branch.degree (by omega))
    exact hG.succLeCastSucc (hG.coordLeWithZero this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.rLePow (max_le hc (Nat.cast_nonneg _)) (by omega)
  have hcmImpl : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.mulLePow_59 hc' (hG.powBoundInProof_249 (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.rLePow (hG.addLePow_32 hKle hcmImpl) (by omega)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ' : Q ≤ Real.exp (max c 0 * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hx0))
  have h1 : (K : ℝ) ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc (K : ℝ) * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (((K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hL hx0)

end Arithmetic.CurveReduction
