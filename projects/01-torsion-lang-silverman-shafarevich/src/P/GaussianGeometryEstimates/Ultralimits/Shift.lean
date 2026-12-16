import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryEstimates.Ultralimits.DistLePow
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace ElimLogCondition
section Weights
variable {n : ℕ} (j : Fin n)
theorem subMembershipIdentity_31 (l : ℕ) : subMembership (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [subMembership, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h]) (by simp)]
  simp [arithmeticAllDegreesForm_4]
theorem sumEqSub_6 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem subMembershipEqAdd_2 (l : ℕ) : subMembership (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [subMembership, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [arithmeticAllDegreesForm_4, if_true]; split_ifs <;> rfl, sumEqSub_6 j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem lamBound_6 : SubMembershipCondition (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i => arithmeticAllDegreesForm_4 j (true, i) := fun l => by
  simp only [subMembershipIdentity_31, subMembershipEqAdd_2]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem subEqCard_3 (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  rw [Ultralimits.eNNRealLeMetric, Ultralimits.eNNRealLeMetric, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [arithmeticAllDegreesForm_4, if_true]; split_ifs <;> simp, sumEqSub_6 j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [arithmeticAllDegreesForm_4]
    ring
  · simp [arithmeticAllDegreesForm_4, Nat.eq_zero_of_not_pos h]
theorem sumBound_41 {A : SubmoduleMaskElimMaskData} (S : SubReadSurjReadData A n) :
    S.κ ≤ valuationLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ∧ valuationLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ≤ n * S.κ * (∑ q, (arithmeticAllDegreesForm_4 j q : ℝ)) ^ 2 := by
  have mvPolynomialInProof := S.hValueNonneg_3
  have g0Impl : ∀ x y, 0 ≤ cardEqT Bool n S.κ x y := fun x y => by unfold cardEqT; split_ifs <;> positivity
  have g1 : ∀ x y, cardEqT Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold cardEqT
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ mvPolynomialInProof
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g0Impl x y)) (NNReal.coe_nonneg _)
  simp only [valuationLtOne, singleIdentityLeD, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [arithmeticAllDegreesForm_4, cardEqT, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left mvPolynomialInProof (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (arithmeticAllDegreesForm_4 j x).coe_nonneg (arithmeticAllDegreesForm_4 j y).coe_nonneg)
    linarith
end Weights

def finsuppEqAdd {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def ncardCard {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shiftGt_3 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    TopBotCondition (fun v => v + shift N v) (finsuppEqAdd w 0) (finsuppEqAdd w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [natDegreeIdentity, finsuppEqAdd, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem matrixIdentity_285 {A : SubmoduleMaskElimMaskData} {𝒜 : Type} (P : A.PrImpl) (w : 𝒜 → A.idealMvPowerSeries) (s : A.idealMvPowerSeries) :
    (Matrix.of fun α l => P.2 (finsuppEqAdd w s α l)) =
      matrixInProof_83 (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (finsuppEqAdd w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [finsuppEqAdd, matrixInProof_83]
theorem sumEqAdd_5 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem minEqQ (K : ℕ) : ∑ v : Fin (K + 2), (ncardCard v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold ncardCard; split_ifs <;> simp, sumEqAdd_5]
  ring
theorem powLeDist_5 (mulMemOfReal : MetricSpaceDistCondition) {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, radius (z v) = r) (hy : ∀ v, radius (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sumEqAdd_5]
    field_simp
    ring
  · have triImpl := dist_triangle (u v) (ncardCard v • y v) (z v)
    have hu := hu v
    unfold ncardCard at triImpl hu
    split_ifs at triImpl hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at triImpl hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) tendstoGtAtTop.le
    · have := mulMemOfReal (y v) (z v) r e (hz v) (hd v) tendstoGtAtTop he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) tendstoGtAtTop.le
theorem mulBoundInProof_15 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (mvPolynomialInProof : 0 ≤ k) (e0 : 0 ≤ e) (valueNeZero_21 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (EvalEvalCondition : 0 ≤ G) (submonoidInProof : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg mvPolynomialInProof (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos valueNeZero_21)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) mvPolynomialInProof
end ElimLogCondition

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
