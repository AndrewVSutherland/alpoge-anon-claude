module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import P.Framework.TensorValuations.LabelSpaceGeometry.TensorValuationSpec
import P.Framework.TensorValuations.LabelSpaceGeometry.DivNatMid

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.PairCondition
variable {g m : ℕ}

theorem distLeAdd_44 (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem addBoundLe (s : LamDenseIsDenseLamData g) (i : Fin 2) : |withLpToLp_3 s i| ≤ 2 := DivNatRevTheory.addBoundLe s i

theorem isLeAddBoundLe (e : MeasureProdCondition g) (i : Fin 2) : |withLpToLp_2 e i| ≤ 2 :=
  DivNatRevTheory.isLeAddBoundLe e i

theorem fwdAbsSubComm (s : LamDenseIsDenseLamData g) (l : weierstrassCurveSubmodule) :
    |withLpToLp_3 s 0 - withLpToLp_2 (succCastSucc s l) 0| + |withLpToLp_3 s 1 - withLpToLp_2 (succCastSucc s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [DivNatRevTheory.midIdentity_6 s i, DivNatRevTheory.midIdentity_3, DivNatRevTheory.finCasesInProof_2]
  cases b <;> simp [DivNatRevTheory.midIdentity_4, DivNatRevTheory.midIdentity_5]

theorem isLeDivLeOfLeMulLe (p : TendstoFinsetSumCondition m) (i : Fin 2) : |withLpToLp p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem distBoundIdentity_5 (hm : 0 < m) (a b : Bool) :
    withLpToLp (distBound_6 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [withLpToLp, distBound_6, hm'] <;> norm_num

def valuationLtOne_4 (m : ℕ) : TendstoFinsetSumCondition m := fun _ => ⟨2 * m, by omega⟩

theorem sizeLePow_14 (hm : 0 < m) {d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ} (hd : DistBoundDistCondition d) (p : TendstoFinsetSumCondition m) :
    d (valuationLtOne_4 m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((distLeAdd_44 _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [valuationLtOne_4, distBound_6, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, withLpToLp (valuationLtOne_4 m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [isLeDivLeOfLeMulLe p 0, isLeDivLeOfLeMulLe p 1]

private theorem aIdentity_23 (hm : 0 < m) {a b a' b' : Bool} (h : distBound_6 m a b = distBound_6 m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [distBound_6, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem distBoundBound (hm : 0 < m) {d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ} (hd : DistBoundDistCondition d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (distBound_6 m a b) (distBound_6 m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((distLeAdd_44 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := aIdentity_23 hm h1
    obtain ⟨rfl, rfl⟩ := aIdentity_23 hm h2
    cases a <;> cases b <;> simp at h
  · rw [distBoundIdentity_5 hm, distBoundIdentity_5 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem mulBoundInProof_78 (hm : 0 < m) (F : TensorValuation (TendstoFinsetSumCondition m)) (hd : DistBoundDistCondition F.d) :
    distBound_61 F.d ≤ 8 * √2 := by
  have q := F.distBound_4 (distBound_6 m true true) (distBound_6 m true false) (distBound_6 m false false)
    (distBound_6 m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (distBound_6 m a b) (distBound_6 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.valueNonneg_14 _ _) (distBoundBound hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold distBound_61
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (distBound_6 m true true) (distBound_6 m false false)
      - F.d (distBound_6 m true false) (distBound_6 m false true))]

end GridTensorNetworks.PairCondition

end ArithmeticProofFramework
