module

public import P.Framework.TensorValuations.LabelSpaceGeometry.DivNatMid
public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule

@[expose] public section

open Finset

namespace ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory

theorem divNatEqSum {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : TensorValuation P) {g m h : ℕ} {κ : ℝ} (ι : TendstoFinsetSumCondition m → P) (Φ : EuclideanPlane → P)

def ElimExpCondition : Prop :=
  ∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def CondSuccCondition (κ : ℝ) : Prop :=
  ∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (withLpToLp p)| ≤ κ

noncomputable def evalNeTop (s : LamDenseIsDenseLamData (2 * m * h)) (l : weierstrassCurveSubmodule) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (withLpToLp_3 s)) (ι (target (oneLeValuation s) l)) -
      F.d (Φ (withLpToLp_2 (succCastSucc s l))) (ι (target (oneLeValuation s) l)))

variable {F Φ}

theorem ElimExpCondition.transEqFalseEqTrueLe (hΦ : ElimExpCondition F Φ) (s : LamDenseIsDenseLamData g) (l : weierstrassCurveSubmodule) :
    F.d (Φ (withLpToLp_3 s)) (Φ (withLpToLp_2 (succCastSucc s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (addBoundLe s) (isLeAddBoundLe _)).trans_eq ?_
  rw [midIdentity_6 s i, midIdentity_3, finCasesInProof_2]
  cases b <;> simp [midIdentity_4, midIdentity_5]

theorem ElimExpCondition.midBound (hΦ : ElimExpCondition F Φ) (s : LamDenseIsDenseLamData (2 * m * h)) (i : Fin 2) (b : Bool) :
    evalNeTop F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (oneLeValuation s) (i, b))) -
        F.d (Φ (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (oneLeValuation s) (i, b)))) := by
  have k (b' : Bool) := (F.addBound_12 _ (Φ (withLpToLp_3 s)) (ι (target (oneLeValuation s) (i, b)))).trans
    (add_le_add ((F.orCommEq _ _).trans_le (hΦ.transEqFalseEqTrueLe s (i, b'))) le_rfl)
  have mvPolynomialInProof := k false
  have k1Impl := k true
  unfold evalNeTop
  cases b <;> simp only [midIdentity_3, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at mvPolynomialInProof k1Impl ⊢ <;>
    linarith

variable {ι}

theorem ElimExpCondition.sumLePow_10 (hΦ : ElimExpCondition F Φ) (hι : CondSuccCondition F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, evalNeTop F ι Φ (toExtInProof_2 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (mvPolynomialEqAeval i (divNatInProof (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (toExtInProof_2 i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : evalNeTop F ι Φ (toExtInProof_2 i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [toExtEqX, toExtEqR, toExtIdentity] using hΦ.midBound ι (toExtInProof_2 i x r) i b
  have hDivNat_2 (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := powLeDist_7 hm i b a r
    have finrankEqProd {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (divNatLe i (divLeOfLeMulZeroLeTwoLe hn) (midBound_2 r)) (target (toExtInProof_2 i a r.divNat) (i, b))
    have n0 := finrankEqProd (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := finrankEqProd (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, divNatEqSum, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => hDivNat_2 a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have e3Impl : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem ElimExpCondition.sumLePow_6 (hΦ : ElimExpCondition F Φ) (hι : CondSuccCondition F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l, evalNeTop F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sumEqToExt i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.sumLePow_10 hι hm i b r).trans_eq (by simp)

theorem CondSuccCondition.targetAbsSubLe (hι : CondSuccCondition F ι Φ κ) (s : LamDenseIsDenseLamData (2 * m * h)) (l : weierstrassCurveSubmodule) :
    |F.d (Φ (withLpToLp_3 s)) (ι (target (oneLeValuation s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (addBoundLe s) _) (distTarget s l))

theorem CondSuccCondition.existsTopLeAdd (hι : CondSuccCondition F ι Φ κ) (e : mvPolynomialMatrix (2 * m * h)) :
    F.d (Φ (withLpToLp_2 (lastInProof e))) (ι (elimCenterInvariant (existsTop e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (isLeAddBoundLe (lastInProof e)) (elimCenterInvariant (existsTop e)))).1
  linarith [distBound_137 e]

end ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory
