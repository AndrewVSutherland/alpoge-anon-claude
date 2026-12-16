module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory

noncomputable def mvPolynomialEqAeval (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j => if j = i then x else y

theorem divNatLe (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |mvPolynomialEqAeval i x y j| ≤ 2 := by
  simp only [mvPolynomialEqAeval, PiLp.toLp_apply]; split_ifs <;> assumption

theorem finCasesInProof_2 (i : Fin 2) (x x' y : ℝ) :
    |mvPolynomialEqAeval i x y 0 - mvPolynomialEqAeval i x' y 0| + |mvPolynomialEqAeval i x y 1 - mvPolynomialEqAeval i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [mvPolynomialEqAeval]

theorem distEqPow (i : Fin 2) (x y x' y' : ℝ) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [mvPolynomialEqAeval, Real.dist_eq, sq_abs, add_comm]

theorem subLeDist_33 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') := by
  rw [distEqPow]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem distLeAdd_17 (i : Fin 2) (x y x' y' : ℝ) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') ≤ |x - x'| + |y - y'| := by
  rw [distEqPow, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem distLePow_57 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [distEqPow, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def divNatInProof (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem divLeOfLeMulZeroLeTwoLe {n : ℕ} (hn : n ≤ g) : |divNatInProof g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [divNatInProof, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem midBound_2 (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem midIdentity_4 (g n : ℕ) : mid g n - divNatInProof g n = 1 / g := by
  simp only [mid, divNatInProof]; ring

theorem midIdentity_5 (g n : ℕ) : mid g n - divNatInProof g (n + 1) = -(1 / g) := by
  simp only [mid, divNatInProof]; push_cast; ring

theorem mulEqSub_9 (hh : 0 < h) (a : ℕ) : divNatInProof (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [divNatInProof]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [divNatInProof]; push_cast; field_simp; ring

theorem midMemIcc (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have hMultiplicityEqBy : (0 : ℝ) < m := by exact_mod_cast hm
  have hHMemR : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hMultiplicityEqBy]
  nlinarith [mul_le_mul_of_nonneg_left hr hMultiplicityEqBy.le]

def toExtInProof_2 (i : Fin 2) (x r : Fin g) : LamDenseIsDenseLamData g := fun j => if j = i then x else r

@[simp] theorem toExtEqX (i : Fin 2) (x r : Fin g) : toExtInProof_2 i x r i = x := by
  simp [toExtInProof_2]

@[simp] theorem toExtEqR (i : Fin 2) (x r : Fin g) : toExtInProof_2 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem toExtIdentity {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    oneLeValuation (toExtInProof_2 i x r) = toExtInProof_2 i x.divNat r.divNat := by
  funext j; simp only [oneLeValuation, toExtInProof_2]; split_ifs <;> rfl

theorem sumEqToExt (i : Fin 2) (f : LamDenseIsDenseLamData g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (toExtInProof_2 i x r) := by
  have hs : ∀ s : LamDenseIsDenseLamData g, toExtInProof_2 i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : LamDenseIsDenseLamData g => (s i.rev, s i), fun p => toExtInProof_2 i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem midIdentity_6 (s : LamDenseIsDenseLamData g) (i : Fin 2) :
    withLpToLp_3 s = mvPolynomialEqAeval i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [withLpToLp_3, mvPolynomialEqAeval, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem midIdentity_13 (e : MeasureProdCondition g) : withLpToLp_2 e = mvPolynomialEqAeval e.1 (divNatInProof g e.2.1) (mid g e.2.2) := rfl

theorem midIdentity_3 (s : LamDenseIsDenseLamData g) (i : Fin 2) (b : Bool) :
    withLpToLp_2 (succCastSucc s (i, b)) = mvPolynomialEqAeval i (divNatInProof g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [midIdentity_13, succCastSucc]

theorem addBoundLe (s : LamDenseIsDenseLamData g) (j : Fin 2) : |withLpToLp_3 s j| ≤ 2 :=
  midBound_2 (s j)

theorem isLeAddBoundLe (e : MeasureProdCondition g) (j : Fin 2) : |withLpToLp_2 e j| ≤ 2 := by
  rw [midIdentity_13]
  exact divNatLe _ (divLeOfLeMulZeroLeTwoLe (Nat.lt_succ_iff.mp e.2.1.isLt)) (midBound_2 _) j

theorem targetEqWithLp (α : LamDenseIsDenseLamData (2 * m)) (i : Fin 2) (b : Bool) : withLpToLp (target α (i, b)) =
    mvPolynomialEqAeval i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [withLpToLp, mvPolynomialEqAeval, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem subIdentity_118 (e : mvPolynomialMatrix (2 * m)) :
    withLpToLp (elimCenterInvariant e) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [withLpToLp, mvPolynomialEqAeval, elimCenterInvariant]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem midIdentity_10 (e : mvPolynomialMatrix g) :
    withLpToLp_2 (lastInProof e) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [midIdentity_13]
  cases b <;> simp [lastInProof, divNatInProof, mul_div_assoc, hg] <;> norm_num

theorem distBound_137 (e : mvPolynomialMatrix (2 * m * h)) :
    dist (withLpToLp_2 (lastInProof e)) (withLpToLp (elimCenterInvariant (existsTop e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [midIdentity_10, subIdentity_118]
  refine (distLeAdd_17 _ _ _ _ _).trans ?_
  have := midMemIcc r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [existsTop] using key

theorem distTarget (s : LamDenseIsDenseLamData (2 * m * h)) (l : weierstrassCurveSubmodule) :
    |dist (withLpToLp_3 s) (withLpToLp (target (oneLeValuation s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := midMemIcc (s i)
  obtain ⟨hv0Impl, hv1⟩ := midMemIcc (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [midIdentity_6 s i, targetEqWithLp, abs_le]
  simp only [oneLeValuation]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (subLeDist_33 ..) 1),
    (sub_le_sub_right (distLeAdd_17 ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg hv0Impl]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem powLeDist_7 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (withLpToLp (target (toExtInProof_2 i a r.divNat) (i, b))) -
        dist (mvPolynomialEqAeval i (divNatInProof (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (withLpToLp (target (toExtInProof_2 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨hv0Impl, hv1⟩ := midMemIcc r
  have hsq := pow_le_pow_left₀ hv0Impl hv1 2
  rw [mulEqSub_9 hh, mulEqSub_9 hh, targetEqWithLp, toExtEqX, toExtEqR, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (subLeDist_33 ..) (distLePow_57 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (subLeDist_33 ..) (distLePow_57 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory
