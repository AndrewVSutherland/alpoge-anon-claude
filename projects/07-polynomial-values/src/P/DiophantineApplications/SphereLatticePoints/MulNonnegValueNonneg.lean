module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

private def univGcd_3 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    arithmeticInProof_14 (univGcd_2 y) ≤ arithmeticInProof_14 e ∧ arithmeticInProof_14 (univGcd_2 (z - y)) ≤ arithmeticInProof_14 e}

private theorem valueNonneg_396 (x : Fin 4 → ℤ) : 0 ≤ arithmeticInProof_14 x := by
  unfold arithmeticInProof_14 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem singleLeSumMulSelfNonnegLe (x : Fin 4 → ℤ) (i : Fin 4) : -arithmeticInProof_14 x ≤ x i ∧ x i ≤ arithmeticInProof_14 x := by
  have h : x i * x i ≤ arithmeticInProof_14 x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem addIdentity_799 (x y : Fin 4 → ℤ) :
    arithmeticInProof_14 (x - y) + arithmeticInProof_14 (x + y) = 2 * arithmeticInProof_14 x + 2 * arithmeticInProof_14 y := by
  simp only [arithmeticInProof_14, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem subLeAdd_33 {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ piFinsetIcc_2 4 n)
    (hy : y ∈ piFinsetIcc_2 4 n) : arithmeticInProof_14 (x - y) ≤ 4 * n ∧ arithmeticInProof_14 (x + y) ≤ 4 * n := by
  have h := addIdentity_799 x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := valueNonneg_396 (x - y)
  have h2 := valueNonneg_396 (x + y)
  constructor <;> linarith

private theorem piFinsetIcc_7 (e z : Fin 4 → ℤ) : (univGcd_3 e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-arithmeticInProof_14 z) (arithmeticInProof_14 z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : arithmeticInProof_14 (fun i => 2 * y i - z i) = arithmeticInProof_14 z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [arithmeticInProof_14, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := singleLeSumMulSelfNonnegLe (fun i => 2 * y i - z i) i
  have h2 := singleLeSumMulSelfNonnegLe z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem valueNonneg_341 {C : ℝ → ℝ} (hP : NcardCondition C) (hL : UnivGcdCondition_8) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have hvImpl : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : arithmeticInProof_14 (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [arithmeticInProof_14, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (univGcd_2 (Pi.single 0 1)) 0 le_rfl (hc hvImpl).2 (by rw [← hv1]; exact hle)
    (by simp [arithmeticInProof_14])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem ncardLeK {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem ncardLePow_4 {C : ℝ → ℝ} (hP : NcardCondition C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : univGcd e = 1) (uniformPoints : arithmeticInProof_14 e ≤ 4 * n) (hz : arithmeticInProof_14 z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ univGcd_3 e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (univGcd_3 e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (piFinsetIcc_7 e z)
  have h2 : ((univGcd_3 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact uniformPoints) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem unfoldSumCongrGt (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : arithmeticInProof_49 d n (fun p q r s => R p r s q) a = arithmeticInProof_49 d n R a := by
  unfold arithmeticInProof_49
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem addMembership_49 (hO : ArithmeticCondition_115) (hL : UnivGcdCondition_8) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ piFinsetIcc_2 4 n) (h₂ : x₂ ∈ piFinsetIcc_2 4 n) (h₃ : x₃ ∈ piFinsetIcc_2 4 n)
    (h₄ : x₄ ∈ piFinsetIcc_2 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : UnivGcdCondition_5 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ univGcd_3 (univGcd_2 (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, hvImpl, hw, hvu, hwu⟩ := hl
  obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at powBoundInProof oneBound
  rw [univGcd_3, Set.mem_ofPred_eq, hz]
  exact ⟨hvImpl, hw, (d2.1 powBoundInProof).resolve_right hu, (d3.1 oneBound).resolve_right hu, oneMemPow, hvu, hwu⟩

private theorem addMembership_41 (hO : ArithmeticCondition_115) (hL : UnivGcdCondition_8) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ piFinsetIcc_2 4 n) (h₂ : x₂ ∈ piFinsetIcc_2 4 n) (h₃ : x₃ ∈ piFinsetIcc_2 4 n)
    (h₄ : x₄ ∈ piFinsetIcc_2 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : UnivGcdCondition_5 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ univGcd_3 (univGcd_2 (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl powBoundInProof oneBound
  obtain ⟨hu, hvImpl, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at powBoundInProof oneBound
  rw [univGcd_3, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨hvImpl, neg_ne_zero.2 hw, (d2.1 powBoundInProof).resolve_right hu, (d3.1 oneBound).resolve_right hu, oneMemPow, hvu, hwu⟩

theorem mulNonnegValueNonneg (hS : MatrixCastAddCondition) (hO : ArithmeticCondition_115) (hL : UnivGcdCondition_8) : NcardConditionCondition_3 := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (valueNonneg_341 hP hL hε) (by positivity)) (by positivity)
  rw [← unfoldSumCongrGt]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine ncardLeK hK fun ⟨_, _, _, _, hAlgebraMapNeZero⟩ => ?_
    refine ncardLePow_4 hP hε hn (fun submoduleInProof_2 => p + submoduleInProof_2.1) ?_ (univGcd_2 (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 hAlgebraMapNeZero.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (subLeAdd_33 hp hq).1) (subLeAdd_33 hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨b1Impl, b2Impl⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = b1Impl := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact addMembership_49 hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine ncardLeK hK fun ⟨_, _, _, h0, hAlgebraMapNeZero⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact hAlgebraMapNeZero.1
    refine ncardLePow_4 hP hε hn (fun natDegreeEqEval => natDegreeEqEval.1 + r) ?_ (univGcd_2 (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (subLeAdd_33 hs hr).1)
      (by rw [add_comm]; exact (subLeAdd_33 hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨b1Impl, b2Impl⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = b1Impl := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact addMembership_41 hO hL h₁ hr hs h₄ h hl

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
