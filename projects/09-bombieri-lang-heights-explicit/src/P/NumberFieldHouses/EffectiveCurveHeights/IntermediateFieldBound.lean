import P.NumberFieldHouses.EffectiveCurveHeights.PreAtom

open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.ContainsSpecialLinearNumberField

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem powBoundInProof_246 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem prodMemPow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem powLeZ {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem valuePos_40 : 0 < mvPolynomialGt k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold mvPolynomialGt; positivity

theorem matrixIdentity_3 : 0 < eCImpl k / (k : ℝ) ^ 2 ∧ eCImpl k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold eCImpl
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem valuePos_24 (j : ℕ) : 0 < mvPolynomialBound k s (j + 1) := by
  have := valuePos_40 hk
  have := (matrixIdentity_3 hk).1
  rw [mvPolynomialBound, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem mulLeAdd_8 {j : ℕ} (hj : j < s) : 12 * mvPolynomialBound k s j ≤ mvPolynomialBound k s (j + 1) := by
  cases j with
  | zero => rw [mvPolynomialBound, if_pos rfl, mul_zero]; exact (valuePos_24 hk 0).le
  | succ j =>
    have e : mvPolynomialBound k s (j + 1) = mvPolynomialBound k s (j + 1 + 1) * (eCImpl k / (k : ℝ) ^ 2) := by
      rw [mvPolynomialBound, mvPolynomialBound, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (matrixIdentity_3 hk).2 (valuePos_24 (s := s) hk (j + 1)).le
    linarith

theorem rangeLeMul {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, mvPolynomialBound k s (i + 1) ≤ 2 * mvPolynomialBound k s j := by
  induction j with
  | zero => simp [mvPolynomialBound]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk (show j < s by omega)
    have h3 := valuePos_24 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem mulBoundInProof_25 (j : ℕ) : mvPolynomialGt k * mvPolynomialBound k s j ≤ 1 / 4 := by
  have hq := valuePos_40 hk
  rw [mvPolynomialBound]
  split_ifs
  · norm_num
  · have h1 : (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (matrixIdentity_3 hk).1.le (by linarith [(matrixIdentity_3 hk).2])
    have e : mvPolynomialGt k * (1 / (4 * mvPolynomialGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem inrIdentity_2 : intermediateFieldInProof_2 k s = mvPolynomialBound k s 1 * (eCImpl k / (k : ℝ) ^ 2) / 20 := by
  rw [intermediateFieldInProof_2]; ring

theorem intermediateFieldPos : 0 < intermediateFieldInProof_2 k s := by
  have := valuePos_24 (s := s) hk 0
  have := (matrixIdentity_3 hk).1
  rw [inrIdentity_2 hk]; positivity

theorem lamBound_18 {j : ℕ} (hj : j < s) : 240 * intermediateFieldInProof_2 k s ≤ mvPolynomialBound k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (matrixIdentity_3 hk).2 (valuePos_24 (s := s) hk 0).le
    rw [inrIdentity_2 hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk hj
    have h3 := valuePos_24 (s := s) hk j
    linarith

omit hk in
theorem addIdentity_93 {j : ℕ} (hj : j < s) : intermediateFieldIoc_2 k s j = intermediateFieldIoc_2 k s (j + 1) + mvPolynomialGt k * mvPolynomialBound k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [intermediateFieldIoc_2, intermediateFieldIoc_2, e, Finset.sum_insert (by simp)]
  ring

theorem leInductionBaseLe {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ intermediateFieldIoc_2 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := addIdentity_93 (k := k) (show j < s by omega)
    have := mul_pos (valuePos_40 hk) (valuePos_24 (s := s) hk j)
    linarith [ih (by omega)]

theorem sqrtBound_5 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ 2 / 3 := by
  refine (leInductionBaseLe hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, mvPolynomialBound k s i = ∑ i ∈ Finset.range s, mvPolynomialBound k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (mvPolynomialBound k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul hk (le_refl s)) (valuePos_40 hk).le
  have h2 := mulBoundInProof_25 (s := s) hk s
  have h3 := lamBound_18 hk hs
  have h4 := mulBoundInProof_25 (s := s) hk (0 + 1)
  have h5 : 1 ≤ mvPolynomialGt k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold mvPolynomialGt; nlinarith
  have h6Impl := le_mul_of_one_le_left (valuePos_24 (s := s) hk 0).le h5
  rw [intermediateFieldIoc_2, e]
  linarith

theorem intermediateFieldBound_4 {i j : ℕ} (h : i < j) (hj : j ≤ s) : intermediateFieldIoc k s j + 2 * intermediateFieldInProof_2 k s ≤ intermediateFieldIoc k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (intermediateFieldPos (s := s) hk).le
  unfold intermediateFieldIoc
  linarith

theorem intermediateFieldBound_6 (hs : s ≤ k) : 3 ≤ intermediateFieldInProof_2 k s * constantSizeC k := by
  have hk0Impl : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : intermediateFieldInProof_2 k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [eCImpl]; field_simp
    rw [inrIdentity_2 hk, mvPolynomialBound, if_neg one_ne_zero, e1, mvPolynomialGt, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have h6Impl : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine h6Impl.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h8Impl : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h8Impl
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end Arithmetic.ConstantTuple.ContainsSpecialLinearNumberField
