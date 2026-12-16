module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem oneBound_150 (r : ℕ) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) : matrixInProof_197 r g l j k ≤ 1 := by
  unfold matrixInProof_197
  split_ifs with hj
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      rw [div_le_one hr']
      have h1 := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
      have h2 : (0 : ℝ) ≤ (l : ℝ) + j := by positivity
      linarith
  · exact zero_le_one

theorem oneBoundLeDivIffEq (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l : ℕ) (hl : l ≤ r) :
    matrixInProof_197 r g l = matrixInProof_299 10 (matrixInProof_146 (matrixInProof_111 (matrixInProof_103 r g l) (1 / 2)) (1 / 10)) := by
  have H := matrixIdentity_416 r hr g l hl
  funext j k
  have h1 : 10 * matrixInProof_111 (matrixInProof_103 r g l) (1 / 2) j k = matrixInProof_197 r g l j k := congrFun (congrFun H j) k
  have hle := oneBound_150 r g l j k
  have ha : matrixInProof_111 (matrixInProof_103 r g l) (1 / 2) j k ≤ 1 / 10 := by
    rw [le_div_iff₀ (by norm_num), mul_comm, h1]; exact hle
  show matrixInProof_197 r g l j k = 10 * min (matrixInProof_111 (matrixInProof_103 r g l) (1 / 2) j k) (1 / 10)
  rw [min_eq_left ha, h1]

theorem minUnfoldEq (r : ℕ) (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) :
    logbPrimeSmul r η k₀ i = matrixInProof_299 10 (matrixInProof_146 (matrixInProof_299 (1 / 2) (matrixInProof_139 r η k₀ i)) (1 / 10)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  funext j k
  show logbPrimeSmul r η k₀ i j k = 10 * min ((1 / 2) * matrixInProof_139 r η k₀ i j k) (1 / 10)
  unfold logbPrimeSmul matrixInProof_139 subringIdentity
  split_ifs with h1 h2 h3
  · have ht : ((r - (i + j) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r (i + j)
    have h5 : ((r - (i + j) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r (i + j)
    have hMulEqMulPos_8 : (0 : ℝ≥0) < 5 * r := mul_pos (by norm_num) (Nat.cast_pos.mpr hr)
    have h6Impl : ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r) ≤ 1 / 5 := by
      rw [div_le_iff₀ hMulEqMulPos_8, ← mul_assoc, show (1 / 5 : ℝ≥0) * 5 = 1 by norm_num, one_mul]
      exact h5
    have hle : (1 / 2 : ℝ≥0) * (((r - (i + j) : ℕ) : ℝ≥0) / (5 * r)) ≤ 1 / 10 := by
      calc (1 / 2 : ℝ≥0) * (((r - (i + j) : ℕ) : ℝ≥0) / (5 * r)) ≤ 1 / 2 * (1 / 5) :=
            mul_le_mul_of_nonneg_left h6Impl zero_le
        _ = 1 / 10 := by norm_num
    rw [min_eq_left hle]
    apply NNReal.eq
    rw [Real.coe_toNNReal']
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]
    rcases le_or_gt (i + j) r with hν | hν
    · rw [Nat.cast_sub hν, Nat.cast_add]
      have hnn : 0 ≤ 1 - ((i : ℝ) + j) / r := by
        rw [sub_nonneg, div_le_one hr0]; exact_mod_cast hν
      rw [max_eq_left hnn]
      have e : (r : ℝ) / r = 1 := div_self hr0.ne'
      linear_combination (-1 : ℝ) * e
    · rw [Nat.sub_eq_zero_of_le hν.le]
      have hneg : 1 - ((i : ℝ) + j) / r ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hr0, one_mul]; exact_mod_cast hν.le
      rw [max_eq_right hneg]
      simp
  · have h10Impl : (1 / 10 : ℝ≥0) ≤ 1 / 2 * 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [min_eq_right h10Impl, ← NNReal.coe_inj]
    norm_num
  · simp
  · simp

theorem ofApplyEqMin_2 (c θ : ℝ≥0) (P : MatrixInProof) (h η : ℝ) :
    (matrixInProof_299 c (matrixInProof_146 P θ)).of_applyInProof h η = fun j μ => c * min (P.of_applyInProof h η j μ) θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_299, matrixInProof_146]
  split_ifs <;> simp

theorem ofApplyIdentity_5 (c : ℝ≥0) (P : MatrixInProof) (h η : ℝ) :
    (matrixInProof_299 c P).of_applyInProof h η = fun j μ => c * P.of_applyInProof h η j μ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_299]
  split_ifs <;> simp

theorem addBound_383 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) :
    (matrixInProof_197 r g l j k : ℝ) ≤ r * ((matrixInProof_197 r g l j k : ℝ) - matrixInProof_197 r g l (j + 1) k) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have key : ∀ i : ℕ, (matrixInProof_197 r g l i k : ℝ) =
      if i < g k then max (((r : ℝ) - ((l : ℝ) + i) - max 0 ((l : ℝ) + i + 1 - g k)) / r) 0 else 0 := by
    intro i; unfold matrixInProof_197; split_ifs <;> simp [Real.coe_toNNReal']
  set X : ℝ := (r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k) with hX
  have hXLeMax : X ≤ r := by
    have := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
    have : (0 : ℝ) ≤ (l : ℝ) + j := by positivity
    linarith
  have hnext : (r : ℝ) - ((l : ℝ) + ((j + 1 : ℕ) : ℝ)) - max 0 ((l : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 - g k) ≤ X - 1 := by
    have : max 0 ((l : ℝ) + j + 1 - g k) ≤ max 0 ((l : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 - g k) :=
      max_le_max le_rfl (by push_cast; linarith)
    push_cast at this ⊢
    linarith
  have hint : X ≤ 0 ∨ 1 ≤ X := by
    have hz : X = (((r : ℤ) - (l + j) - max 0 ((l : ℤ) + j + 1 - (g k : ℤ)) : ℤ) : ℝ) := by
      rw [hX]; first | (push_cast; ring) | push_cast
    obtain ⟨z, hz'⟩ : ∃ z : ℤ, z = (r : ℤ) - (l + j) - max 0 ((l : ℤ) + j + 1 - (g k : ℤ)) := ⟨_, rfl⟩
    rw [← hz'] at hz
    rw [hz]
    rcases le_or_gt z 0 with h | h
    · left; exact_mod_cast h
    · right
      have h1 : (1 : ℤ) ≤ z := by omega
      exact_mod_cast h1
  have hA := key j
  have hB := key (j + 1)
  rw [← hX] at hA
  set a := (matrixInProof_197 r g l j k : ℝ)
  set b := (matrixInProof_197 r g l (j + 1) k : ℝ)
  have hb0Impl : 0 ≤ b := NNReal.coe_nonneg _
  have hPowEqLtTwoPowSelf : b ≤ max ((X - 1) / r) 0 := by
    rw [hB]
    split_ifs
    · exact max_le_max (div_le_div_of_nonneg_right hnext hr0.le) le_rfl
    · exact le_max_right _ _
  by_cases hj : j < g k
  · rw [if_pos hj] at hA
    rcases hint with hClosedBallMembership | hX1
    · have ha : a = 0 := by rw [hA]; exact max_eq_right (div_nonpos_of_nonpos_of_nonneg hClosedBallMembership hr0.le)
      have hb : b = 0 := le_antisymm (by
        have : max ((X - 1) / r) 0 = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le)
        linarith) hb0Impl
      rw [ha, hb]; simp
    · have ha : a = X / r := by rw [hA]; exact max_eq_left (div_nonneg (by linarith) hr0.le)
      have hb : b ≤ (X - 1) / r := by
        have : max ((X - 1) / r) 0 = (X - 1) / r := max_eq_left (div_nonneg (by linarith) hr0.le)
        linarith
      have h1 : (r : ℝ) * (X / r - (X - 1) / r) = 1 := by
        rw [← sub_div, sub_sub_cancel, mul_one_div_cancel hr0.ne']
      have h2 : X / r ≤ 1 := by rw [div_le_one hr0]; exact hXLeMax
      have h3 : (r : ℝ) * (X / r - (X - 1) / r) ≤ r * (a - b) := by
        apply mul_le_mul_of_nonneg_left _ hr0.le; linarith
      linarith
  · have hj' : ¬ j + 1 < g k := by omega
    rw [if_neg hj] at hA
    rw [hB, if_neg hj', hA]; simp

theorem pushNegMulNonposOfNonposOfNonnegLe (r : ℕ) {η : ℝ} (hη : 0 < η) (k₀ : ℤ) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l j : ℕ) (k : ℤ) :
    matrixInProof_197 r g l j k ≤ logbPrimeSmul r η k₀ l j k := by
  by_cases hj : j < g k
  · have hg0 : g k ≠ 0 := by omega
    obtain ⟨h1, h2⟩ := hg k hg0
    have hk0Impl : 0 ≤ k := by
      by_contra hneg
      push_neg at hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hneg.le
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk hη.le
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.mpr this
      norm_num at h1
      linarith
    have hk1Impl : k < ⌈Real.log 2 / η⌉ := by
      have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        norm_num at h2
        linarith
      have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; linarith
      have h5 : Real.log 2 / η ≤ ⌈Real.log 2 / η⌉ := Int.le_ceil _
      have : (k : ℝ) < ⌈Real.log 2 / η⌉ := by linarith
      exact_mod_cast this
    unfold matrixInProof_197 logbPrimeSmul subringIdentity
    rw [if_pos hj, if_pos ⟨hk0Impl, hk1Impl⟩]
    apply Real.toNNReal_le_toNNReal
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      rw [div_le_iff₀ hr0, sub_mul, div_mul_cancel₀ _ hr0.ne', one_mul]
      have := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
      linarith
  · unfold matrixInProof_197
    rw [if_neg hj]
    exact zero_le

theorem valueEqZero_683 (r : ℕ) {η : ℝ} (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l j : ℕ) (k : ℤ)
    (hk : ¬ ExpCondition_6 η k) : matrixInProof_197 r g l j k = 0 := by
  unfold matrixInProof_197
  split_ifs with hj
  · exfalso
    apply hk
    obtain ⟨h1, h2⟩ := hg k (by omega)
    norm_num at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rfl

theorem subringIdentityIdentity_31 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) (hk : r ≤ g k) :
    matrixInProof_197 r g l j k = subringIdentity r l j k := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold matrixInProof_197 subringIdentity
  split_ifs with hj
  · rcases le_or_gt (l + j + 1) (g k) with h | h
    · have h' : ((l : ℝ) + j + 1) ≤ g k := by exact_mod_cast h
      have hm : max (0 : ℝ) ((l : ℝ) + j + 1 - g k) = 0 := max_eq_left (by linarith)
      rw [hm, sub_zero, sub_div, div_self hr0.ne']
    · have hLEqJ : r ≤ l + j := by omega
      have hlj : (r : ℝ) ≤ l + j :=   by exact_mod_cast hLEqJ
      have e1 : ((r : ℝ) - ((l : ℝ)   + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hr0.le
        have := le_max_left (0 : ℝ)   ((l : ℝ) + j + 1 - g k)
        linarith
      have e2 : 1 - ((l : ℝ) + j) /   r ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀   hr0, one_mul]; exact hlj
      rw [Real.toNNReal_of_nonpos e1, Real.toNNReal_of_nonpos e2]
  · have hLEqJ : r ≤ l + j := by omega
    have hlj : (r : ℝ) ≤ l + j :=   by exact_mod_cast hLEqJ
    have e2 : 1 - ((l : ℝ) + j) /   r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀   hr0, one_mul]; exact hlj
    rw [Real.toNNReal_of_nonpos e2]

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
