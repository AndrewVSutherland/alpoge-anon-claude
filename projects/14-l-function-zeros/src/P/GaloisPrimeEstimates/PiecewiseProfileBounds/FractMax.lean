module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.ContinuousGtPairIdentity

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

def maxEqLeft (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def fractInProof_3 (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def maxInProof_96 (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def fractMax (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - fractInProof_3 γ e) * maxInProof_96 e (maxEqLeft γ e) i + fractInProof_3 γ e * maxInProof_96 e (maxEqLeft γ e + 1) i

theorem fractNonneg {γ e : ℝ} : 0 ≤ fractInProof_3 γ e ∧ fractInProof_3 γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem fractEqAdd {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (maxEqLeft γ e : ℝ) + fractInProof_3 γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold maxEqLeft fractInProof_3
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem fractIdentity {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((maxEqLeft γ e : ℝ) + fractInProof_3 γ e) - 2 * e := by
  have heImpl : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [fractEqAdd hγ he, mul_add, h4]
  ring

theorem fractMaxEqZero {γ e : ℝ} {i : ℕ} (hi : maxEqLeft γ e ≤ i) : fractMax γ e i = 0 := by
  unfold fractMax maxInProof_96
  have hb : (maxEqLeft γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((maxEqLeft γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((maxEqLeft γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem fractMaxEqFract {γ e : ℝ} {j s : ℕ} (h : maxEqLeft γ e = j + s + 1) :
    fractMax γ e j =
      2 * e * ((1 - fractInProof_3 γ e) * (s : ℝ) ^ 2 + fractInProof_3 γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold fractMax maxInProof_96
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem prevEqFract {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : maxEqLeft γ e = i + s + 1) :
    prevImpl_2 γ (fractMax γ e) i =
      2 * e * ((1 - fractInProof_3 γ e) * ((s : ℝ) + 1) ^ 2 + fractInProof_3 γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := fractIdentity hγ he
    have hb : (maxEqLeft γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show fractMax γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, fractMaxEqFract hs]
    linear_combination hg
  · show fractMax γ e k = _
    rw [fractMaxEqFract (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem prevLeFract {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : maxEqLeft γ e ≤ i) :
    prevImpl_2 γ (fractMax γ e) i ≤ 2 * e * fractInProof_3 γ e := by
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  rcases i with _ | k
  · have hb0Impl : maxEqLeft γ e = 0 := by omega
    have hg := fractIdentity                    hγ he
    rw [hb0Impl] at hg
    push_cast at hg
    show fractMax γ e 0 + max γ 0 ≤        _
    rw [fractMaxEqZero hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show fractMax γ e k ≤ _
    by_cases hk : maxEqLeft γ e ≤ k
    · rw [fractMaxEqZero hk]
      exact mul_nonneg (by linarith) hy0
    · rw [fractMaxEqFract (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem maxEqFract {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : maxEqLeft γ e = i + s + 1) :
    max ((prevImpl_2 γ (fractMax γ e) i + fractMax γ e i) / 2 - e) 0 =
      2 * e * ((1 - fractInProof_3 γ e) * ((s : ℝ) * (s + 1)) + fractInProof_3 γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  have submoduleSubfield_55 : 0 ≤ 1 - fractInProof_3 γ e := by linarith
  rw [prevEqFract hγ he hs, fractMaxEqFract hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le submoduleSubfield_55) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem maxEqFract_2 {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : maxEqLeft γ e = i + s + 1) :
    max ((fractMax γ e i + fractMax γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - fractInProof_3 γ e) * (((s : ℝ) - 1) * s) + fractInProof_3 γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  have submoduleSubfield_55 : 0 ≤ 1 - fractInProof_3 γ e := by linarith
  rcases s with _ | t
  · rw [fractMaxEqFract (s := 0) hs, fractMaxEqZero (by omega : maxEqLeft γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [fractMaxEqFract hs,
      fractMaxEqFract (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le submoduleSubfield_55) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem aevalIdentityEqFractMax {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    aevalIdentity_4 γ e (fractMax γ e) = fractMax γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  show (max ((prevImpl_2 γ (fractMax γ e) i + fractMax γ e i) / 2 - e) 0 +
      max ((fractMax γ e i + fractMax γ e (i + 1)) / 2 - e) 0) / 2 = fractMax γ e i
  rcases le_or_gt (maxEqLeft γ e) i with hib | hib
  · have hP := prevLeFract hγ he hib
    have hValueNonneg_46 : e * fractInProof_3 γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [fractMaxEqZero hib, fractMaxEqZero (by omega : maxEqLeft γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, maxEqLeft γ e = i + s + 1 := ⟨maxEqLeft γ e - i - 1, by omega⟩
    rw [maxEqFract hγ he hs, maxEqFract_2 he hs, fractMaxEqFract hs]
    ring

theorem fractMaxNonneg {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ fractMax γ e i := by
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  have submoduleSubfield_55 : 0 ≤ 1 - fractInProof_3 γ e := by linarith
  unfold fractMax maxInProof_96
  exact add_nonneg (mul_nonneg submoduleSubfield_55 (by positivity)) (mul_nonneg hy0 (by positivity))

theorem maxLeFractMax {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * fractMax γ e i := by
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  have submoduleSubfield_55 : 0 ≤ 1 - fractInProof_3 γ e := by linarith
  have hg := fractIdentity hγ he
  rcases le_or_gt (maxEqLeft γ e) i with hib | hib
  · have hb : (maxEqLeft γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [fractMaxEqZero hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, maxEqLeft γ e = i + s + 1 := ⟨maxEqLeft γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + fractInProof_3 γ e) := by
      linear_combination hg
    rw [fractMaxEqFract hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 submoduleSubfield_55)]

theorem fractMaxLeMax {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * fractMax γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := fractNonneg (γ := γ) (e := e)
  have hg := fractIdentity hγ he
  rcases le_or_gt (maxEqLeft γ e) i with hib | hib
  · rw [fractMaxEqZero hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, maxEqLeft γ e = i + s + 1 := ⟨maxEqLeft γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + fractInProof_3 γ e) + 2 * e := by
      linear_combination hg
    rw [fractMaxEqFract hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (fractInProof_3 γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem pairIdentityLeFractMax {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : pairIdentity_3 γ e N ≤ fractMax γ e := by
  induction N with
  | zero => exact fun i => fractMaxNonneg he i
  | succ n ih =>
    have hs : pairIdentity_3 γ e (n + 1) = aevalIdentity_4 γ e (pairIdentity_3 γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc aevalIdentity_4 γ e (pairIdentity_3 γ e n) ≤ aevalIdentity_4 γ e (fractMax γ e) := aevalIdentityBound_4 le_rfl ih
      _ = fractMax γ e := aevalIdentityEqFractMax hγ he

theorem pairIdentityEqZero_6 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : maxEqLeft γ e ≤ i) : pairIdentity_3 γ e N i = 0 :=
  le_antisymm ((pairIdentityLeFractMax hγ he N i).trans (fractMaxEqZero hi).le) (pairIdentityNonneg_2 γ e N i)

theorem pairIdentityEqZero {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    pairIdentity_3 γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [pairIdentityEqZero_3 hγ he.le N]
  · exact pairIdentityEqZero_6 hγ.le he N (Nat.floor_le_of_le hi)

end ZeroFreeHalfPlane.DepTauCardDepData
