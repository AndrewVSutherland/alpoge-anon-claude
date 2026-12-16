module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IccLog
public import Mathlib.Analysis.Complex.ExponentialBounds
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.AddIdentity

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinLSeries

open FloorAddOneFloorIntCastAddTheory

variable {G : Type*} [Group G] [Fintype G]

def mvPolynomialIdentity_6 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def logInProof_59 (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def logInProof_54 (η' L : ℝ) : ℕ := ⌈L / (η' * logInProof_59 η')⌉₊ + 1

def logInProof_36 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) = i then mvPolynomialIdentity_6 η' L n F τ u else 0

private theorem mulEqMax_3 {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    mvPolynomialIdentity_6 η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [mvPolynomialIdentity_6, mulEqK hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem valueNonneg_142 (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ mvPolynomialIdentity_6 η' L n F τ u := by
  simp only [mvPolynomialIdentity_6]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem nBound_6 (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : mvPolynomialIdentity_6 η' L n F τ u ≤ n := by
  simp only [mvPolynomialIdentity_6]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem valueEqZero_296 (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : mvPolynomialIdentity_6 η' L n F τ u = 0 := by
  simp only [mvPolynomialIdentity_6]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := minBound hη u
  rcases hu with hu | hu <;> linarith

theorem mulIdentity_601 (hη : 0 < η') (τ : G) : LiftIndicatorBaseCondition η' (mvPolynomialIdentity_6 η' L n F τ) := by
  intro u
  simp only [mvPolynomialIdentity_6, mulIdentity_515 hη]

theorem mIdentity_23 (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (linkInProof_3 : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, mvPolynomialIdentity_6 η' L n F τ u = m := by
  simp only [mvPolynomialIdentity_6]
  split_ifs
  · obtain ⟨m1, hm1⟩ := linkInProof_3 τ (⌊u / η'⌋ * η' - L)
    obtain ⟨prodEqMul, hm2Impl⟩ := linkInProof_3 τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (prodEqMul : ℝ) ≤ n := by rw [← hm2Impl]; exact hFn τ _
    have hmax : max m1 prodEqMul ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 prodEqMul, ?_⟩
    rw [hm1, hm2Impl, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem addLeN_4 (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + mvPolynomialIdentity_6 η' L n F τ (u + L) ≤ n := by
  simp only [mvPolynomialIdentity_6]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := minBound hη (u + L)
    have hs := addIdentity_407 hη (intervalIntegrableInProof τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem integralBound_25 (hη : 0 < η') (hl : 0 ≤ l) (hAlgebraMapEqLL : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ))
    (hJImpl : ∀ τ, valuationConditionEffectiveForm η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, mvPolynomialIdentity_6 η' L n F τ u := by
  have hMvPolynomialNeZero_2 := hJImpl τ
  unfold valuationConditionEffectiveForm at hMvPolynomialNeZero_2
  obtain ⟨subfieldInProof_13, subfieldInProof_128⟩ : ∃ subfieldInProof_13 : Finset ℤ, subfieldInProof_13 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← subfieldInProof_128] at hMvPolynomialNeZero_2
  obtain ⟨B, hBdefImpl⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (subfieldInProof_13.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ subfieldInProof_13.card + 2 := by
      rw [hBdefImpl]
      exact insertLeSubfield _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have monicInProof_34 : Measurable (F τ) := measurableInProof_17 (intervalIntegrableInProof τ)
  have hIntervalIntegrableIdentity_6 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    intervalIntegrableVolume_3 (monicInProof_34.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    intervalIntegrableVolume_3 (measurableInProof_17 (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [mulIdentity_515 hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have matrixInProof : IntervalIntegrable (mvPolynomialIdentity_6 η' L n F τ) MeasureTheory.volume L (2 * L) :=
    intervalIntegrableVolume_3 (measurableInProof_17 (mulIdentity_601 hη τ)) n
      (fun u => by rw [abs_of_nonneg (valueNonneg_142 hFn τ u)]; exact nBound_6 hF0 τ u) _ _
  have hptImpl : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ mvPolynomialIdentity_6 η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), valueNonneg_142 (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [hBdefImpl] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨hk1Impl, hk2Impl, hk3⟩ := hk
      obtain ⟨c1, c2⟩ := minBound hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨hRangeIffIdentity, arrGtSubring⟩ := lLeAdd hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra hNeInProof
        refine hk3 (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [subfieldInProof_128]
        exact jMemIco hη hFs τ (addDistinct_11 hη (intervalIntegrableInProof τ) L _ hNeInProof)
      simp only [mvPolynomialIdentity_6]
      rw [if_pos ⟨hRangeIffIdentity, arrGtSubring⟩]
      rcases addIdentity_407 hη (intervalIntegrableInProof τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have hmxImpl : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have hmxImpl : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub hIntervalIntegrableIdentity_6).sub (ib.const_mul (n : ℝ))) matrixInProof hptImpl
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hIntervalIntegrableIdentity_6) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const hIntervalIntegrableIdentity_6, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    integralIdentity_38 (intervalIntegrableInProof τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) hAlgebraMapEqLL
  have hIntegralClosureMvPolynomial := integralLeCard hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left hIntegralClosureMvPolynomial hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem cardLeSum_3 (hη : 0 < η') (hl : 0 ≤ l) (hAlgebraMapEqLL : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ))
    (hJImpl : ∀ τ, valuationConditionEffectiveForm η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - eNNRealLeMetric l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, mvPolynomialIdentity_6 η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    integralBound_25 hη hl hAlgebraMapEqLL hF0 hFn hFs intervalIntegrableInProof hJImpl τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold eNNRealLeMetric
  linarith

theorem addBound_638 (hη : 0 < η') (hl : 0 ≤ l) (hAlgebraMapEqLL : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ)) (hJImpl : ∀ τ, valuationConditionEffectiveForm η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    valuationConditionEffectiveForm η' (mvPolynomialIdentity_6 η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have hMvPolynomialNeZero_2 := hJImpl τ
  unfold valuationConditionEffectiveForm at hMvPolynomialNeZero_2 ⊢
  obtain ⟨subfieldInProof_13, subfieldInProof_128⟩ : ∃ subfieldInProof_13 : Finset ℤ, subfieldInProof_13 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← subfieldInProof_128] at hMvPolynomialNeZero_2
  refine (Finset.card_le_card (t := subfieldInProof_13.image (· - ⌊-L / η'⌋) ∪ subfieldInProof_13.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := mulEqMax_3 (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [mulEqMax_3 hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := addDistinct_11 hη (intervalIntegrableInProof τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [subfieldInProof_128]; exact jMemIco hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [subfieldInProof_128]; exact jMemIco hη hFs τ (addDistinct_11 hη (intervalIntegrableInProof τ) L k hAB), by ring⟩)
    · have := mulEqAdd_52 hη h1 h2
      right; right; omega
    · have := addIdentity_570 hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (subfieldInProof_13.image (· - ⌊-L / η'⌋) ∪ subfieldInProof_13.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (subfieldInProof_13.image (· - ⌊-L / η'⌋)) (subfieldInProof_13.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := subfieldInProof_13) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := subfieldInProof_13) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem logPos_22 {η' : ℝ} (hη : 0 < η') (hOneBound_22 : η' ≤ 1 / 10) :
    0 < logInProof_59 η' ∧ η' * logInProof_59 η' ≤ Real.log 2 := by
  have differentiableOnEqExp : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (logInProof_59 η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (logInProof_59 η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem logLeMul_3 {η' L : ℝ} (hη : 0 < η') (hOneBound_22 : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (logInProof_54 η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := logPos_22 hη hOneBound_22
  have differentiableOnEqExp : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (logInProof_59 η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMemOfIsOpenOfClosureSingletonEq : (59 : ℝ) / 100 ≤ η' * logInProof_59 η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * logInProof_59 η'))
  have hq : L / (η' * logInProof_59 η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hMemOfIsOpenOfClosureSingletonEq
  unfold logInProof_54
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section MonotoneColCondition

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem rangeIdentity_88 (hη : 0 < η') (hOneBound_22 : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (logInProof_54 η' L), logInProof_36 η' L n F i τ u = mvPolynomialIdentity_6 η' L n F τ u := by
  by_cases hp : mvPolynomialIdentity_6 η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold logInProof_36
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := logPos_22 hη hOneBound_22
    have hinImpl : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [mvPolynomialIdentity_6]; rw [if_neg hc])
    have hCommuteIdentity : (0 : ℤ) < (logInProof_59 η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (logInProof_59 η' : ℝ) := by exact_mod_cast hW
    have hTotalDegreeLePow : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 hinImpl.1)
    have hq0Impl : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) := Int.ediv_nonneg (by omega) hCommuteIdentity.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (logInProof_59 η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) hCommuteIdentity.ne'
    have hqW : (logInProof_59 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (logInProof_59 η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have h1Impl : (logInProof_59 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 hinImpl.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have hqleImpl : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * logInProof_59 η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ)).toNat ∈ Finset.range (logInProof_54 η' L) := by
      rw [Finset.mem_range]
      unfold logInProof_54
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * logInProof_59 η')⌉₊ := by
        have h6Impl : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hq0Impl
        rw [h6Impl]
        exact hqleImpl.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ)).toNat ≤ ⌈L / (η' * logInProof_59 η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold logInProof_36
      rw [if_pos ⟨hTotalDegreeLePow, (Int.toNat_of_nonneg hq0Impl).symm⟩]
    · intro i _ hi
      unfold logInProof_36
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem logInProof_98 (hη : 0 < η') (i : ℕ) (τ : G) : LiftIndicatorBaseCondition η' (logInProof_36 η' L n F i τ) := by
  intro u
  simp only [logInProof_36, mvPolynomialIdentity_6, mulIdentity_515 hη]

theorem logEqZero_8 (hη : 0 < η') (hOneBound_22 : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * logInProof_59 η') * η' ∨ (⌈L / η'⌉ + (i + 1) * logInProof_59 η') * η' ≤ u) :
    logInProof_36 η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := logPos_22 hη hOneBound_22
  unfold logInProof_36
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have hCommuteIdentity : (0 : ℤ) < (logInProof_59 η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (logInProof_59 η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) hCommuteIdentity.ne'
  have e3Impl := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) hCommuteIdentity
  rw [h2] at e1
  have hm : (logInProof_59 η' : ℤ) * (i : ℤ) = (i : ℤ) * (logInProof_59 η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (logInProof_59 η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (logInProof_59 η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (logInProof_59 η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (logInProof_59 η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := minBound hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem unfoldIfNegEq {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    logInProof_36 η' L n F i τ u = 0 ∨ logInProof_36 η' L n F i' τ u = 0 := by
  unfold logInProof_36
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (logInProof_59 η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end MonotoneColCondition

end ArtinLSeries
