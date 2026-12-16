module
public import P.EffectiveHeightBounds.LinearRecurrences.ComputableCondition
public import P.EffectiveHeightBounds.LinearRecurrences.ValueNonnegLogBound
public import P.EffectiveHeightBounds.LinearRecurrences.AddDivDivLeDivOfNonnegRight
public import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open Polynomial

private theorem addEqMul_46 {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : arithmeticRoth_11 x (v + w) = arithmeticRoth_11 x v * arithmeticRoth_11 x w := by
  simp only [arithmeticRoth_11, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem singleEqPow_2 {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    arithmeticRoth_11 x (Pi.single j k) = x j ^ k := by
  unfold arithmeticRoth_11
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def maxInProof_60 (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def maxInProof_73 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, maxInProof_60 D (v j)

private def univFilter_38 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def maxUnivFilter {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  maxInProof_73 D v * (s + 1) + univFilter_38 D v

private theorem maxNonneg_4 (D : ℕ) (t : ℤ) : 0 ≤ maxInProof_60 D t := le_max_left _ _

private theorem maxNonneg_5 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ maxInProof_73 D v :=
  Finset.sum_nonneg fun j _ => maxNonneg_4 D (v j)

private theorem univFilterLeS {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : univFilter_38 D v ≤ s := by
  unfold univFilter_38
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem valueNonneg_223 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ maxUnivFilter D v := by
  unfold maxUnivFilter univFilter_38
  have := maxNonneg_5 D v
  positivity

private theorem maxBound_50 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, maxInProof_60 D (w l) ≤ maxInProof_60 D (v l) + b - if l = j then a else 0) :
    maxInProof_73 D w ≤ maxInProof_73 D v + s * b - a := by
  unfold maxInProof_73
  calc ∑ l, maxInProof_60 D (w l) ≤ ∑ l, (maxInProof_60 D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem unfoldUnivFilterLt {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : maxInProof_73 D w + 1 ≤ maxInProof_73 D v) : maxUnivFilter D w < maxUnivFilter D v := by
  unfold maxUnivFilter
  have h1 := univFilterLeS D w
  have h2 : 0 ≤ univFilter_38 D v := by unfold univFilter_38; positivity
  have h3 : maxInProof_73 D w * (s + 1) ≤ (maxInProof_73 D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem maxBound_38 (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    maxInProof_60 D (t + -(2 * D : ℤ)) ≤ maxInProof_60 D t + 0 - 0 := by
  unfold maxInProof_60
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem maxBound_27 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    maxInProof_60 D (t + -(2 * D : ℤ)) ≤ maxInProof_60 D t + 0 - 1 := by
  unfold maxInProof_60
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem maxBound_54 (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    maxInProof_60 D (t + (2 * D : ℤ)) ≤ maxInProof_60 D t + 0 - 0 := by
  unfold maxInProof_60
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem maxBound_46 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    maxInProof_60 D (t + (2 * D : ℤ)) ≤ maxInProof_60 D t + 0 - 1 := by
  unfold maxInProof_60
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem maxBound_53 (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    maxInProof_60 D (t + -(D : ℤ) + f) ≤ maxInProof_60 D t + 2 * D₀ - D := by
  unfold maxInProof_60
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem maxBound_39 (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    maxInProof_60 D (t + (D : ℤ) + f) ≤ maxInProof_60 D t + 2 * D₀ - D := by
  unfold maxInProof_60
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem maxBound_30 (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    maxInProof_60 D (t + f) ≤ maxInProof_60 D t + 2 * D₀ - 0 := by
  unfold maxInProof_60
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem singleStrictBound_2 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    maxUnivFilter D (v + Pi.single j (-(2 * D : ℤ))) < maxUnivFilter D v := by
  by_cases hfarImpl : 2 * (D : ℤ) ≤ v j
  · apply unfoldUnivFilterLt
    have := maxBound_50 D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using maxBound_27 D (v l) hD hfarImpl
      · simp [hl])
    linarith
  · have hΦ := maxBound_50 D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using maxBound_38 D (v l) hj
      · simp [hl])
    have hout : univFilter_38 D (v + Pi.single j (-(2 * D : ℤ))) < univFilter_38 D v := by
      unfold univFilter_38
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold maxUnivFilter
    have : maxInProof_73 D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ maxInProof_73 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem singleStrictBound_3 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    maxUnivFilter D (v + Pi.single j (2 * D : ℤ)) < maxUnivFilter D v := by
  by_cases hfarImpl : v j < -(2 * D : ℤ)
  · apply unfoldUnivFilterLt
    have := maxBound_50 D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using maxBound_46 D (v l) hD hfarImpl
      · simp [hl])
    linarith
  · have hΦ := maxBound_50 D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using maxBound_54 D (v l) hj
      · simp [hl])
    have hout : univFilter_38 D (v + Pi.single j (2 * D : ℤ)) < univFilter_38 D v := by
      unfold univFilter_38
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold maxUnivFilter
    have : maxInProof_73 D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ maxInProof_73 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem singleStrictBound_4 {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    maxUnivFilter D (v + Pi.single j (-(D : ℤ)) + f) < maxUnivFilter D v := by
  apply unfoldUnivFilterLt
  have := maxBound_50 D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using maxBound_53 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using maxBound_30 D D₀ (v l) (f l) (hf l))
  linarith

private theorem singleStrictBound {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    maxUnivFilter D (v + Pi.single j (D : ℤ) + f) < maxUnivFilter D v := by
  apply unfoldUnivFilterLt
  have := maxBound_50 D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using maxBound_39 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using maxBound_30 D D₀ (v l) (f l) (hf l))
  linarith

private theorem addStrictBound_10 {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    maxUnivFilter (arithmeticRoth_8 s D₀) (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + f) <
      (arithmeticRoth_14 s D₀ : ℤ) := by
  have hD : ((arithmeticRoth_8 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [arithmeticRoth_8]
  have hptImpl : ∀ l, maxInProof_60 (arithmeticRoth_8 s D₀) ((finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + f) l) ≤
      (arithmeticRoth_8 s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, finsuppEquivFunOnFinite, maxInProof_60]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (arithmeticRoth_8 s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : maxInProof_73 (arithmeticRoth_8 s D₀) (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + f) ≤
      s * ((arithmeticRoth_8 s D₀ : ℤ) + 2 * D₀) := by
    unfold maxInProof_73
    calc _ ≤ ∑ _l : Fin s, ((arithmeticRoth_8 s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => hptImpl l
      _ = _ := by simp
  have hout := univFilterLeS (arithmeticRoth_8 s D₀) (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + f)
  unfold maxUnivFilter
  have hmul : maxInProof_73 (arithmeticRoth_8 s D₀) (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + f) * (s + 1) ≤
      s * ((arithmeticRoth_8 s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [arithmeticRoth_14]
  push_cast
  nlinarith

private def toNatInProof_6 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (hvImpl : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := hvImpl j; omega⟩

private theorem toNatEqV {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (hvImpl : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : finsuppEquivFunOnFinite D (toNatInProof_6 D v hvImpl) = v := by
  funext j
  have := hvImpl j
  simp only [finsuppEquivFunOnFinite, toNatInProof_6]
  omega

private def singleToNat {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → K[X]
  | 0, _ => 0
  | n + 1, v =>
    if hvImpl : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (toNatInProof_6 D v hvImpl) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      singleToNat D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : K) * c i) * X *
          singleToNat D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      singleToNat D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : K) * c i) * X *
          singleToNat D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem evalIdentity_236 {K : Type} [Field K] {m : ℕ} {β : Type} [Fintype β]
    (σ : K →+* ℂ) (u : ℂ) (P : β → K[X]) (Q : Fin m → β → K[X]) (a : Fin m → K) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem evalIdentity_185 {K : Type} [Field K] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : K →+* ℂ) (c : Fin m → K) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * arithmeticRoth_11 x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), maxUnivFilter D v < n →
      ∑ b, (singleToNat D c e n v b).eval₂ σ u * arithmeticRoth_11 x (finsuppEquivFunOnFinite D b) =
        arithmeticRoth_11 x v := by
  intro n
  induction n with
  | zero =>
    intro v hvImpl
    have := valueNonneg_223 D v
    push_cast at hvImpl
    omega
  | succ n ih =>
    intro v hvImpl
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have submoduleZMod_125 : maxUnivFilter D v ≤ n := by push_cast at hvImpl; omega
    rw [singleToNat]
    split_ifs with hinImpl hu hd
    · rw [Finset.sum_eq_single (toNatInProof_6 D v hinImpl)]
      · simp [toNatEqV]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [evalIdentity_236]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have hmainImpl := singleStrictBound_2 D hD1 v j hj
      have hCardBound_12 := fun i => singleStrictBound_4 D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le hmainImpl submoduleZMod_125)]
      have hsecImpl := fun i => ih _ (lt_of_lt_of_le (hCardBound_12 i) submoduleZMod_125)
      simp only [hsecImpl]
      have hP : arithmeticRoth_11 x v =
          arithmeticRoth_11 x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← singleEqPow_2 x j, ← addEqMul_46 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : arithmeticRoth_11 x (v + Pi.single j (-(2 * D : ℤ))) =
          arithmeticRoth_11 x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← singleEqPow_2 x j, ← addEqMul_46 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * arithmeticRoth_11 x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [addEqMul_46 hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [evalIdentity_236]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have hmainImpl := singleStrictBound_3 D hD1 v j hj
      have hCardBound_12 := fun i => singleStrictBound D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le hmainImpl submoduleZMod_125)]
      have hsecImpl := fun i => ih _ (lt_of_lt_of_le (hCardBound_12 i) submoduleZMod_125)
      simp only [hsecImpl]
      have hP : arithmeticRoth_11 x v =
          arithmeticRoth_11 x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← singleEqPow_2 x j, ← addEqMul_46 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : arithmeticRoth_11 x (v + Pi.single j (2 * D : ℤ)) =
          arithmeticRoth_11 x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← singleEqPow_2 x j, ← addEqMul_46 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * arithmeticRoth_11 x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [addEqMul_46 hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply hinImpl
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem natDegreeLeAdd_6 {K : Type} [Field K] {m : ℕ} (n : ℕ) (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : K[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h2 := hQ i
  omega

private theorem natDegreeLeN_11 {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (singleToNat D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [singleToNat]
  | succ n ih =>
    intro v b
    rw [singleToNat]
    split_ifs with hinImpl hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact natDegreeLeAdd_6 n _ _ _ (ih _ _) fun i => ih _ _
    · exact natDegreeLeAdd_6 n _ _ _ (ih _ _) fun i => ih _ _
    · simp

private theorem formHeightNonpos_2 {K : Type} [Field K] [NumberField K] : formHeightInProof (0 : K) ≤ 0 := by
  have := (valueNonnegLogBound K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem formHeightNonpos {K : Type} [Field K] [NumberField K] : formHeightInProof (1 : K) ≤ 0 := by
  have := (valueNonnegLogBound K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem mulLeAdd_40 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : formHeightInProof ((z : K) * y) ≤ D₀ + formHeightInProof y := by
  have h0 := ((addDivDivLeDivOfNonnegRight heightIdentity_3) K (z : K) y).1
  have h1 := (valueNonnegLogBound K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem logLeOne : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem coeffLeAdd_4 {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, formHeightInProof (P.coeff l) ≤ F) (hQ : ∀ i l, formHeightInProof ((Q i).coeff l) ≤ F)
    (ha : ∀ i, formHeightInProof (a i) ≤ A) (l : ℕ) :
    formHeightInProof ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (addDivDivLeDivOfNonnegRight heightIdentity_3) K y z
  have hCoeffEqConstantCoeff : ∀ i, formHeightInProof ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact formHeightNonpos_2.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have htermImpl : ∀ i, formHeightInProof (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (hCoeffEqConstantCoeff i))
  have hsum := (valueNonnegLogBound K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, formHeightInProof (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htermImpl i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have differentiableOnEqExp := logLeOne
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) logLeOne
  have h4 := hP l
  nlinarith

private theorem coeffLePow_7 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, formHeightInProof (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      formHeightInProof ((singleToNat D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [singleToNat] using formHeightNonpos_2
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have hstepImpl : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [singleToNat]
    split_ifs with hinImpl hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact formHeightNonpos.trans hB
        · exact formHeightNonpos_2.trans hB
      · rw [coeff_zero]
        exact formHeightNonpos_2.trans hB
    · refine (coeffLeAdd_4 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hstepImpl
      have := mulLeAdd_40 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (coeffLeAdd_4 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hstepImpl
      have := mulLeAdd_40 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact formHeightNonpos_2.trans hB

theorem natDegreeSumLeOfForallLeNatDegree : NumberFieldMatrixCondition_35 := by
  intro K _ _ σ s m D₀ h c e he hc
  have hD : ((arithmeticRoth_8 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [arithmeticRoth_8]
  refine ⟨fun a b => ∑ i, C (c i) * singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
    (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b, ?_, ?_, ?_⟩
  · intro a b
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (natDegreeLeN_11 _ _ _ _ _ _)
  · intro a b l
    have hR := coeffLePow_7 (arithmeticRoth_8 s D₀) D₀ h c e he hc (arithmeticRoth_14 s D₀)
    simp only [finsetSum_coeff, coeff_C_mul]
    have htermImpl : ∀ i, formHeightInProof (c i * (singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
        (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b).coeff l) ≤
        h + arithmeticRoth_14 s D₀ * ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ * (h + D₀ + 1) :=
      fun i => ((addDivDivLeDivOfNonnegRight heightIdentity_3) K _ _).1.trans
        (add_le_add (hc i) (hR _ _ _))
    have hsum := (valueNonnegLogBound K).1 (Fin m) Finset.univ (fun i => c i *
      (singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
        (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b).coeff l)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htermImpl i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (m : ℝ) * Real.log 2 ≤ m :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) logLeOne
    have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ := by positivity
    have hinImpl : (h : ℝ) + arithmeticRoth_14 s D₀ * ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ * (h + D₀ + 1)
        + 1 ≤ ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ * (arithmeticRoth_14 s D₀ * (h + D₀ + 1) + 1)
          + h + 1 := by nlinarith
    have hout := mul_le_mul_of_nonneg_left hinImpl (Nat.cast_nonneg (α := ℝ) m)
    unfold arithmeticRoth_17
    push_cast
    nlinarith
  · intro u x hx hrel a
    simp only [eval_map, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    have hi : ∀ i, ∑ b, (singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
        (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b).eval₂ σ u *
          arithmeticRoth_11 x (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) b) =
        arithmeticRoth_11 x (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) := fun i =>
      evalIdentity_185 (arithmeticRoth_8 s D₀) D₀ hD σ c e he u x hx hrel _ _
        (addStrictBound_10 D₀ a (e i) (he i))
    simp only [hi]
    unfold arithmeticRoth_16
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [addEqMul_46 hx]; ring

end Arithmetic.Roth.Subspace
