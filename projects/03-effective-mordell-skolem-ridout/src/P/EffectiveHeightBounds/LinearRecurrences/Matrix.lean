import P.EffectiveHeightBounds.LinearRecurrences.ExpPolySum

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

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

def singleToNat {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → R[X]
  | 0, _ => 0
  | n + 1, v =>
    if hvImpl : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (toNatInProof_6 D v hvImpl) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      singleToNat D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : R) * c i) * X *
          singleToNat D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      singleToNat D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : R) * c i) * X *
          singleToNat D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem evalIdentity_236 {R : Type} [CommRing R] {m : ℕ} {β : Type} [Fintype β]
    (σ : R →+* ℂ) (u : ℂ) (P : β → R[X]) (Q : Fin m → β → R[X]) (a : Fin m → R) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem evalIdentity_185 {R : Type} [CommRing R] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : R →+* ℂ) (c : Fin m → R) (e : Fin m → Fin s → ℤ)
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

private theorem natDegreeLeAdd_6 {R : Type} [CommRing R] {m : ℕ} (n : ℕ) (P : R[X])
    (Q : Fin m → R[X]) (a : Fin m → R) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  have h2 := hQ i
  omega

private theorem natDegreeLeN_11 {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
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


def matrixInProof_309 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    Matrix (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) R[X] :=
  fun a b => ∑ i, C (c i) * singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
    (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b

theorem matrixBound_143 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (a b : Fin s → Fin (2 * arithmeticRoth_8 s D₀)) :
    (matrixInProof_309 D₀ c e a b).natDegree ≤ arithmeticRoth_14 s D₀ :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (natDegreeLeN_11 _ _ _ _ _ _)

theorem matrixEqMul_47 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ) (u : ℂ) (x : Fin s → ℂ)
    (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (arithmeticRoth_8 s D₀ : ℤ) - x j ^ (-(arithmeticRoth_8 s D₀ : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * arithmeticRoth_11 x (e i))
    (a : Fin s → Fin (2 * arithmeticRoth_8 s D₀)) :
    ∑ b, (matrixInProof_309 D₀ c e a b).eval₂ σ u * arithmeticRoth_11 x (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) b) =
      arithmeticRoth_16 (fun i => σ (c i)) e x * arithmeticRoth_11 x (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a) := by
  have hD : ((arithmeticRoth_8 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [arithmeticRoth_8]
  simp only [matrixInProof_309, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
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

theorem mulIdentity_908 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)),
      (singleToNat D c e n v b).map f = singleToNat D (fun i => f (c i)) e n v b := by
  intro n
  induction n with
  | zero => intro v b; simp [singleToNat]
  | succ n ih =>
    intro v b
    rw [singleToNat, singleToNat]
    split_ifs with hinImpl hu hd
    · rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · simp

theorem matrixIdentity_469 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    (matrixInProof_309 D₀ c e).map (Polynomial.map f) = matrixInProof_309 D₀ (fun i => f (c i)) e := by
  ext a b : 1
  simp only [Matrix.map_apply, matrixInProof_309, Polynomial.map_sum, Polynomial.map_mul, map_C,
    mulIdentity_908]

end Arithmetic.Roth.Positivity
