module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma maxMinEqOne {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : v W.b₈ ≤ 1) : maxMin v W 0 = 1 := by
  have h : √(v W.b₈) ≤ 1 := (Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one
  simp [maxMin, WeierstrassCurve.Affine.Point.xRep_zero, h]

private lemma maxMinPos {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : W.b₈ ≠ 0) (P : W.toAffine.Point) :
    0 < maxMin v W P :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (v.pos hb)) (le_max_right _ _)

open Classical in
private lemma maxMinIdentity_6 (hL : AbsoluteValueWeierstrassCurve) {K : Type} [Field K]
    (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (hvImpl : IsNonarchimedean v)
    (hW : CorollariesCondition_8 v W) (P Q : W.toAffine.Point)
    (h : maxMin v W P = maxMin v W Q) :
    maxMin v W (P + Q) = 1 ∨ maxMin v W (P - Q) = 1 := by
  have hs := maxMinPos v W hW.2.2.2.2 Q
  have key := hL K v W hvImpl hW P Q _ _ rfl rfl
  rw [h, min_self, max_self, div_self hs.ne'] at key
  have hm : (1 : ℝ) ∈ ({maxMin v W (P + Q), maxMin v W (P - Q)} : Multiset ℝ) := by
    rw [key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

open Classical in
private lemma maxMinEqOne_2 (hL : AbsoluteValueWeierstrassCurve) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hvImpl : IsNonarchimedean v) (hW : CorollariesCondition_8 v W)
    (P Q : W.toAffine.Point) (hP : maxMin v W P = 1) (hQ : maxMin v W Q = 1) :
    maxMin v W (P + Q) = 1 := by
  have hb : v W.b₈ ≤ 1 := hW.2.2.2.1.le
  have key := hL K v W hvImpl hW P Q _ _ rfl rfl
  rw [hP, hQ] at key
  simp only [min_self, max_self, div_one, mul_one, max_eq_left hb] at key
  have hm : maxMin v W (P + Q) ∈ ({1, 1} : Multiset ℝ) := by
    rw [← key]; simp
  simpa using hm

private lemma zModEqAdd_24 {p : ℕ} [Fact p.Prime] (u k : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (∃ c : ZMod p, k = c • u) ∨ ∀ a : Fin 2 → ZMod p, ∃ c d : ZMod p, a = c • u + d • k := by
  by_cases hδ : u 0 * k 1 - u 1 * k 0 = 0
  · left
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1; apply hu; ext i; fin_cases i <;> simp [h0, h1]
      have hk0Impl : k 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hδ
        exact (mul_eq_zero.mp hδ).resolve_left h1
      refine ⟨k 1 / u 1, ?_⟩
      ext i; fin_cases i
      · simp [h0, hk0Impl]
      · simp [h1]
    · refine ⟨k 0 / u 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hδ
  · right
    intro a
    refine ⟨(a 0 * k 1 - a 1 * k 0) / (u 0 * k 1 - u 1 * k 0),
      (u 0 * a 1 - u 1 * a 0) / (u 0 * k 1 - u 1 * k 0), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
      ring

private lemma maxMinLeOne {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : v W.b₈ ≤ 1) (P : W.toAffine.Point) :
    maxMin v W P ≤ 1 :=
  max_le (min_le_right _ _) ((Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one)

private lemma zModNeZero_30 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : Fin 2 → ZMod p, ∀ j : ZMod p, c + j • a ≠ 0 := by
  by_cases ha : a 0 = 0
  · refine ⟨Pi.single 0 1, fun j h => ?_⟩
    have h0 := congrFun h 0
    simp [ha] at h0
  · refine ⟨Pi.single 1 1, fun j h => ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    rw [Pi.single_eq_of_ne (by decide), zero_add] at h0
    rw [Pi.single_eq_same] at h1
    have hj : j = 0 := (mul_eq_zero.mp h0).resolve_right ha
    rw [hj, zero_mul, add_zero] at h1
    exact one_ne_zero h1

open Classical in
private lemma uNeMaxMin (hL : AbsoluteValueWeierstrassCurve) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ W.toAffine.Point)
    (hvImpl : IsNonarchimedean v) (hW : CorollariesCondition_8 v W) :
    ∃ u, u ≠ 0 ∧ maxMin v W (e u) = 1 := by
  by_contra hK
  push Not at hK
  have hb : v W.b₈ ≤ 1 := hW.2.2.2.1.le
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ≠ 0))
    (fun x => maxMin v W (e x)) ⟨Pi.single 0 1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
  have hs1 : maxMin v W (e a) < 1 :=
    lt_of_le_of_ne (maxMinLeOne v W hb _) (hK a ha)
  obtain ⟨c, hc⟩ := zModNeZero_30 a
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i : ZMod p => maxMin v W (e (c + i • a)))
  have htsImpl : maxMin v W (e (c + j • a)) ≤ maxMin v W (e a) := hmax _ (hc j)
  have ht := maxMinPos v W hW.2.2.2.2 (e (c + j • a))
  have key := hL K v W hvImpl hW (e (c + j • a)) (e a) _ _ rfl rfl
  rw [min_eq_left htsImpl, max_eq_right htsImpl] at key
  have haddImpl : e (c + j • a) + e a = e (c + (j + 1) • a) := by
    rw [← map_add, add_smul, one_smul, add_assoc]
  have hsub : e (c + j • a) - e a = e (c + (j - 1) • a) := by
    rw [← map_sub, sub_smul, one_smul, add_sub_assoc]
  rw [haddImpl, hsub] at key
  have hm : maxMin v W (e (c + j • a)) / maxMin v W (e a) ∈
      ({maxMin v W (e (c + (j + 1) • a)), maxMin v W (e (c + (j - 1) • a))} :
        Multiset ℝ) := by
    rw [key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  have hle : maxMin v W (e (c + j • a)) / maxMin v W (e a) ≤
      maxMin v W (e (c + j • a)) := by
    rcases hm with h | h
    · rw [h]; exact hj _
    · rw [h]; exact hj _
  have hs := maxMinPos v W hW.2.2.2.2 (e a)
  rw [div_le_iff₀ hs] at hle
  nlinarith

open Classical in
theorem hzeroMaxMin : CorollariesCondition_290 := by
  intro hL K _ v W p _ e hvImpl hW _ _
  have hzeroImpl : maxMin v W (e 0) = 1 := by
    rw [map_zero]; exact maxMinEqOne v W hW.2.2.2.1.le
  have haddImpl : ∀ a c, maxMin v W (e a) = 1 → maxMin v W (e c) = 1 →
      maxMin v W (e (a + c)) = 1 := fun a c ha hc => by
    rw [map_add]; exact maxMinEqOne_2 hL v W hvImpl hW _ _ ha hc
  have hMaxMin : ∀ a, maxMin v W (e a) = 1 → ∀ n : ℕ,
      maxMin v W (e (n • a)) = 1 := by
    intro a ha n
    induction n with
    | zero => rw [zero_nsmul]; exact hzeroImpl
    | succ n ih => rw [succ_nsmul]; exact haddImpl _ _ ih ha
  have hsmulImpl : ∀ a, maxMin v W (e a) = 1 → ∀ c : ZMod p,
      maxMin v W (e (c • a)) = 1 := by
    intro a ha c
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact hMaxMin a ha _
  by_cases hallImpl : ∀ a, maxMin v W (e a) = 1
  · exact Or.inl hallImpl
  right
  push Not at hallImpl
  obtain ⟨a₀, ha₀⟩ := hallImpl
  obtain ⟨u, hu, hKu⟩ := uNeMaxMin hL v W p e hvImpl hW
  have hLogBound_36 : ∀ k, maxMin v W (e k) = 1 → ∃ c : ZMod p, k = c • u := by
    intro k hk
    rcases zModEqAdd_24 u k hu with h | h
    · exact h
    · obtain ⟨c, d, hcd⟩ := h a₀
      rw [hcd] at ha₀
      exact absurd (haddImpl _ _ (hsmulImpl u hKu c) (hsmulImpl k hk d)) ha₀
  refine ⟨u, hu, hsmulImpl u hKu, fun a b hab => ?_⟩
  rcases maxMinIdentity_6 hL v W hvImpl hW (e a) (e b) hab with h | h
  · exact Or.inr (hLogBound_36 _ (by rwa [map_add]))
  · exact Or.inl (hLogBound_36 _ (by rwa [map_sub]))

end Corollaries
