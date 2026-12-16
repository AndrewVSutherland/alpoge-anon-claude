module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine Finset

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma addIdentity_1194 (hvImpl : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a :=
  hvImpl.add_eq_left_of_lt v.map_neg h

private lemma addLtC_3 (hvImpl : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (hvImpl a b).trans_lt (max_lt ha hb)

private lemma oneBound_264 (hvImpl : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 :=
  hvImpl.apply_natCast_le_one (by simp) (by simp)

private lemma mulLeCard_4 (hvImpl : IsNonarchimedean v) (n : ℕ) (a : K) : v (n * a) ≤ v a := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg a) (oneBound_264 hvImpl n)

private lemma posEq_2 (hvImpl : IsNonarchimedean v) {W : WeierstrassCurve K} (hW : CorollariesCondition_8 v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos hb
  have e : W.Δ = -(W.b₂ ^ 2 * W.b₈) + ((9 : ℕ) * (W.b₂ * W.b₄ * W.b₆) +
      -((8 : ℕ) * W.b₄ ^ 3) + -((27 : ℕ) * W.b₆ ^ 2)) := by
    rw [Δ]
    push_cast
    ring
  have h4 : v W.b₄ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₄]
  have h6Impl : v W.b₆ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₆]
  rw [e, addIdentity_1194 hvImpl] <;> simp only [v.map_neg, map_mul, map_pow, h₂, one_pow, one_mul]
  refine addLtC_3 hvImpl (addLtC_3 hvImpl ((mulLeCard_4 hvImpl _ _).trans_lt ?_) ?_) ?_
  · rw [map_mul, map_mul, h₂, one_mul]
    nlinarith [v.nonneg W.b₄, v.nonneg W.b₆]
  · rw [v.map_neg]
    refine (mulLeCard_4 hvImpl _ _).trans_lt ?_
    rw [map_pow]
    nlinarith [v.nonneg W.b₄]
  · rw [v.map_neg]
    refine (mulLeCard_4 hvImpl _ _).trans_lt ?_
    rwa [map_pow]

private lemma twoCubicEqPow_4 (hvImpl : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : CorollariesCondition_8 v W) {x : K} (hlo : √(v W.b₈) < v x) (hhi : v x < 1) :
    v (twoCubic W x) = v x ^ 2 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hx : 0 < v x := (Real.sqrt_nonneg _).trans_lt hlo
  have hsq : v W.b₈ < v x ^ 2 := by
    have := pow_lt_pow_left₀ hlo (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (v.nonneg _)] at this
  have e : twoCubic W x = W.b₂ * x ^ 2 + ((4 : ℕ) * x ^ 3 + (2 : ℕ) * (W.b₄ * x) + W.b₆) := by
    unfold twoCubic
    push_cast
    ring
  rw [e, addIdentity_1194 hvImpl] <;> simp only [map_mul, map_pow, h₂, one_mul]
  refine addLtC_3 hvImpl (addLtC_3 hvImpl ((mulLeCard_4 hvImpl _ _).trans_lt ?_)
    ((mulLeCard_4 hvImpl _ _).trans_lt ?_)) (h₆.trans_lt hsq)
  · rw [map_pow]
    nlinarith [pow_pos hx 2]
  · rw [map_mul]
    nlinarith [v.nonneg W.b₄]

private lemma powIdentity_758 (hvImpl : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : CorollariesCondition_8 v W) {x : K} (hx : 1 ≤ v x) :
    v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have h1 : 1 ≤ v x ^ 2 := one_le_pow₀ hx
  have e : x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + (-(W.b₄ * x ^ 2) + -((2 : ℕ) * (W.b₆ * x)) + -W.b₈) := by
    push_cast
    ring
  rw [e, addIdentity_1194 hvImpl] <;> simp only [map_pow]
  refine addLtC_3 hvImpl (addLtC_3 hvImpl ?_ ?_) ?_ <;> rw [v.map_neg]
  · rw [map_mul, map_pow]
    nlinarith [v.nonneg W.b₄]
  · refine (mulLeCard_4 hvImpl _ _).trans_lt ?_
    rw [map_mul]
    nlinarith [v.nonneg W.b₆]
  · nlinarith

private lemma twoCubicEqXRep_2 [DecidableEq K] (hvImpl : IsNonarchimedean v)
    {W : WeierstrassCurve K} (hW : CorollariesCondition_8 v W) {P : W.toAffine.Point} (hP : P ≠ 0)
    (hValueNeZero_24 : P + P ≠ 0) (hx : 1 ≤ v (P.xRep 0)) :
    v (twoCubic W (P.xRep 0)) * v ((P + P).xRep 0) = v (P.xRep 0) ^ 4 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy ↦ hValueNeZero_24 (Point.add_self_of_Y_eq hy)
    have hψ : twoCubic W x ≠ 0 := (den_duplication_eq_zero_iff h.1).not.mpr hy
    simp only [Point.xRep_add_self_of_Y_ne h hy, Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [← powIdentity_758 hvImpl hW hx, ← map_mul]
    congr 1
    exact mul_div_cancel₀ _ hψ

private lemma oneLeXRep {W : WeierstrassCurve K} (hW : CorollariesCondition_8 v W)
    {P : W.toAffine.Point} (h : maxMin v W P = 1) : 1 ≤ v (P.xRep 0) := by
  have hs : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hW.2.2.2.1)
  by_contra hlt
  rw [not_le] at hlt
  have : maxMin v W P < 1 := max_lt (min_lt_of_left_lt hlt) hs
  exact this.ne h

private lemma xRepIdentity_15 {W : WeierstrassCurve K} {P : W.toAffine.Point}
    (hlo : √(v W.b₈) < maxMin v W P) (hhi : maxMin v W P < 1) :
    v (P.xRep 0) = maxMin v W P := by
  unfold maxMin at hlo hhi ⊢
  rw [max_eq_left (le_of_lt (lt_max_iff.mp hlo |>.resolve_right (lt_irrefl _)))] at hhi ⊢
  rw [min_eq_left (by by_contra h; rw [min_eq_right (not_le.mp h).le] at hhi; exact hhi.false)]

private lemma mulMemIco {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    2 * k % p ∈ Ico 1 p := by
  rw [mem_Ico] at hk ⊢
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, Nat.mod_lt _ hp.pos⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | hk'
  · exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) hk') (by omega)

private lemma injOnIco {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (fun k ↦ 2 * k % p) (Ico 1 p) := by
  intro a ha b hb hab
  simp only [coe_Ico, Set.mem_Ico] at ha hb
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have := Nat.ModEq.cancel_left_of_coprime hc hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this

private lemma icoIdentity_10 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (g : ℕ → ℝ) :
    ∏ k ∈ Ico 1 p, g (2 * k % p) = ∏ k ∈ Ico 1 p, g k := by
  rw [← prod_image (injOnIco hp hp3)]
  congr 1
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_image_of_injOn (injOnIco hp hp3)).ge
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  exact mulMemIco hp hp3 hk

theorem posSqrtLeOne : CorollariesCondition_477 := by
  intro fieldRangeInProof_4 skelInProof_3 K _ v W hvImpl hW p T hp hp3 hT
  classical
  set β := v W.b₈
  have filterInProof_54 : 0 < β := v.pos hW.2.2.2.2
  have hAddBound_15 : β < 1 := hW.2.2.2.1
  have hs1 : √β ≤ 1 := Real.sqrt_le_one.mpr hAddBound_15.le
  set f : ℕ → ℝ := fun k ↦ maxMin v W (k • T) with hf
  have yEqZero : f 0 = 1 := by simp [hf, maxMin, hW.2.2.2.1.le]
  have f_p : f p = 1 := by simp [hf, ← hT, addOrderOf_nsmul_eq_zero, maxMin, hW.2.2.2.1.le]
  have hXRep_19 : ∀ k, √β ≤ f k ∧ f k ≤ 1 := fun k ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) hs1⟩
  have hMultisetIdentity_4 : ∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))} := by
    intro k
    have h := fieldRangeInProof_4 K v W hvImpl hW ((k + 1) • T) T (f (k + 1)) (f 1) rfl (by simp [hf])
    rw [succ_nsmul T k, add_sub_cancel_right, ← succ_nsmul, ← succ_nsmul] at h
    exact h
  have hIcoInProof_2 : ∀ k ∈ Ico 1 p, k • T ≠ 0 := fun k hk ↦
    nsmul_ne_zero_of_lt_addOrderOf (by have := (mem_Ico.mp hk).1; omega) (hT ▸ (mem_Ico.mp hk).2)
  have hΔ : v W.Δ = β := posEq_2 hvImpl hW
  have infinitePlaceInProof_41 : v (icoTwoCubic W p T) =
      (∏ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0))) ^ 2 / β ^ (p - 1) := by
    rw [icoTwoCubic, map_div₀, map_pow, map_pow, map_prod, hΔ]
  rcases skelInProof_3 β p f filterInProof_54 hAddBound_15 hp hp3 yEqZero f_p hXRep_19 hMultisetIdentity_4 with hallImpl | ⟨hinImpl, hprodImpl⟩
  · left
    set g : ℕ → ℝ := fun k ↦ v ((k • T).xRep 0)
    have hg : ∀ k ∈ Ico 1 p, 1 ≤ g k := fun k _ ↦ oneLeXRep hW (hallImpl k)
    have key : ∀ k ∈ Ico 1 p,
        v (twoCubic W ((k • T).xRep 0)) * g (2 * k % p) = g k ^ 4 := by
      intro k hk
      have h2 : k • T + k • T = (2 * k % p) • T := by
        rw [← add_nsmul, ← two_mul, ← hT, mod_addOrderOf_nsmul]
      have := twoCubicEqXRep_2 hvImpl hW (hIcoInProof_2 k hk)
        (h2 ▸ hIcoInProof_2 _ (mulMemIco hp hp3 hk)) (hg k hk)
      rwa [h2] at this
    have hprodImpl := prod_congr rfl key
    rw [prod_mul_distrib, prod_pow, icoIdentity_10 hp hp3] at hprodImpl
    set M := ∏ k ∈ Ico 1 p, g k
    have hM : 1 ≤ M := one_le_prod₀ hg
    have hD : 1 ≤ ∏ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0)) := by
      have hD' : ∏ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0)) = M ^ 3 := by
        refine mul_right_cancel₀ (by positivity : M ≠ 0) ?_
        rw [hprodImpl]
        ring
      rw [hD']
      exact one_le_pow₀ hM
    rw [infinitePlaceInProof_41, div_mul_cancel₀ _ (by positivity)]
    exact one_le_pow₀ hD
  · right
    have hψ : ∀ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0)) = f k ^ 2 := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := hinImpl k hk
      have hx := xRepIdentity_15 hlo hhi
      rw [twoCubicEqPow_4 hvImpl hW (hx ▸ hlo) (hx ▸ hhi), hx]
    have hexpImpl : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [add_tsub_cancel_right]
      ring_nf
      omega
    rw [infinitePlaceInProof_41, prod_congr rfl hψ, prod_pow, div_pow, ← pow_mul, ← pow_mul,
      show 2 * (2 * p) = 4 * p by ring, hprodImpl, div_eq_iff (by positivity), ← pow_mul, ← pow_add,
      hexpImpl, mul_comm (p - 1) p, add_comm]

end Corollaries
