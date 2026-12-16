module

public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve

section Bounds

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ}

private lemma addLeC (hvImpl : IsNonarchimedean v) {a b : L} {M : ℝ} (ha : v a ≤ M)
    (hb : v b ≤ M) : v (a + b) ≤ M :=
  (hvImpl a b).trans (max_le ha hb)

private lemma subLeC_2 (hvImpl : IsNonarchimedean v) {a b : L} {M : ℝ} (ha : v a ≤ M)
    (hb : v b ≤ M) : v (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact addLeC hvImpl ha (by rwa [map_neg_eq_map])

private lemma mulLeM_3 (a : L) {b : L} {M : ℝ} (ha : v a ≤ 1) (hb : v b ≤ M) :
    v (a * b) ≤ M := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans hb

private lemma powLeOne_13 (a : L) (n : ℕ) (ha : v a ≤ 1) : v (a ^ n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ (v.nonneg _) ha

private lemma addIdentity_268 (hvImpl : IsNonarchimedean v) {a b : L} (h : v b < v a) :
    v (a + b) = v a := by
  refine le_antisymm ((hvImpl a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h' := hvImpl (a + b) (-b)
  rw [add_neg_cancel_right, map_neg_eq_map] at h'
  exact absurd h' (not_le.2 (max_lt hlt h))

private lemma oneIdentity_24 (hvImpl : IsNonarchimedean v) {p n : ℕ} (hp : v (p : L) < 1)
    (hn : Nat.Coprime n p) : v (n : L) = 1 := by
  have hint : ∀ m : ℤ, v (m : L) ≤ 1 := fun m =>
    hvImpl.apply_intCast_le_one (by simp) (by simp) (fun a => map_neg_eq_map v a)
  refine le_antisymm (hvImpl.apply_natCast_le_one (by simp) (by simp)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hg := Nat.gcd_eq_gcd_ab n p
  rw [Nat.Coprime.gcd_eq_one hn] at hg
  have hGLeSize : (1 : L) = (n : L) * (Nat.gcdA n p : L) + (p : L) * (Nat.gcdB n p : L) := by
    have h' := congrArg (Int.cast : ℤ → L) hg
    push_cast at h'
    exact h'
  have h1 : v (1 : L) < 1 := by
    rw [hGLeSize]
    refine lt_of_le_of_lt (hvImpl _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (hint _)) hlt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (hint _)) hp
  simp at h1

private lemma maxIdentity_79 (hvImpl : IsNonarchimedean v) {A B X : L} (hA : v A ≤ 1)
    (hB : v B ≤ 1) (h4 : v (4 : L) = 1) (hD : v (4 * A ^ 3 + 27 * B ^ 2) = 1) :
    max (v (4 * (X ^ 3 + A * X + B))) (v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2)) =
      max 1 (v X) ^ 4 := by
  have hn : ∀ n : ℕ, v (n : L) ≤ 1 := fun n => hvImpl.apply_natCast_le_one (by simp) (by simp)
  have h2 : v (2 : L) ≤ 1 := by exact_mod_cast hn 2
  have h3 : v (3 : L) ≤ 1 := by exact_mod_cast hn 3
  have h5 : v (5 : L) ≤ 1 := by exact_mod_cast hn 5
  have h8Impl : v (8 : L) ≤ 1 := by exact_mod_cast hn 8
  have h12 : v (12 : L) ≤ 1 := by exact_mod_cast hn 12
  have expInProof_148 : v (16 : L) ≤ 1 := by exact_mod_cast hn 16
  have memComplSingletonIff_3 : v (27 : L) ≤ 1 := by exact_mod_cast hn 27
  rcases le_or_gt (v X) 1 with hX | hX
  · rw [max_eq_left hX, one_pow]
    have hg : v (X ^ 3 + A * X + B) ≤ 1 :=
      addLeC hvImpl (addLeC hvImpl (powLeOne_13 X 3 hX) (mulLeM_3 A hA hX)) hB
    have hPowBound_78 : v (4 * (X ^ 3 + A * X + B)) ≤ 1 := mulLeM_3 4 h4.le hg
    have hφ : v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) ≤ 1 :=
      addLeC hvImpl (subLeC_2 hvImpl (subLeC_2 hvImpl (powLeOne_13 X 4 hX)
        (mulLeM_3 _ (mulLeM_3 2 h2 hA) (powLeOne_13 X 2 hX)))
        (mulLeM_3 _ (mulLeM_3 8 h8Impl hB) hX)) (powLeOne_13 A 2 hA)
    refine le_antisymm (max_le hPowBound_78 hφ) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hf : v (12 * X ^ 2 + 16 * A) ≤ 1 :=
      addLeC hvImpl (mulLeM_3 12 h12 (powLeOne_13 X 2 hX)) (mulLeM_3 16 expInProof_148 hA)
    have hh : v (3 * X ^ 3 - 5 * A * X - 27 * B) ≤ 1 :=
      subLeC_2 hvImpl (subLeC_2 hvImpl (mulLeM_3 3 h3 (powLeOne_13 X 3 hX))
        (mulLeM_3 _ (mulLeM_3 5 h5 hA) hX)) (mulLeM_3 27 memComplSingletonIff_3 hB)
    have hidImpl : 4 * (4 * A ^ 3 + 27 * B ^ 2) =
        (12 * X ^ 2 + 16 * A) * (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) -
          (3 * X ^ 3 - 5 * A * X - 27 * B) * (4 * (X ^ 3 + A * X + B)) := by ring
    have finsuppSingle_53 : v (4 * (4 * A ^ 3 + 27 * B ^ 2)) < 1 := by
      rw [hidImpl, sub_eq_add_neg]
      refine lt_of_le_of_lt (hvImpl _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hf) (lt_of_le_of_lt
          (le_max_right _ _) hlt)
      · rw [map_neg_eq_map, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hh) (lt_of_le_of_lt
          (le_max_left _ _) hlt)
    rw [map_mul, h4, hD, one_mul] at finsuppSingle_53
    exact lt_irrefl _ finsuppSingle_53
  · have hClosedBallMembership : (0 : ℝ) ≤ v X := v.nonneg X
    rw [max_eq_right hX.le]
    have hX1 : 1 ≤ v X := hX.le
    have hX2 : v X ≤ v X ^ 2 := le_self_pow₀ hX1 (by norm_num)
    have varsX : v X ≤ v X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    have hPowEqOneLePow_90 : (1 : ℝ) ≤ v X ^ 2 := one_le_pow₀ hX1
    have hPowEqOneLePow_78 : (1 : ℝ) ≤ v X ^ 3 := one_le_pow₀ hX1
    have zModCastHom_3 : v X ^ 2 < v X ^ 4 := pow_lt_pow_right₀ hX (by norm_num)
    have ltTransPolynomialIdentityLt : v X ^ 3 < v X ^ 4 := pow_lt_pow_right₀ hX (by norm_num)
    have hφ : v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) = v X ^ 4 := by
      have he : X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2 =
          X ^ 4 + (A ^ 2 - 2 * A * X ^ 2 - 8 * B * X) := by ring
      have hr : v (A ^ 2 - 2 * A * X ^ 2 - 8 * B * X) ≤ v X ^ 2 :=
        subLeC_2 hvImpl (subLeC_2 hvImpl ((powLeOne_13 A 2 hA).trans hPowEqOneLePow_90)
          (mulLeM_3 _ (mulLeM_3 2 h2 hA) (by rw [map_pow])))
          (mulLeM_3 _ (mulLeM_3 8 h8Impl hB) hX2)
      rw [he, addIdentity_268 hvImpl (by rw [map_pow]; exact lt_of_le_of_lt hr zModCastHom_3), map_pow]
    have hg : v (4 * (X ^ 3 + A * X + B)) ≤ v X ^ 3 :=
      mulLeM_3 4 h4.le (addLeC hvImpl (addLeC hvImpl (by rw [map_pow])
        (mulLeM_3 A hA varsX)) (hB.trans hPowEqOneLePow_78))
    rw [hφ]
    exact max_eq_right (hg.trans ltTransPolynomialIdentityLt.le)

end Bounds

section MvPolynomialPolynomialConstBallData

variable {L : Type} [Field L]

private lemma twoCubicEqPow_5 (W : WeierstrassCurve L) (δ : L) (hδ : δ ≠ 0) (x : L) :
    11664 * twoCubic W x = δ ^ 6 * (((36 * x + 3 * W.b₂) / δ ^ 2) ^ 3 +
      (-27 * W.c₄ / δ ^ 4) * ((36 * x + 3 * W.b₂) / δ ^ 2) + (-54 * W.c₆ / δ ^ 6)) := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  field_simp
  ring

open Classical in
private lemma xRepIdentity_11 (W : WeierstrassCurve L) (P : W.toAffine.Point) (hP : P ≠ 0)
    (h2 : P + P ≠ 0) :
    (P + P).xRep 0 * twoCubic W (P.xRep 0) =
      P.xRep 0 ^ 4 - W.b₄ * P.xRep 0 ^ 2 - 2 * W.b₆ * P.xRep 0 - W.b₈ ∧
      twoCubic W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    by_cases hy : y = W.toAffine.negY x y
    · exact absurd (Affine.Point.add_self_of_Y_eq hy) h2
    rw [Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (Affine.equation_iff x y).1 h.1
    have hd : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY]
      linear_combination h0
    have hψ : twoCubic W x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
      simp only [twoCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination (-4 : L) * heq
    refine ⟨?_, by rw [hψ]; exact pow_ne_zero 2 hd⟩
    set ℓ := W.toAffine.slope x x y y with contDiffAtInProof_19
    have hℓ : ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      have hd' : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
        simp only [Affine.negY]
        ring
      rw [contDiffAtInProof_19, Affine.slope_of_Y_ne rfl hy, hd', div_mul_cancel₀ _ hd]
    simp only [Affine.addX, twoCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
      W.a₁ * y) + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ +
      (-4 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - x) - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x)) * heq

private lemma twoCubicEqPow_7 (W : WeierstrassCurve L) (x : L) :
    46656 * (36 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) + 3 * W.b₂ * twoCubic W x) =
      (36 * x + 3 * W.b₂) ^ 4 + 54 * W.c₄ * (36 * x + 3 * W.b₂) ^ 2 +
        432 * W.c₆ * (36 * x + 3 * W.b₂) + 729 * W.c₄ ^ 2 := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  linear_combination (-419904 : L) * W.b_relation

open Classical in
private lemma xRepIdentity_18 (W : WeierstrassCurve L) (δ : L) (hδ : δ ≠ 0)
    (xRepInProof_7 : (11664 : L) ≠ 0) (P : W.toAffine.Point) (hP : P ≠ 0) (h2 : P + P ≠ 0) :
    4 * (xRepInProof W δ P ^ 3 + (-27 * W.c₄ / δ ^ 4) * xRepInProof W δ P +
        (-54 * W.c₆ / δ ^ 6)) * xRepInProof W δ (P + P) =
      xRepInProof W δ P ^ 4 - 2 * (-27 * W.c₄ / δ ^ 4) * xRepInProof W δ P ^ 2 -
        8 * (-54 * W.c₆ / δ ^ 6) * xRepInProof W δ P + (-27 * W.c₄ / δ ^ 4) ^ 2 ∧
    xRepInProof W δ P ^ 3 + (-27 * W.c₄ / δ ^ 4) * xRepInProof W δ P +
      (-54 * W.c₆ / δ ^ 6) ≠ 0 := by
  obtain ⟨h1, hψ⟩ := xRepIdentity_11 W P hP h2
  have hs := twoCubicEqPow_5 W δ hδ (P.xRep 0)
  simp only [xRepInProof]
  have hg : ((36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2) ^ 3 +
      (-27 * W.c₄ / δ ^ 4) * ((36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2) + (-54 * W.c₆ / δ ^ 6) =
      11664 * twoCubic W (P.xRep 0) / δ ^ 6 := by
    rw [hs]
    field_simp
  rw [hg]
  refine ⟨?_, div_ne_zero (mul_ne_zero xRepInProof_7 hψ) (pow_ne_zero 6 hδ)⟩
  calc _ = 46656 * (36 * ((P + P).xRep 0 * twoCubic W (P.xRep 0)) +
        3 * W.b₂ * twoCubic W (P.xRep 0)) / δ ^ 8 := by
        field_simp
        ring
    _ = ((36 * P.xRep 0 + 3 * W.b₂) ^ 4 + 54 * W.c₄ * (36 * P.xRep 0 + 3 * W.b₂) ^ 2 +
        432 * W.c₆ * (36 * P.xRep 0 + 3 * W.b₂) + 729 * W.c₄ ^ 2) / δ ^ 8 := by
        rw [h1, twoCubicEqPow_7]
    _ = _ := by
        field_simp
        ring

end MvPolynomialPolynomialConstBallData

private lemma icoIdentity_20 {G : Type} [AddCommGroup G] (f : G → ℝ) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) {T : G} (hT : addOrderOf T = p) :
    ∏ k ∈ Finset.Ico 1 p, f (k • T + k • T) = ∏ k ∈ Finset.Ico 1 p, f (k • T) := by
  have hrw : ∀ k : ℕ, k • T + k • T = ((2 * k) % p) • T := fun k => by
    rw [← two_nsmul, smul_smul, ← hT, mod_addOrderOf_nsmul]
  simp_rw [hrw]
  have hmem : ∀ k ∈ Finset.Ico 1 p, (2 * k) % p ∈ Finset.Ico 1 p := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hp.pos⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hinj : Set.InjOn (fun k => (2 * k) % p) (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have hcop : Nat.gcd p 2 = 1 :=
      Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
    have h := Nat.ModEq.cancel_left_of_coprime hcop (show 2 * a ≡ 2 * b [MOD p] from hab)
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at h
    exact h
  have himage : (Finset.Ico 1 p).image (fun k => (2 * k) % p) = Finset.Ico 1 p := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
      exact hmem k hk
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.prod_image (f := fun m => f (m • T)) hinj, himage]

theorem primeCoprime : AbsoluteValueWeierstrassCurve_7 := by
  classical
  intro L _ v W δ p T hvImpl hΔ hp hPBound hvp hj hδ hT
  have hValueNonneg : δ ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hδ]; ring)
  have hcop : ∀ q : ℕ, q.Prime → q < p → Nat.Coprime q p := fun q hq hqp =>
    (Nat.coprime_primes hq hp).2 (by omega)
  have h2 : v (2 : L) = 1 := by
    exact_mod_cast oneIdentity_24 hvImpl hvp (hcop 2 Nat.prime_two (by omega))
  have h3 : v (3 : L) = 1 := by
    exact_mod_cast oneIdentity_24 hvImpl hvp (hcop 3 Nat.prime_three (by omega))
  have hunit : ∀ a b : ℕ, v ((2 : L) ^ a * 3 ^ b) = 1 := fun a b => by
    rw [map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, one_mul]
  have h4 : v (4 : L) = 1 := by
    rw [show (4 : L) = 2 ^ 2 * 3 ^ 0 by norm_num]; exact hunit 2 0
  have memComplSingletonIff_3 : v (27 : L) = 1 := by
    rw [show (27 : L) = 2 ^ 0 * 3 ^ 3 by norm_num]; exact hunit 0 3
  have hLogEqLogLeSubOneOfPos : v (54 : L) = 1 := by
    rw [show (54 : L) = 2 ^ 1 * 3 ^ 3 by norm_num]; exact hunit 1 3
  have xRepInProof_7 : v (11664 : L) = 1 := by
    rw [show (11664 : L) = 2 ^ 4 * 3 ^ 6 by norm_num]; exact hunit 4 6
  have hbig : v (136048896 : L) = 1 := by
    rw [show (136048896 : L) = 2 ^ 8 * 3 ^ 12 by norm_num]; exact hunit 8 12
  have hPowEqMapPow_4 : 0 < v δ := v.pos hValueNonneg
  have hValuationEqWithZero : v W.Δ = v δ ^ 12 := by rw [← hδ, map_pow]
  have hc4Impl : v W.c₄ ≤ v δ ^ 4 := by
    have h' : v W.c₄ ^ 3 ≤ (v δ ^ 4) ^ 3 := by rw [← pow_mul, ← hValuationEqWithZero]; exact hj
    exact (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) (by norm_num)).1 h'
  have hc6Impl : v W.c₆ ≤ v δ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have h1728 : v (1728 : L) ≤ 1 := by
      exact_mod_cast hvImpl.apply_natCast_le_one (n := 1728) (by simp) (by simp)
    have h' : v W.c₆ ^ 2 ≤ (v δ ^ 6) ^ 2 := by
      rw [← map_pow, hrel, ← pow_mul]
      refine subLeC_2 hvImpl ?_ (mulLeM_3 _ h1728 hValuationEqWithZero.le)
      rw [map_pow, show 6 * 2 = 4 * 3 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (v.nonneg _) hc4Impl 3
    exact (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) (by norm_num)).1 h'
  obtain ⟨A, hAEqAdd⟩ : ∃ A : L, A = -27 * W.c₄ / δ ^ 4 := ⟨_, rfl⟩
  obtain ⟨B, hBdefImpl⟩ : ∃ B : L, B = -54 * W.c₆ / δ ^ 6 := ⟨_, rfl⟩
  have hA : v A ≤ 1 := by
    rw [hAEqAdd, map_div₀, map_mul, map_neg_eq_map, memComplSingletonIff_3, one_mul, map_pow,
      div_le_one (pow_pos hPowEqMapPow_4 4)]
    exact hc4Impl
  have hB : v B ≤ 1 := by
    rw [hBdefImpl, map_div₀, map_mul, map_neg_eq_map, hLogEqLogLeSubOneOfPos, one_mul, map_pow,
      div_le_one (pow_pos hPowEqMapPow_4 6)]
    exact hc6Impl
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) = 1 := by
    have he : 4 * A ^ 3 + 27 * B ^ 2 = -136048896 := by
      rw [hAEqAdd, hBdefImpl]
      field_simp
      linear_combination 78732 * W.c_relation + 136048896 * hδ
    rw [he, map_neg_eq_map, hbig]
  have hNeInProof : ∀ m ∈ Finset.Ico 1 p, m • T ≠ 0 := by
    intro m hm h0
    rw [Finset.mem_Ico] at hm
    have := Nat.le_of_dvd (by omega) (hT ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    omega
  have hrw : ∀ k : ℕ, k • T + k • T = ((2 * k) % p) • T := fun k => by
    rw [← two_nsmul, smul_smul, ← hT, mod_addOrderOf_nsmul]
  have hne2 : ∀ k ∈ Finset.Ico 1 p, k • T + k • T ≠ 0 := by
    intro k hk
    rw [hrw]
    apply hNeInProof
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hp.pos⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hXRep_15 : (11664 : L) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at xRepInProof_7
    exact zero_ne_one xRepInProof_7
  have hψ : ∀ P : W.toAffine.Point, v (twoCubic W (P.xRep 0)) =
      v δ ^ 6 * v (xRepInProof W δ P ^ 3 + A * xRepInProof W δ P + B) := by
    intro P
    have hs := congrArg v (twoCubicEqPow_5 W δ hValueNonneg (P.xRep 0))
    rw [map_mul, xRepInProof_7, one_mul, map_mul, map_pow] at hs
    rw [hs, hAEqAdd, hBdefImpl]
    rfl
  have hkeyImpl : ∀ P : W.toAffine.Point, P ≠ 0 → P + P ≠ 0 →
      v (xRepInProof W δ P ^ 3 + A * xRepInProof W δ P + B) *
          max 1 (v (xRepInProof W δ (P + P))) = max 1 (v (xRepInProof W δ P)) ^ 4 := by
    intro P hP hP2
    obtain ⟨hd, hg0⟩ := xRepIdentity_18 W δ hValueNonneg hXRep_15 P hP hP2
    rw [← hAEqAdd, ← hBdefImpl] at hd hg0
    have hm := maxIdentity_79 hvImpl hA hB h4 hD (X := xRepInProof W δ P)
    rw [← hd, map_mul, map_mul, map_mul, h4, one_mul] at hm
    have hValuationIdentity_4 : 0 < v (xRepInProof W δ P ^ 3 + A * xRepInProof W δ P + B) := v.pos hg0
    rw [← hm, mul_max_of_nonneg _ _ hValuationIdentity_4.le, mul_one]
  set M : ℕ → ℝ := fun k => max 1 (v (xRepInProof W δ (k • T))) with hMdefImpl
  set g : ℕ → ℝ := fun k =>
    v (xRepInProof W δ (k • T) ^ 3 + A * xRepInProof W δ (k • T) + B) with hgdef
  have hprodImpl : (∏ k ∈ Finset.Ico 1 p, g k) * ∏ k ∈ Finset.Ico 1 p, M k =
      (∏ k ∈ Finset.Ico 1 p, M k) ^ 4 := by
    have permInProof_11 := icoIdentity_20 (fun P => max 1 (v (xRepInProof W δ P))) hp
      (by omega) hT
    calc (∏ k ∈ Finset.Ico 1 p, g k) * ∏ k ∈ Finset.Ico 1 p, M k =
        (∏ k ∈ Finset.Ico 1 p, g k) *
          ∏ k ∈ Finset.Ico 1 p, max 1 (v (xRepInProof W δ (k • T + k • T))) :=
          congrArg _ permInProof_11.symm
      _ = ∏ k ∈ Finset.Ico 1 p, M k ^ 4 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k hk => hkeyImpl _ (hNeInProof k hk) (hne2 k hk)
      _ = _ := Finset.prod_pow _ _ _
  have hMPos : 0 < ∏ k ∈ Finset.Ico 1 p, M k :=
    Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hg3 : ∏ k ∈ Finset.Ico 1 p, g k = (∏ k ∈ Finset.Ico 1 p, M k) ^ 3 := by
    apply mul_right_cancel₀ hMPos.ne'
    rw [hprodImpl]
    ring
  have infinitePlaceInProof_41 : v (icoTwoCubic W p T) = (∏ k ∈ Finset.Ico 1 p, g k) ^ 2 := by
    rw [icoTwoCubic, map_div₀, map_pow, map_pow, map_prod, hValuationEqWithZero]
    rw [Finset.prod_congr rfl fun k _ => hψ (k • T), Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Ico]
    have hpowImpl : ((v δ ^ 6) ^ (p - 1)) ^ 2 = (v δ ^ 12) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rw [mul_pow, hpowImpl, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hPowEqMapPow_4.ne'))]
  rw [infinitePlaceInProof_41, hg3, ← pow_mul, Finset.prod_pow]

end Corollaries
