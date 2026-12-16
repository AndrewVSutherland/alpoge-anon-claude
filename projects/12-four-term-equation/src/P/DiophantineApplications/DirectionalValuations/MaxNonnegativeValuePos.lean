import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace hnnInProof_4

theorem subringIdentityIdentity_239 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  rw [h]
  field_simp
  ring

theorem powBoundInProof_1934 {B A N c a b a' o oneMemPow : Γ} (h : B * o ≤ a' * oneMemPow)
    (h1 : a' * a * oneMemPow ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * oneMemPow) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * oneMemPow ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem powBoundInProof_1485 {B A N c a b a' b' o oneMemPow powBoundInProof : Γ} (h : B * o ≤ max (a' * oneMemPow) (b' * powBoundInProof))
    (h1 : a' * a * oneMemPow ^ 7 * c ≤ N) (h2 : b' * b * powBoundInProof ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * oneMemPow) (b' * powBoundInProof) with hm | hm <;> rw [hm] at h
  · exact powBoundInProof_1934 h h1 hb ha'
  · rw [mul_comm a b]
    exact powBoundInProof_1934 h h2 ha hb'

theorem powLeNonnegative_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) :
    w (u 0 + u 1) ^ 7 * maxWronskianRatio D w u ≤ maxCoordinateValuation w u ^ 7 * pairedWronskianRatio D w u := by
  have hNeInProof := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, subringIdentity D (u i) = l i := ⟨fun i => subringIdentity D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, subringIdentity, mul_div_cancel₀ _ (hNeInProof i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, subringIdentity D (u i / u j) = l i - l j := fun i j => by
    rw [subringIdentityIdentity_239 D (hNeInProof i) (hNeInProof j), hl, hl]
  set A := maxCoordinateValuation w u with hAEqAdd
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have h01Impl : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have h10Impl : pp D w u 1 0 ≤ pairedWronskianRatio D w u := hsym 0 1 ▸ h01Impl
  have h32 : pp D w u 3 2 ≤ pairedWronskianRatio D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ pairedWronskianRatio D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have finsuppSingle_53 : ∀ i j, pp D w u i j ≤ pairedWronskianRatio D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * pairedWronskianRatio D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have hPowIdentity_9 : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ pairedWronskianRatio D w u → pp D w u j' j ≤ pairedWronskianRatio D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * pairedWronskianRatio D w u := by
    intro i i' j j' hb hDl hs hi hj
    have hidImpl : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination hDl - l j * hs
    have hvImpl : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, hidImpl, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact powBoundInProof_1485 hvImpl hi hj (hle i) (hle j) (hle i') (hle j')
  have hAddCommIdentity_2 := hPowIdentity_9 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    h01Impl h23
  have hLinearCombinationIdentity := hPowIdentity_9 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) h10Impl h23
  have hAddCommIdentity := hPowIdentity_9 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    h01Impl h32
  have hLinearCombinationIdentity_2 := hPowIdentity_9 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) h10Impl h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * pairedWronskianRatio D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact finsuppSingle_53 _ _ (hdiag 0)
    · exact finsuppSingle_53 _ _ h01Impl
    · exact hLinearCombinationIdentity_2
    · exact hLinearCombinationIdentity
    · exact finsuppSingle_53 _ _ h10Impl
    · exact finsuppSingle_53 _ _ (hdiag 1)
    · exact hAddCommIdentity
    · exact hAddCommIdentity_2
    · rw [hsym 2 0]; exact hLinearCombinationIdentity_2
    · rw [hsym 2 1]; exact hAddCommIdentity
    · exact finsuppSingle_53 _ _ (hdiag 2)
    · exact finsuppSingle_53 _ _ h23
    · rw [hsym 3 0]; exact hLinearCombinationIdentity
    · rw [hsym 3 1]; exact hAddCommIdentity_2
    · exact finsuppSingle_53 _ _ h32
    · exact finsuppSingle_53 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : maxWronskianRatio D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem subringIdentityIdentity_82 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * subringIdentity D x := by
  unfold subringIdentity; field_simp

theorem subringIdentityIdentity_79 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]

theorem nEqPow {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (hSStrictBound : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (hNLtE : n < E) (hpos : 0 < E * n) (ht1Impl : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans hSStrictBound
  have hsne : s ≠ 0 := hs0.ne'
  have hNeDistinct : β ≠ 0 := hβ.ne'
  have hAddBound_21 : E * n ≠ 0 := hpos.ne'
  have hE0 : E ≠ 0 := left_ne_zero_of_mul hAddBound_21
  have hn0Impl : n ≠ 0 := right_ne_zero_of_mul hAddBound_21
  have hL0Impl : L ≠ 0 := by
    rintro rfl
    exact hE0 (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 hL0Impl
  have hAddBound_15 : β < 1 := hSStrictBound.trans hs1
  have k1Impl : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at ht1Impl
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at ht1Impl
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 hE0)).1 ht1Impl
  have absDiv : s ^ 5 < s := by
    have : s ^ 5 = s * s ^ 4 := by field_simp
    rw [this]
    calc s * s ^ 4 < s * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn : n = s * s * N ^ 7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1 : B ^ 7 ≤ (s * N) ^ 7 := pow_le_pow_left₀ zero_le hB1 7
      have a2 : (s * N) ^ 7 = (s * s * N ^ 7) * s ^ 5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B ^ 7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1 : n ≤ (β * L) ^ 7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2 : β ^ 7 * E ≤ β ^ 7 * (s ^ 5 * L ^ 7) := by
        calc β ^ 7 * E ≤ s ^ 5 * n := k1Impl
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have a4Impl : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right absDiv (pow_pos hLp 7)
      exact absurd a3 (not_le.2 a4Impl)
  have inlInr : N ≠ 0 := by
    rintro rfl
    exact hn0Impl (by rw [hnn]; simp)
  have hNLeP : 0 < N := zero_lt_iff.2 inlInr
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) hNLeP
  have k2Impl : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := k1Impl
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have hPowEqLeSelfPow_11 : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have hPowEqPowLeOfLeOne_2 : β ^ 7 < s := (pow_le_of_le_one zero_le hAddBound_15.le (by norm_num)).trans_lt hSStrictBound
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' k2Impl le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left hPowEqPowLeOfLeOne_2
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos hNLeP 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have hAlgebraMapIdentity_8 : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := hNLtE
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 hNLeP
  have hB2 : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right hAlgebraMapIdentity_8 hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := hPowEqLeSelfPow_11
  have hJImpl : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have hSumUnivSixIdentity : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left hSumUnivSixIdentity (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have hMulEqBy_167 : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right hAddBound_15 hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := hPowEqLeSelfPow_11
  exact ⟨hnn, hLp, hNLeP, hJImpl, hB2, hPowEqLeSelfPow_11, hMulEqBy_167⟩

theorem leAntisymmSupLeEq_10 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ maxCoordinateValuation w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem unfoldEqInProof_35 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [leAntisymmSupLeEq_10]; rfl

theorem leAntisymmSupLeEq_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [unfoldEqInProof_35]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [unfoldEqInProof_35]; simp
      _ ≤ maxWronskianRatio D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem equivSumComp_14 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem nonnegativeLeGam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (hNeInProof : ∀ i, u i ≠ 0) (hb0Impl : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hN : CondSuccCondition D w u) (h13 : w (u 1) < w (u 3))
    (hz : maxNonnegative_2 D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) (hpos : 0 < maxWronskianRatio D w u * pairedWronskianRatio D w u)
    (hep : maxWronskianRatio D w u ≤ pp D w u 1 3) :
    (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 ≤ isUnitIffEval w u (gam_3 D δ q u / u 0) := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2' := hNeInProof 2
  have h3 := hNeInProof 3
  have hPowIdentity_11 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have h01Impl : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : maxCoordinateValuation w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (h01Impl.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hq0Impl : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, h01Impl]
  have hq2Impl : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self hPowIdentity_11]
  have hLtOfLtOfLeIdentity_7 : w (u 0 / u 1) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hPowIdentity_11)]; exact h13
  have filterInProof_54 : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero hb0Impl h3))
  have hSStrictBound : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 hPowIdentity_11)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, subringIdentityIdentity_79 D (hNeInProof i) (hNeInProof j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : maxWronskianRatio D w u = w (u 1 / u 3) * w (subringIdentity D (u 1) - subringIdentity D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : pairedWronskianRatio D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (subringIdentity D (u 0) - subringIdentity D (u 1)) ^ 7)
      (w (subringIdentity D (u 2) - subringIdentity D (u 3)) ^ 7) := by
    unfold pairedWronskianRatio; rw [hpp, hpp, hq0Impl, hq2Impl, div_self h3, map_one, one_mul, one_mul]
  have hSubringIdentityIdentity_22 : u 2 * subringIdentity D (u 2) = -(u 0 * subringIdentity D (u 0) + u 1 * subringIdentity D (u 1) + u 3 * subringIdentity D (u 3)) := by
    rw [← subringIdentityIdentity_82 D h2', ← subringIdentityIdentity_82 D h0, ← subringIdentityIdentity_82 D h1,
      ← subringIdentityIdentity_82 D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have hobImpl : subringIdentity D ((u 0 + u 1) / u 3) =
      (u 0 * subringIdentity D (u 0) + u 1 * subringIdentity D (u 1)) / (u 0 + u 1) - subringIdentity D (u 3) := by
    rw [subringIdentityIdentity_79 D hb0Impl h3, ← subringIdentityIdentity_82 D h0, ← subringIdentityIdentity_82 D h1, ← map_add]
    rfl
  have hrel0 : u 2 / u 3 * (subringIdentity D (u 2) - subringIdentity D (u 3)) =
      -(u 0 / u 3 * (subringIdentity D (u 0) - subringIdentity D (u 1))) - (u 0 + u 1) / u 3 * (subringIdentity D (u 1) - subringIdentity D (u 3)) := by
    field_simp
    linear_combination hSubringIdentityIdentity_22 - subringIdentity D (u 3) * hsum
  have hDb : (u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (subringIdentity D (u 2) - subringIdentity D (u 3))) := by
    rw [hobImpl]
    field_simp
    linear_combination hSubringIdentityIdentity_22 - subringIdentity D (u 3) * hsum
  have hB : w (subringIdentity D (u 2) - subringIdentity D (u 3)) ≤ max (w (u 1 / u 3) * w (subringIdentity D (u 0) - subringIdentity D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (subringIdentity D (u 1) - subringIdentity D (u 3))) := by
    have := congrArg w hrel0
    rw [map_mul, hq2Impl, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, hq0Impl]
    · rw [map_mul]
  have hscImpl : smallerPairValuationRatio w u = w (u 1 / u 3) := by
    unfold smallerPairValuationRatio; rw [hnA, h01Impl, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold maxNonnegative_2 at hz
  have ht1Impl := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, hscImpl] at ht1Impl
  rw [show maxNonnegative D w δ u ^ 14 = (maxNonnegative D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have hArithmeticEqProd : maxNonnegative D w δ u = w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold maxNonnegative
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold nonnegativeMaxNonnegative; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, hLtOfLtOfLeIdentity_7, hq2Impl, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [hArithmeticEqProd] at hjs
  obtain ⟨hnn, hLp, hNLeP, hJImpl, hB2, hPowEqLeSelfPow_11, hMulEqBy_167⟩ :=
    nEqPow hs1 filterInProof_54 hSStrictBound hB hE hn hN.1 hpos ht1Impl hjs
  have hL0Impl : subringIdentity D (u 1) - subringIdentity D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have inlInr : subringIdentity D (u 0) - subringIdentity D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 hNLeP.ne'
  have hT : (u 0 + u 1) / u 3 * (subringIdentity D ((u 0 + u 1) / u 3) - (subringIdentity D (u 1) - subringIdentity D (u 3))) =
      u 0 / u 3 * (subringIdentity D (u 0) - subringIdentity D (u 1)) := by
    rw [hobImpl]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have hSubringIdentityEqLam : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1) - subringIdentity D (u 3) := by
    rw [hU, subringIdentityIdentity_76, subringIdentityIdentity_79 D h1 h3]
  have complexInProof_10 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hb0Impl h3
  have hcneImpl : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 hcneImpl
  have hAddEqSubringIdentity : w ((u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3)) = w (subringIdentity D (u 2) - subringIdentity D (u 3)) := by
    rw [hDb, Valuation.map_neg, map_mul, hq2Impl, one_mul]
  have hValueNonneg : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have traceInProof_6 : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have hAddIdentity_410 : (u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold jjImpl symbol; rw [map_neg]; field_simp; ring
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have hJJ : w ((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (subringIdentity D (u 2) - subringIdentity D (u 3))) := by
    rw [hAddIdentity_410]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, subringIdentityIdentity_82 D complexInProof_10, hAddEqSubringIdentity,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero hw2Impl ((Valuation.ne_zero_iff w).2 hcneImpl)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (subringIdentity D (u 2) - subringIdentity D (u 3)) := mul_le_mul' traceInProof_6 le_rfl
      _ = w (subringIdentity D (u 2) - subringIdentity D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (subringIdentity D (u 1) - subringIdentity D (u 3)) * w (u 1 / u 3) * w (subringIdentity D (u 0) - subringIdentity D (u 1)) with hM
  have hM0Impl : M ≠ 0 := (mul_pos (mul_pos hLp (filterInProof_54.trans hSStrictBound)) hNLeP).ne'
  have e1 : w (((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 hJJ with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt hJImpl
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt hB2
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3)), hAddEqSubringIdentity]
    refine lt_of_le_of_lt ?_ hB2
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have e3Impl : w (q ((u 0 + u 1) / u 3) * (subringIdentity D (u 1) - subringIdentity D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ hPowEqLeSelfPow_11
    exact mul_le_mul' (hq.bound _) le_rfl
  have e4 : w ((u 0 + u 1) / u 3 * (subringIdentity D (u 1) - subringIdentity D (u 3)) *
      ((u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, hAddEqSubringIdentity]; exact hMulEqBy_167
  have hwTImpl : w ((u 0 + u 1) / u 3 * (subringIdentity D (u 1) - subringIdentity D (u 3)) *
      (subringIdentity D ((u 0 + u 1) / u 3) - (subringIdentity D (u 1) - subringIdentity D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      hq0Impl, hM, mul_assoc]
  have hnum : gam_3 D δ q u = ((u 0 + u 1) / u 3 * (subringIdentity D (u 1) - subringIdentity D (u 3)) *
      (subringIdentity D ((u 0 + u 1) / u 3) - (subringIdentity D (u 1) - subringIdentity D (u 3))) +
      ((((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (subringIdentity D (u 1) - subringIdentity D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (subringIdentity D (u 1) - subringIdentity D (u 3)) *
          ((u 0 + u 1) / u 3 * subringIdentity D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [gam_3, natDegreeIdentity, hSubringIdentityEqLam]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, hq2Impl]
  have derivationInProof_133 : w (gam_3 D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, hwTImpl]
    rw [hwTImpl]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) e3Impl) e4
  have hSubringIdentityIdentity_2 : w ((subringIdentity D (u 1) - subringIdentity D (u 3)) * (u 0 / u 3 * (subringIdentity D (u 0) - subringIdentity D (u 1)))) = M := by
    rw [map_mul, map_mul, hq0Impl, hM, mul_assoc]
  have hTne : (subringIdentity D (u 1) - subringIdentity D (u 3)) * (u 0 / u 3 * (subringIdentity D (u 0) - subringIdentity D (u 1))) ≠ 0 :=
    mul_ne_zero hL0Impl (mul_ne_zero (div_ne_zero h0 h3) inlInr)
  have hr : w (gam_3 D δ q u /
      ((subringIdentity D (u 1) - subringIdentity D (u 3)) * (u 0 / u 3 * (subringIdentity D (u 0) - subringIdentity D (u 1))))) = 1 := by
    rw [map_div₀, derivationInProof_133, hSubringIdentityIdentity_2, div_self hM0Impl]
  have hidImpl : (∏ i, u i) ^ 2 * (gam_3 D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (subringIdentity D (u 1) - subringIdentity D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (subringIdentity D (u 0) - subringIdentity D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (gam_3 D δ q u /
          ((subringIdentity D (u 1) - subringIdentity D (u 3)) * (u 0 / u 3 * (subringIdentity D (u 0) - subringIdentity D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold isUnitIffEval
  rw [hidImpl, map_mul, map_pow w (gam_3 D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, hq2Impl, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, hq0Impl]

theorem charZeroCharZeroOfInjectiveAlgebra_39 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : CondSuccCondition D w u) (h13 : w (u 1) < w (u 3)) (hR : dEqAdd D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hSubMembership := hS K F D u hu w δ q h2 hδ hq
  have hZImpl : dEqAdd D w δ u = maxNonnegative_2 D w δ u := hSubMembership.2.2 hnn
  have hpos : 0 < maxWronskianRatio D w u * pairedWronskianRatio D w u := by
    refine zero_lt_iff.2 fun h0 => hSubMembership.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have hPowIdentity_11 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have h01Impl : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : maxCoordinateValuation w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (h01Impl.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, subringIdentityIdentity_79 D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hPowIdentity_11), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (subringIdentity D (u i) - subringIdentity D (u 3)) ^ 7)
        (w (u j / u 3) * w (subringIdentity D (u j) - subringIdentity D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (subringIdentity D (u i) - subringIdentity D (u j)) ≤
        max (w (subringIdentity D (u i) - subringIdentity D (u 3))) (w (subringIdentity D (u j) - subringIdentity D (u 3))) := by
      have := Valuation.map_sub w (subringIdentity D (u i) - subringIdentity D (u 3)) (subringIdentity D (u j) - subringIdentity D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (subringIdentity D (u i) - subringIdentity D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (subringIdentity D (u i) - subringIdentity D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (subringIdentity D (u i) - subringIdentity D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (subringIdentity D (u j) - subringIdentity D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (subringIdentity D (u j) - subringIdentity D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (subringIdentity D (u j) - subringIdentity D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (subringIdentity D (u k) - subringIdentity D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (subringIdentity D (u k) - subringIdentity D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (pairedWronskianRatio D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have hPowEqPowPos_14 : maxWronskianRatio D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : maxWronskianRatio D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (pairedWronskianRatio D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : maxNonnegative_2 D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 := hZImpl.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have hMaxLeIdentity_3 : maxWronskianRatio D w u ≤ pp D w u 1 3 := hPowEqPowPos_14.trans (max_le le_rfl hc)
    have key := nonnegativeLeGam D w δ q u ofMulPow_2 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos hMaxLeIdentity_3
    have hlowImpl := hL (Equiv.refl _) (gam_3 D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change isUnitIffEval w u (gam_3 D δ q u / u 0) < dEqAdd D w δ u at hlowImpl
    rw [hR] at hlowImpl
    exact absurd key (not_le.2 hlowImpl)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have e3Impl : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have hv0Impl : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have hOneIdentity_14 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, e3Impl]
    have hsvImpl := equivSumComp_14 hu (swap (0 : Fin 4) 1)
    have hEquivIdentity_6 : maxWronskianRatio D w (u ∘ swap (0 : Fin 4) 1) = maxWronskianRatio D w u := leAntisymmSupLeEq_17 D w u _
    have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w (u ∘ swap (0 : Fin 4) 1) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio
      rw [unfoldEqInProof_35, unfoldEqInProof_35, e0, e1, e2, e3Impl, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (subringIdentity D (u 1))]
      congr 1
      ac_rfl
    have aevalInProof_81 : CondSuccCondition D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [hEquivIdentity_6, hNonnegativeEqUnfold_2]; exact hnn, ?_, ?_⟩
      · rw [hv0Impl, hv1, add_comm, h01Impl]; exact hN.2.1
      · rw [hv0Impl, hv1, hOneIdentity_14, add_comm]; exact hN.2.2
    have hSwapEqBy_2 : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, hOneIdentity_14, h01Impl]; exact h13
    have hCNeAdd := hS K F D (u ∘ swap (0 : Fin 4) 1) hsvImpl w δ q h2 hδ hq
    have hzvImpl : maxNonnegative_2 D w δ (u ∘ swap (0 : Fin 4) 1) =
        (maxWronskianRatio D w (u ∘ swap (0 : Fin 4) 1) * pairedWronskianRatio D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← hCNeAdd.2.2 aevalInProof_81.1, hSubMembership.2.1 (swap (0 : Fin 4) 1), hR, hEquivIdentity_6, hNonnegativeEqUnfold_2]
    have hSwapEqBy : 0 < maxWronskianRatio D w (u ∘ swap (0 : Fin 4) 1) * pairedWronskianRatio D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [hEquivIdentity_6, hNonnegativeEqUnfold_2]; exact hpos
    have hMaxEqBy_47 : maxWronskianRatio D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [hEquivIdentity_6, unfoldEqInProof_35, e1, e3Impl]; exact hPowEqPowPos_14.trans (max_le hc le_rfl)
    have hEquivPerm : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := hsvImpl.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := nonnegativeLeGam D w δ q (u ∘ swap (0 : Fin 4) 1) ofMulPow_2 hsvImpl.ne
      (hsvImpl.off 0 1 (by decide)) hEquivPerm hδ hq aevalInProof_81 hSwapEqBy_2 hzvImpl hSwapEqBy hMaxEqBy_47
    have hlowImpl := hL (swap (0 : Fin 4) 1)
      (gam_3 D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨aevalInProof_81, rfl⟩)
    rw [hR, ← hEquivIdentity_6, ← hNonnegativeEqUnfold_2] at hlowImpl
    exact absurd key (not_le.2 hlowImpl)

theorem leAntisymmSupLeEq_9 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ maxCoordinateValuation w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem unfoldEqInProof_24 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [leAntisymmSupLeEq_9]
  rfl

theorem leAntisymmSupLeEq_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ maxWronskianRatio D w u
    rw [unfoldEqInProof_24]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ maxWronskianRatio D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [unfoldEqInProof_24]; simp
      _ ≤ maxWronskianRatio D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem equivSumComp_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : SubMatrixRelEqCases D u) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem submoduleCondition_53 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (hnnInProof : dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u) (hL : SubmoduleCondition D w δ q u) :
    SubmoduleCondition D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [hnnInProof]
  exact hL (σ * τ) E hE


theorem keyPerm_3 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : CondSuccCondition D w u) (h31 : w (u 3) < w (u 1)) (hR : dEqAdd D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 s3Impl
    have hu' := equivSumComp_2 σ hu
    have hep := leAntisymmSupLeEq_13 D w u σ
    have hnn' : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio
      rw [unfoldEqInProof_24, unfoldEqInProof_24, s0, s1, s2, s3Impl]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : CondSuccCondition D w (u ∘ σ) := by
      unfold CondSuccCondition at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, s3Impl] using hN.2.1
    have hValuation_2 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, s3Impl] using h31
    have hR' : dEqAdd D w δ (u ∘ σ) = (maxWronskianRatio D w (u ∘ σ) * pairedWronskianRatio D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact charZeroCharZeroOfInjectiveAlgebra_39 hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (submoduleCondition_53 σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' hValuation_2 hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem subringIdentityEqSub_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g / h) = D g / g - D h / h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_188 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]


theorem mulBoundInProof_480 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * jjImpl D δ (-x) b - b * jjImpl D δ x b) ≤ w (D b) := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs : w (δ (-x) + δ x) ≤ w 2 * w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0 : F) - δ (-x) - δ x = -(δ (-x) + δ x) by ring, Valuation.map_neg] at this
    exact this
  have key : b * jjImpl D δ (-x) b - b * jjImpl D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold jjImpl symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 ofMulPow_2) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem addEqSubringIdentity_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * subringIdentity D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3) =
      -(u 2 / u 3) * subringIdentity D (u 2 / u 3) - u 0 / u 3 * subringIdentity D (u 0 / u 1) ∧
    gam_3 D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * subringIdentity D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      subringIdentity D (u 1 / u 3) * (u 0 / u 3 * subringIdentity D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have hDb : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * subringIdentity D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold subringIdentity; field_simp
  have hrel : (u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3) =
      -(u 2 / u 3) * subringIdentity D (u 2 / u 3) - u 0 / u 3 * subringIdentity D (u 0 / u 1) := by
    rw [subringIdentityEqSub_8 D h1 h3, subringIdentityEqSub_8 D h2 h3, subringIdentityEqSub_8 D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨hDb, hrel, ?_⟩
  have hb0Impl : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by
    rw [neg_div, subringIdentityIdentity_188]
  have hobImpl : subringIdentity D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have hkeyImpl : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3) =
      u 0 / u 3 * subringIdentity D (u 0 / u 1) := by
    rw [hDb, hrel]; ring
  unfold gam_3 natDegreeIdentity
  simp only []
  rw [hU, hobImpl, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := subringIdentity D (u 1 / u 3)
  rw [← hkeyImpl]
  field_simp

theorem gamEqSubringIdentity_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (heightLeFinrank : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (subringIdentity D (u 2 / u 3)) ≤ w (subringIdentity D (u 0 / u 1)))
    (hpe : w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 1 / u 3)))
    (hp0 : 0 < w (subringIdentity D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (subringIdentity D (u 1 / u 3)) * w (subringIdentity D (u 0 / u 1)) ^ 7) :
    w (gam_3 D δ q u) = w (subringIdentity D (u 1 / u 3)) * w (subringIdentity D (u 0 / u 1)) := by
  obtain ⟨hDb, hrel, hexpImpl⟩ := addEqSubringIdentity_8 D δ q u hu
  have h3 := hu.ne 3
  have hPowEqPowPos_15 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, heightLeFinrank i, div_self hPowEqPowPos_15]
  set p := w (subringIdentity D (u 0 / u 1)) with hp
  set r := w (subringIdentity D (u 2 / u 3)) with hr
  set e := w (subringIdentity D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with hBEqMatrix
  have hb0Impl : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [hBEqMatrix, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have hAddEqValuation_6 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have hAddEqSubringIdentity : w (D b) = r := by
    rw [hDb, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have hrrImpl : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * jjImpl D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hjU : w (b * jjImpl D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := mulBoundInProof_480 D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) hb0Impl
    rw [hAddEqSubringIdentity] at hd
    have hle : w (b * jjImpl D δ (-u 1 / u 3) b) ≤ max (w (b * jjImpl D δ (u 1 / u 3) b)) r := by
      have : b * jjImpl D δ (-u 1 / u 3) b =
          (b * jjImpl D δ (-(u 1 / u 3)) b - b * jjImpl D δ (u 1 / u 3) b) + b * jjImpl D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) hrrImpl
  have hq1Impl : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have hT2Impl : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, hAddEqSubringIdentity]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le hq1Impl) ?_
    rw [pow_two]; exact hrrImpl
  have coefficientNormMvPolynomial : w (q b * subringIdentity D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have hcoordEach_2 : w (b * subringIdentity D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, hAddEqSubringIdentity]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have coefficientNormInProof : w ((b * jjImpl D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact hjU
  have hL : w (subringIdentity D (u 1 / u 3) * (u 0 / u 3 * subringIdentity D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * jjImpl D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * subringIdentity D (u 1 / u 3) ^ 2 + b * subringIdentity D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt coefficientNormInProof hT2Impl)) coefficientNormMvPolynomial)) hcoordEach_2)
  have hsum := congrArg w hexpImpl
  rw [map_mul, map_pow, hAddEqValuation_6, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem maxNonnegativeEqPow_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (hN : CondSuccCondition D w u) (heightLeFinrank : ∀ i, w (u i) = w (u 3)) (hnA : maxCoordinateValuation w u = w (u 3)) :
    maxNonnegative D w δ u = w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have hA0Impl : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  unfold maxNonnegative
  simp only [hN, ↓reduceIte]
  have hj : nonnegativeMaxNonnegative D δ u = (u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold nonnegativeMaxNonnegative; field_simp [hNeInProof 1, hNeInProof 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    heightLeFinrank 0, heightLeFinrank 1, heightLeFinrank 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem powIdentity_942 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (hNeInProof : ∀ i, u i ≠ 0) (heightLeFinrank : ∀ i, w (u i) = w (u 3)) :
    isUnitIffEval w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have hA0Impl : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  unfold isUnitIffEval
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, heightLeFinrank 0, heightLeFinrank 1, heightLeFinrank 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem gamBound_7 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hN : CondSuccCondition D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (subringIdentity D (u 2 / u 3)) ≤ w (subringIdentity D (u 0 / u 1)))
    (hZImpl : dEqAdd D w δ u = maxNonnegative_2 D w δ u) (hR : dEqAdd D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
    (hR0Impl : dEqAdd D w δ u ≠ 0) :
    dEqAdd D w δ u ≤ isUnitIffEval w u (gam_3 D δ q u / u 0) := by
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hAddEqValuation_8 : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hAddEqValuation_8, Valuation.map_neg]
  have h01Impl : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have heightLeFinrank : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact h01Impl.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with hAEqAdd
  have hA0Impl : A ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  have hnA : maxCoordinateValuation w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (heightLeFinrank i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, heightLeFinrank i, heightLeFinrank j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero hA0Impl hA0Impl), mul_one]
  set p := w (subringIdentity D (u 0 / u 1)) with hp
  set r := w (subringIdentity D (u 2 / u 3)) with hr
  set e := w (subringIdentity D (u 1 / u 3)) with he
  have hl : ∀ i j, subringIdentity D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => subringIdentityEqSub_8 D (hNeInProof i) (hNeInProof j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = subringIdentity D (u 0 / u 1) + subringIdentity D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have hallImpl : ∀ i j, w (subringIdentity D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : pairedWronskianRatio D w u = p ^ 7 := by
    unfold pairedWronskianRatio; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have hMaxEqBy_22 : maxWronskianRatio D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (hallImpl _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 hMaxEqBy_22
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : maxWronskianRatio D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact hMaxEqBy_22
  have valuationEp : e ^ 7 ≤ maxWronskianRatio D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => hR0Impl ?_
    rw [hR, hnn, h]; simp
  have hscImpl : smallerPairValuationRatio w u = 1 := by
    unfold smallerPairValuationRatio
    rw [hnA, heightLeFinrank 0, heightLeFinrank 1, heightLeFinrank 2, ← hAEqAdd]
    simp only [max_self, min_self]
    exact div_self hA0Impl
  set X := w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : maxNonnegative D w δ u = X ^ 7 := maxNonnegativeEqPow_3 D w δ u hNeInProof hN heightLeFinrank hnA
  have hPowEqOneLePow_3 : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8 ≤ dEqAdd D w δ u := by
      rw [hZImpl]; unfold maxNonnegative_2; exact le_max_of_le_right (le_max_left _ _)
    rw [hscImpl, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < maxWronskianRatio D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) valuationEp) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc maxWronskianRatio D w u ^ 6 * (X ^ 8) ^ 7 = maxWronskianRatio D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (maxWronskianRatio D w u * p ^ 7) ^ 7 := hz
        _ = maxWronskianRatio D w u ^ 6 * (maxWronskianRatio D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ maxWronskianRatio D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = maxWronskianRatio D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have hHnn_3 : ∀ i, w (u i) = w (u 3) := heightLeFinrank
  have polynomialPadicAlgCl_2 := gamEqSubringIdentity_4 D w δ q u hu hδ hq hHnn_3 hN.2.2 hrp hpe hp0 hPowEqOneLePow_3
  have hnuImpl : isUnitIffEval w u (gam_3 D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [powIdentity_942 w u _ hNeInProof heightLeFinrank, polynomialPadicAlgCl_2]
  rw [hnuImpl, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem equivSumComp_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_7 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem unfoldEqInProof_45 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [unfoldLeAntisymmEq_7]; rfl

theorem unfoldLeAntisymmEq_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [unfoldEqInProof_45]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [unfoldEqInProof_45] using this

theorem maxNonnegativeSubringIdentity (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : CondSuccCondition D w u) (h13 : w (u 1) = w (u 3)) (hR : dEqAdd D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) :
    False := by
  have hSubMembership := hS K F D u hu w δ q h2 hδ hq
  have hR0Impl : dEqAdd D w δ u ≠ 0 := hSubMembership.1
  have hZImpl : dEqAdd D w δ u = maxNonnegative_2 D w δ u := hSubMembership.2.2 hnn
  by_cases hrp : w (subringIdentity D (u 2 / u 3)) ≤ w (subringIdentity D (u 0 / u 1))
  · have hreImpl := gamBound_7 D w δ q u hu hδ hq hN h13 hrp hZImpl hR hR0Impl
    have hlowImpl := hL (Equiv.refl _) (gam_3 D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at hlowImpl
    exact absurd hreImpl (not_le.2 hlowImpl)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have algebraMapInProof_146 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have hEqInProof_48 : σ 3 = 1 := by decide
    have hv0Impl : (u ∘ σ) 0 = u 2 := by simp [algebraMapInProof_146]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have hv2Impl : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have hOneIdentity_14 : (u ∘ σ) 3 = u 1 := by simp [hEqInProof_48]
    have hvs : SubMatrixRelEqCases D (u ∘ σ) := equivSumComp_5 hu σ
    have hCNeAdd := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have hValueEqZero_16 : dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := hSubMembership.2.1 σ
    have hEquivIdentity_6 : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := unfoldLeAntisymmEq_58 D w u σ
    have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio; rw [unfoldEqInProof_45, unfoldEqInProof_45, algebraMapInProof_146, hσ1, hσ2, hEqInProof_48]
      exact max_comm _ _
    have hAddEqValuation_8 : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [hAddEqValuation_8, Valuation.map_neg]
    have aevalInProof_81 : CondSuccCondition D w (u ∘ σ) := by
      refine ⟨by rw [hEquivIdentity_6, hNonnegativeEqUnfold_2]; exact hnn, ?_, ?_⟩
      · rw [hv0Impl, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [hv0Impl, hv1, hOneIdentity_14, hbw]; exact hN.2.1
    have hSwapEqBy_2 : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, hOneIdentity_14]; exact h13.symm
    have hSubringIdentityEqBy_21 : w (subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [hv0Impl, hv1, hv2Impl, hOneIdentity_14]; exact (not_le.1 hrp).le
    have hreImpl := gamBound_7 D w δ q (u ∘ σ) hvs hδ hq aevalInProof_81 hSwapEqBy_2 hSubringIdentityEqBy_21
      (hCNeAdd.2.2 (by rw [hEquivIdentity_6, hNonnegativeEqUnfold_2]; exact hnn)) (by rw [hValueEqZero_16, hR, hEquivIdentity_6, hNonnegativeEqUnfold_2]) (hValueEqZero_16 ▸ hR0Impl)
    have hlowImpl := hL σ (gam_3 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨aevalInProof_81, rfl⟩)
    rw [hValueEqZero_16] at hreImpl
    exact absurd hreImpl (not_le.2 hlowImpl)

theorem subringIdentityIdentity_182 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_181 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    jjImpl D δ g h = (δ g / g * subringIdentity D h - δ h / h * subringIdentity D g) / 2 := by
  unfold jjImpl symbol subringIdentity
  field_simp

theorem valueEqZero_1309 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem mulOneOneMulLe_12 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem powBoundLeMax {F : Type} [Field F] {w : Valuation F Γ} (ofMulPow_2 : (2 : F) ≠ 0)
    {e1 e2 oneMemPow powBoundInProof : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * oneMemPow + e2 * powBoundInProof) / 2) ≤ max (w oneMemPow) (w powBoundInProof) := by
  have hw2Impl : 0 < w 2 := (Valuation.pos_iff w).2 ofMulPow_2
  rw [map_div₀, div_le_iff₀ hw2Impl]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem subLeMax_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (ofMulPow_2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ (-x) (-y) - jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
  have e : jjImpl D δ (-x) (-y) - jjImpl D δ x y =
      ((δ (-y) + δ y) / y * subringIdentity D x + (-(δ (-x) + δ x) / x) * subringIdentity D y) / 2 := by
    rw [subringIdentityIdentity_222 D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), subringIdentityIdentity_222 D δ hx hy,
      subringIdentityIdentity_181, subringIdentityIdentity_181]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, valueEqZero_1309 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine powBoundLeMax ofMulPow_2 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem addLeMax_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (ofMulPow_2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (jjImpl D δ (1 / A) (B / A) + jjImpl D δ A B) ≤ max (w (subringIdentity D (B / A))) (w (subringIdentity D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : jjImpl D δ (1 / A) (B / A) + jjImpl D δ A B =
      ((A * δ (1 / A) + δ A / A) * subringIdentity D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * subringIdentity D A) / 2 := by
    rw [subringIdentityIdentity_222 D δ (one_div_ne_zero hA) hBA, subringIdentityIdentity_222 D δ hA hB,
      subringIdentityIdentity_182 D one_ne_zero hA, subringIdentityIdentity_182 D hB hA]
    have h1 : subringIdentity D (1 : F) = 0 := by unfold subringIdentity; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have hwA : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine powBoundLeMax ofMulPow_2 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel hwA.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (mulOneOneMulLe_12 hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ hwA.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem maxBound_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : BoundMaxOfFnData w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (natDegreeIdentity D δ q g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) ^ 2 := by
  set m := max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
  have hj : w (jjImpl D δ g h) ≤ m := le_max_left _ _
  have hg' : w (subringIdentity D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (subringIdentity D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq1Impl : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (hq1Impl g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (hq1Impl h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem powLeEquiv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hNeInProof : ∀ i, v i ≠ 0) (ofMulPow_2 : (2 : F) ≠ 0)
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (a s X : Γ) (ha : 0 < a) (h2aImpl : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (hnnInProof_3 : (s * (w (v 0) * a * w (subringIdentity D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hPowBound_103 : (s * (w (v 1) * a * w (subringIdentity D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (subringIdentity D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (subringIdentity D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (subringIdentity D (v 2 / v 3)) < w (subringIdentity D (v 0 / v 1))) :
    X ^ 7 ≤ isUnitIffEval w v (v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      subringIdentity D (v 1 / v 3) * gam D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (hNeInProof 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (hNeInProof 1)
  have hOneIdentity_14 : v 3 ≠ 0 := hNeInProof 3
  set x0 := w (v 0) with swapApplyDef_2
  set x1 := w (v 1) with hDepIdentity_7
  set mvPolynomialBound_5 := w (subringIdentity D (v 1 / v 3)) with subringIdentity_66
  set hAddNeOff := w (subringIdentity D (v 0 / v 1)) with subringIdentity_68
  set submoduleInProof_700 := w (subringIdentity D (v 0 / v 3)) with subringIdentity_67
  set mvPolynomialInProof_56 := w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) with hAddIdentity_130
  set hMulIdentity_33 := x1 * a * mvPolynomialBound_5 ^ 7 / a ^ 2 with hnnInProof_7
  set hMulEqBy_41 := x0 * x1 * hAddNeOff ^ 7 / a ^ 2 with hnnInProof_6
  have hPosOfMulPosRightIdentity : 0 < hMulIdentity_33 * hMulEqBy_41 := lt_of_lt_of_le hX hP
  have hSubringIdentityEqLeMaxOfLeRight_2 : 0 < mvPolynomialBound_5 := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul hPosOfMulPosRightIdentity.ne') ?_
    rw [hnnInProof_7, h]; simp
  have hPrimrecSuccIdentity_11 : 0 < hAddNeOff := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul hPosOfMulPosRightIdentity.ne') ?_
    rw [hnnInProof_6, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (mvPolynomialBound_5 * hAddNeOff / a) ^ 7 = hMulIdentity_33 * hMulEqBy_41 := by
    rw [hcd, hnnInProof_7, hnnInProof_6]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < mvPolynomialBound_5 * hAddNeOff / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have hPowEqOneLeRpow : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have hSumUnivSixIdentity : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set scaledMinorValuationRatio := subringIdentity D (v 1 / v 3) * subringIdentity D (v 0 / v 1) / v 2 with hMulEqBy_105
  have hmn : w scaledMinorValuationRatio = mvPolynomialBound_5 * hAddNeOff / a := by
    rw [hMulEqBy_105, map_div₀, map_mul, h2aImpl]
  have hE : v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + subringIdentity D (v 1 / v 3) * gam D v / v 2 =
      scaledMinorValuationRatio + (subringIdentity D (v 1 / v 3) * subringIdentity D (v 2 / v 3) / v 2 +
        v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [hMulEqBy_105]; unfold gam; ring
  have hr1 : w (subringIdentity D (v 1 / v 3) * subringIdentity D (v 2 / v 3) / v 2) < w scaledMinorValuationRatio := by
    rw [hmn, map_div₀, map_mul, h2aImpl]
    set hSubringIdentityEqBy := w (subringIdentity D (v 2 / v 3))
    show mvPolynomialBound_5 * hSubringIdentityEqBy / a < mvPolynomialBound_5 * hAddNeOff / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 hSubringIdentityEqLeMaxOfLeRight_2) (inv_pos.2 ha)
  have permInProof_12 : prodMemF D δ q (v ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold prodMemF
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max mvPolynomialInProof_56 (max mvPolynomialBound_5 submoduleInProof_700) := by
    have e := subLeMax_32 D hδ ofMulPow_2 (div_ne_zero (hNeInProof 1) hOneIdentity_14) (div_ne_zero (hNeInProof 0) hOneIdentity_14)
    rw [show jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      jjImpl D δ (v 1 / v 3) (v 0 / v 3)) + jjImpl D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have coneInProof_47 : w (prodMemF D δ q (v ∘ Equiv.swap 0 2)) ≤ max mvPolynomialInProof_56 (max mvPolynomialBound_5 submoduleInProof_700) ^ 2 := by
    rw [permInProof_12]
    refine le_trans (maxBound_113 D hq (neg_ne_zero.2 (div_ne_zero (hNeInProof 1) hOneIdentity_14))
      (neg_ne_zero.2 (div_ne_zero (hNeInProof 0) hOneIdentity_14))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [subringIdentityIdentity_181, subringIdentityIdentity_181]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have htermImpl : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w scaledMinorValuationRatio := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max mvPolynomialInProof_56 (max mvPolynomialBound_5 submoduleInProof_700) ^ 2 / a ^ 2 < w scaledMinorValuationRatio := by
    rcases max_choice mvPolynomialInProof_56 (max mvPolynomialBound_5 submoduleInProof_700) with hm | hm <;> rw [hm]
    · refine htermImpl _ (lt_of_le_of_lt ?_ hSumUnivSixIdentity)
      have e : c * (x0 * mvPolynomialInProof_56 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * mvPolynomialInProof_56 ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice mvPolynomialBound_5 submoduleInProof_700 with hm' | hm' <;> rw [hm'] <;>
        refine htermImpl _ (lt_of_le_of_lt ?_ hSumUnivSixIdentity)
      · have e : c * (x0 * mvPolynomialBound_5 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * hMulIdentity_33) ^ 2 := by
          rw [hcd, hnnInProof_7]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ hPowBound_103)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * submoduleInProof_700 ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * submoduleInProof_700 ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ hnnInProof_3)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hPowEqOneLeRpow le_rfl) 2
  have hr2Impl : w (v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w scaledMinorValuationRatio := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, h2aImpl, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl coneInProof_47
  have hw : w (v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + subringIdentity D (v 1 / v 3) * gam D v / v 2) =
      w scaledMinorValuationRatio := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 hr2Impl)
  unfold isUnitIffEval
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    h2aImpl, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem xLeY_25 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem aIdentity_159 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : maxCoordinateValuation w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem unfoldSymbolEq_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring

theorem valueEqZero_1135 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp subringIdentity
  rw [div_self hi]
  simp

theorem unfoldSubringIdentityEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : subringIdentity D (u j / u i) = -subringIdentity D (u i / u j) := by
    rw [subringIdentityIdentity_182 D hj hi, subringIdentityIdentity_182 D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem maxBound_96 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (a : Γ) (hA : maxCoordinateValuation w u = a)
    (h2aImpl : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : subringIdentity D (u k / u 2) = subringIdentity D (u k / u 3) - subringIdentity D (u 2 / u 3) := by
    rw [subringIdentityIdentity_182 D (hNeInProof k) (hNeInProof 2), subringIdentityIdentity_182 D (hNeInProof k) (hNeInProof 3),
      subringIdentityIdentity_182 D (hNeInProof 2) (hNeInProof 3)]; ring
  have hb : w (subringIdentity D (u k / u 2)) ≤ max (w (subringIdentity D (u k / u 3))) (w (subringIdentity D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, h2aImpl, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem subringIdentityIdentity_216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * subringIdentity D (u 2 / u 3) = -((u 0 + u 1) * subringIdentity D (u 1 / u 3)) - u 0 * subringIdentity D (u 0 / u 1) ∧
    u 2 * subringIdentity D (u 2 / u 3) = -((u 0 + u 1) * subringIdentity D (u 0 / u 3)) + u 1 * subringIdentity D (u 0 / u 1) := by
  have hl : ∀ i, u i * subringIdentity D (u i) = D (u i) := fun i => by unfold subringIdentity; field_simp [hNeInProof i]
  have hD : u 0 * subringIdentity D (u 0) + u 1 * subringIdentity D (u 1) + u 2 * subringIdentity D (u 2) + u 3 * subringIdentity D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [subringIdentityIdentity_182 D (hNeInProof 2) (hNeInProof 3), subringIdentityIdentity_182 D (hNeInProof 1) (hNeInProof 3),
    subringIdentityIdentity_182 D (hNeInProof 0) (hNeInProof 1), subringIdentityIdentity_182 D (hNeInProof 0) (hNeInProof 3)]
  constructor <;> linear_combination hD - subringIdentity D (u 3) * hsum

theorem powPosLeMaxIffLe {a s E N invPosCastPosLt hNonnegativeEqLeMaxRight xiImpl xj hnnInProof_5 hAddNeOff hSubringIdentityEqBy : Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : xiImpl = s * a) (hxj : xj ≤ xiImpl)
    (h : a * hSubringIdentityEqBy ≤ max (xiImpl * hnnInProof_5) (xj * hAddNeOff)) (hpi : xiImpl * a * hnnInProof_5 ^ 7 / a ^ 2 ≤ E)
    (hPowBound_94 : invPosCastPosLt = xiImpl * xj * hAddNeOff ^ 7 / a ^ 2) (hPowBound_93 : hNonnegativeEqLeMaxRight = hSubringIdentityEqBy ^ 7) (hN : N = max invPosCastPosLt hNonnegativeEqLeMaxRight)
    (hsN : s ^ 2 * E ≤ N) : hNonnegativeEqLeMaxRight ≤ invPosCastPosLt := by
  have hPowEqPowSucc_2 : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have hNLeP : N = hNonnegativeEqLeMaxRight := by rw [hN]; exact max_eq_right hc.le
    have e : (xiImpl * hnnInProof_5) ^ 7 = a ^ 7 * (s ^ 6 * (xiImpl * a * hnnInProof_5 ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * hNonnegativeEqLeMaxRight ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [hPowBound_93, ← mul_pow]
      calc (a * hSubringIdentityEqBy) ^ 7 ≤ (xiImpl * hnnInProof_5) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (xiImpl * a * hnnInProof_5 ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have h8Impl := (mul_le_mul_iff_of_pos_left hPowEqPowSucc_2).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq hNLeP)).trans h8Impl) (not_le.2 hlt)
  · have hia : xiImpl ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * hNonnegativeEqLeMaxRight ≤ a ^ 7 * invPosCastPosLt := by
      rw [hPowBound_93, ← mul_pow]
      calc (a * hSubringIdentityEqBy) ^ 7 ≤ (xj * hAddNeOff) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * hAddNeOff ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (xiImpl * (xj * hAddNeOff ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * invPosCastPosLt := by rw [hPowBound_94]; field_simp
    exact (mul_le_mul_iff_of_pos_left hPowEqPowSucc_2).1 h7

theorem addStrictBound_17 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (hMLtA : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (h01Impl : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have h10Impl : w (u 1 + u 0) = M := by rw [add_comm]; exact h01Impl
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨hAddSubgroupBound, memComplSingletonIff⟩ := m 0 2 (lt_of_le_of_lt h0 hMLtA) h2
  obtain ⟨hAddNeZero_2, hPowBound_74⟩ := m 0 3 (lt_of_le_of_lt h0 hMLtA) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 hMLtA) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 hMLtA) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem charZeroCharZeroOfInjectiveAlgebra_41 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) (hV : max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u)
    (hbe : w (u 0 + u 1) = smallerPairValuationRatio w u * maxCoordinateValuation w u) (hscImpl : smallerPairValuationRatio w u < 1) (hR : dEqAdd D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hNeInProof := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (hNeInProof i)
  obtain ⟨a, sumBound⟩ : ∃ a, maxCoordinateValuation w u = a := ⟨_, rfl⟩
  rw [sumBound] at hV hbe
  have hLtOfLeOfLtIdentity_12 : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have hLtOfLeOfLtIdentity_8 : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    sumBound ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have hnnInProof_2 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have hAddEqValuation_3 : w (u 2 + u 3) < a := hnnInProof_2 ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans sumBound
  have hc4Impl : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases hc4Impl k with rfl | rfl | rfl | rfl
    · exact absurd hk' hLtOfLeOfLtIdentity_12.ne
    · exact absurd hk' hLtOfLeOfLtIdentity_8.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨h2aImpl, h3a⟩ := h23
  have ha : 0 < a := h2aImpl ▸ hpos 2
  have hsa : smallerPairValuationRatio w u * a = max (w (u 0)) (w (u 1)) := by
    unfold smallerPairValuationRatio
    rw [sumBound, div_mul_cancel₀ _ ha.ne', h2aImpl, h3a, max_self]
    exact min_eq_left hV.le
  set s := smallerPairValuationRatio w u with hsdImpl
  have hMulEqLeMaxLeft : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have hMulEqLeMaxRight : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have hMLtA : s * a < a := mul_lt_of_lt_one_left ha hscImpl
  have hSubMembership := hS K F D u hu w δ q h2 hδ hq
  have hZImpl : dEqAdd D w δ u = maxNonnegative_2 D w δ u := hSubMembership.2.2 hnn
  set E := maxWronskianRatio D w u with detFinThree_13
  set N := pairedWronskianRatio D w u with hNdImpl
  set X := E * N with hDerivativeIdentity_3
  have hXPos : 0 < X := zero_lt_iff.2 fun h => hSubMembership.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have ht1Impl : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ dEqAdd D w δ u := by
      rw [hZImpl]; unfold maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, sumBound]
      field_simp
    rw [e, hR] at h1
    exact xLeY_25 h1
  have hjs : maxNonnegative D w δ u ^ 2 ≤ X := by
    have h1 : maxNonnegative D w δ u ^ 14 ≤ dEqAdd D w δ u := by
      rw [hZImpl]; unfold maxNonnegative_2; exact le_max_of_le_right (le_max_right _ _)
    rw [show maxNonnegative D w δ u ^ 14 = (maxNonnegative D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact xLeY_25 h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, sumBound]
  have hHnn : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hMaxEqBy_40 : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set MatrixMvPolynomialCondition_3 := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have aIdentity_3 : pp D w u 0 1 ≤ MatrixMvPolynomialCondition_3 := le_max_of_le_left (le_max_left _ _)
    have hAddEqValuation_4 : pp D w u 2 3 ≤ MatrixMvPolynomialCondition_3 := le_max_of_le_left (le_max_right _ _)
    have hLeMaxOfLeRightIdentity : pp D w u 0 3 ≤ MatrixMvPolynomialCondition_3 := le_max_of_le_right (le_max_left _ _)
    have hAddEqValuation_5 : pp D w u 1 3 ≤ MatrixMvPolynomialCondition_3 := le_max_of_le_right (le_max_right _ _)
    have hByIdentity_129 : pp D w u 0 2 ≤ MatrixMvPolynomialCondition_3 :=
      (maxBound_96 D w u hNeInProof a sumBound h2aImpl h3a 0 (hle 0)).trans (max_le hLeMaxOfLeRightIdentity hAddEqValuation_4)
    have hAddEqValuation_2 : pp D w u 1 2 ≤ MatrixMvPolynomialCondition_3 :=
      (maxBound_96 D w u hNeInProof a sumBound h2aImpl h3a 1 (hle 1)).trans (max_le hAddEqValuation_5 hAddEqValuation_4)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      unfoldSubringIdentityEq_5 D w u i j (hNeInProof i) (hNeInProof j)
    have hself : ∀ i, pp D w u i i ≤ MatrixMvPolynomialCondition_3 := fun i =>
      (valueEqZero_1135 D w u i (hNeInProof i)).le.trans zero_le
    have hAlgebraMapMembership : E ≤ MatrixMvPolynomialCondition_3 := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ MatrixMvPolynomialCondition_3
      rcases hc4Impl i with rfl | rfl | rfl | rfl <;> rcases hc4Impl j with rfl | rfl | rfl | rfl <;>
        first
          | exact hself _
          | exact aIdentity_3
          | exact hAddEqValuation_4
          | exact hLeMaxOfLeRightIdentity
          | exact hAddEqValuation_5
          | exact hByIdentity_129
          | exact hAddEqValuation_2
          | exact (hsy _ _).trans_le aIdentity_3
          | exact (hsy _ _).trans_le hAddEqValuation_4
          | exact (hsy _ _).trans_le hLeMaxOfLeRightIdentity
          | exact (hsy _ _).trans_le hAddEqValuation_5
          | exact (hsy _ _).trans_le hByIdentity_129
          | exact (hsy _ _).trans_le hAddEqValuation_2
    exact (le_max_iff.1 hAlgebraMapMembership).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact ht1Impl
  have hidImpl := subringIdentityIdentity_216 D u hNeInProof hsum
  have hSwapApplyDef : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have hPowBound_93 : pp D w u 2 3 = w (subringIdentity D (u 2 / u 3)) ^ 7 := by
      rw [hpp, h2aImpl, h3a]; field_simp
    have hMapDivIdentity_3 : w (u 2 * subringIdentity D (u 2 / u 3)) = a * w (subringIdentity D (u 2 / u 3)) := by rw [map_mul, h2aImpl]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine powPosLeMaxIffLe ha hs0 hscImpl hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (hHnn 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) hPowBound_93 rfl hsN
      rw [← hMapDivIdentity_3, hidImpl.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine powPosLeMaxIffLe ha hs0 hscImpl hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (hHnn 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) hPowBound_93 rfl hsN
      rw [← hMapDivIdentity_3, hidImpl.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have hNeq : N = pp D w u 0 1 := max_eq_left hSwapApplyDef
  have hByIdentity_696 : 0 < pp D w u 0 1 := by
    rw [← hNeq]; exact zero_lt_iff.2 fun h => hXPos.ne' (by rw [hDerivativeIdentity_3, h, mul_zero])
  have hSubringIdentityEqBy_24 : w (subringIdentity D (u 2 / u 3)) < w (subringIdentity D (u 0 / u 1)) := by
    have hPowBound_93 : pp D w u 2 3 = w (subringIdentity D (u 2 / u 3)) ^ 7 := by rw [hpp, h2aImpl, h3a]; field_simp
    have hPrimrecSuccIdentity_11 : 0 < w (subringIdentity D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => hByIdentity_696.ne' (by rw [hpp, h]; simp)
    have hAddIdentity_157 : pp D w u 0 1 ≤ s ^ 2 * w (subringIdentity D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (subringIdentity D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 hMulEqLeMaxLeft) ((div_le_iff₀ ha).2 hMulEqLeMaxRight)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← hPowBound_93]
    exact lt_of_le_of_lt (hSwapApplyDef.trans hAddIdentity_157)
      (mul_lt_of_lt_one_left (pow_pos hPrimrecSuccIdentity_11 7) (pow_lt_one₀ zero_le hscImpl (by norm_num)))
  have hJImpl := addLeMax_25 D hδ ofMulPow_2 (div_ne_zero (hNeInProof 1) (hNeInProof 3)) (div_ne_zero (hNeInProof 0) (hNeInProof 3))
  rw [one_div_div, div_div_div_cancel_right₀ (hNeInProof 3)] at hJImpl
  have hMvPolynomialLeMax : w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3)))) := by
    rw [show jjImpl D δ (u 1 / u 3) (u 0 / u 3) = (jjImpl D δ (u 3 / u 1) (u 0 / u 1) +
      jjImpl D δ (u 1 / u 3) (u 0 / u 3)) - jjImpl D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right hJImpl) (le_max_left _ _))
  have hArithmeticEqProd : maxNonnegative D w δ u = w (u 0) * w (u 1) * w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold maxNonnegative
    rw [if_neg hN, if_neg (by rw [sumBound]; exact hLtOfLeOfLtIdentity_12.ne)]
    unfold matrixIdentityEqToP existsFrameFlat
    have hnA : maxCoordinateValuation w ![u 2, u 3, u 0, u 1] = a := aIdentity_159 w _ a
      (fun i => by rcases hc4Impl i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [h2aImpl])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, h2aImpl, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3)))) with hm | hm <;> rw [hm] at hMvPolynomialLeMax
    · exact (pow_le_pow_left₀ zero_le ((mono _ hMvPolynomialLeMax).trans_eq hArithmeticEqProd.symm) 2).trans hjs
    · rcases max_choice (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at hMvPolynomialLeMax
      · refine (pow_le_pow_left₀ zero_le ((mono _ hMvPolynomialLeMax).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← hNeq, pow_two, hDerivativeIdentity_3]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ hMvPolynomialLeMax).trans ?_) 2).trans ht1Impl
        have e : w (u 0) * w (u 1) * w (subringIdentity D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 hMulEqLeMaxLeft) (hHnn 1 3)
  have hArithmeticEqSubringIdentity_2 : pp D w u 0 3 = w (u 0) * a * w (subringIdentity D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have hArithmeticEqSubringIdentity : pp D w u 1 3 = w (u 1) * a * w (subringIdentity D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have hnnInProof_3 : (s * (w (u 0) * a * w (subringIdentity D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← hArithmeticEqSubringIdentity_2]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (hHnn 0 3)) 2).trans ht1Impl
  have hPowBound_103 : (s * (w (u 1) * a * w (subringIdentity D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← hArithmeticEqSubringIdentity]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (hHnn 1 3)) 2).trans ht1Impl
  have hNo : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro σ i hLogBound
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact addStrictBound_17 w u (s * a) a hMulEqLeMaxLeft hMulEqLeMaxRight hMLtA h2aImpl h3a hbe (hnnInProof_2.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨hLogBound.2.1, hLogBound.2.2⟩
  rcases le_max_iff.1 hMaxEqBy_40 with hMap_3 | hMap_3
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with hValuationPolynomial
    have hv0Impl : v 0 = u 1 := by simp [hValuationPolynomial]
    have hv1 : v 1 = u 0 := by simp [hValuationPolynomial]
    have hv2Impl : v 2 = u 2 := by simp [hValuationPolynomial, Equiv.swap_apply_of_ne_of_ne]
    have hOneIdentity_14 : v 3 = u 3 := by simp [hValuationPolynomial, Equiv.swap_apply_of_ne_of_ne]
    have hSubringIdentityIdentity_25 : w (subringIdentity D (u 1 / u 0)) = w (subringIdentity D (u 0 / u 1)) := by
      rw [subringIdentityIdentity_182 D (hNeInProof 1) (hNeInProof 0), subringIdentityIdentity_182 D (hNeInProof 0) (hNeInProof 1),
        ← Valuation.map_neg, neg_sub]
    have hPv : X ≤ (w (u 0) * a * w (subringIdentity D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (subringIdentity D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← hArithmeticEqSubringIdentity_2, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← hNeq, hDerivativeIdentity_3]
      exact mul_le_mul' hMap_3 le_rfl
    have hnuImpl := powLeEquiv D w δ q v (fun i => hNeInProof _) ofMulPow_2 hδ hq a s X ha
      (by rw [hv2Impl]; exact h2aImpl) (by rw [hOneIdentity_14]; exact h3a) (by rw [hv0Impl]; exact hMulEqLeMaxRight)
      (by rw [hv1]; exact hMulEqLeMaxLeft) hscImpl hXPos
      (by rw [hv0Impl, hv1, hOneIdentity_14, unfoldSymbolEq_19 D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [hv0Impl, hOneIdentity_14]; exact hPowBound_103) (by rw [hv1, hOneIdentity_14]; exact hnnInProof_3)
      (by rw [hv0Impl, hv1, hOneIdentity_14, hSubringIdentityIdentity_25]; exact hPv) (by rw [hv0Impl, hv1, hv2Impl, hOneIdentity_14, hSubringIdentityIdentity_25]; exact hSubringIdentityEqBy_24)
    have hnA : maxCoordinateValuation w v = a := aIdentity_159 w v a (fun i => hle _) 2 (by rw [hv2Impl]; exact h2aImpl)
    have hIs : GamEquivCondition D w δ q v (v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        subringIdentity D (v 1 / v 3) * gam D v / v 2) :=
      Or.inr ⟨fun i => hNo _ i, Or.inr ⟨by rw [hnA, hv0Impl]; exact hLtOfLeOfLtIdentity_8, by rw [hnA, hv2Impl]; exact h2aImpl,
        by rw [hnA, hOneIdentity_14]; exact h3a, rfl⟩⟩
    have hlowImpl := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at hlowImpl
    exact absurd (lt_of_le_of_lt hnuImpl hlowImpl) (lt_irrefl _)
  ·
    have hAsIdealIff : X ≤ (w (u 1) * a * w (subringIdentity D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (subringIdentity D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← hArithmeticEqSubringIdentity, ← hpp 0 1, ← hNeq, hDerivativeIdentity_3]
      exact mul_le_mul' hMap_3 le_rfl
    have hnuImpl := powLeEquiv D w δ q u hNeInProof ofMulPow_2 hδ hq a s X ha h2aImpl h3a hMulEqLeMaxLeft hMulEqLeMaxRight hscImpl hXPos hK hnnInProof_3
      hPowBound_103 hAsIdealIff hSubringIdentityEqBy_24
    have hIs : GamEquivCondition D w δ q u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        subringIdentity D (u 1 / u 3) * gam D u / u 2) :=
      Or.inr ⟨fun i => hNo 1 i, Or.inr ⟨by rw [sumBound]; exact hLtOfLeOfLtIdentity_12, by rw [sumBound]; exact h2aImpl,
        by rw [sumBound]; exact h3a, rfl⟩⟩
    have hlowImpl : isUnitIffEval w u _ < dEqAdd D w δ u := hL 1 _ hIs
    rw [hR] at hlowImpl
    exact absurd (lt_of_le_of_lt hnuImpl hlowImpl) (lt_irrefl _)

theorem unfoldSupLeLe_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ τ) ≤ maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem leAntisymmEq_9 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := by
  refine le_antisymm (unfoldSupLeLe_2 w u τ) ?_
  have h := unfoldSupLeLe_2 w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem unfoldEqInProof_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [leAntisymmEq_9 w u τ]
  rfl

theorem unfoldSupLeLe {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ τ) ≤ maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  rw [unfoldEqInProof_29 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem leAntisymmEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ τ) = maxWronskianRatio D w u := by
  refine le_antisymm (unfoldSupLeLe D w u τ) ?_
  have h := unfoldSupLeLe D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem injectiveEquiv_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : SubMatrixRelEqCases D u) : SubMatrixRelEqCases D (u ∘ τ) := by
  obtain ⟨heq, hNeInProof, hoff, algebraMapInProof_147⟩ := hu
  refine ⟨?_, fun i => hNeInProof _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := algebraMapInProof_147
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem submoduleCondition_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : dEqAdd D w δ (u ∘ τ) = dEqAdd D w δ u) (hL : SubmoduleCondition D w δ q u) : SubmoduleCondition D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem permEquiv (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) (hV : max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u)
    (hbe : w (u 0 + u 1) = smallerPairValuationRatio w u * maxCoordinateValuation w u) (hscImpl : smallerPairValuationRatio w u < 1) (hR : dEqAdd D w δ u = (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, e3Impl⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have c3Impl : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, e3Impl]
  have hu' := injectiveEquiv_2 D u τ hu
  have hCardLeR : dEqAdd D w δ (u ∘ τ) = dEqAdd D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := leAntisymmEq_9 w u τ
  have hep := leAntisymmEq_6 D w u τ
  have hnn' : pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w u := by
    unfold pairedWronskianRatio
    rw [unfoldEqInProof_29, unfoldEqInProof_29, e0, e1, e2, e3Impl, max_comm]
  have hScIdentity_6 : smallerPairValuationRatio w (u ∘ τ) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [hnA, c0, c1, c2, c3Impl, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine charZeroCharZeroOfInjectiveAlgebra_41 hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (submoduleCondition_55 D w δ q u τ hCardLeR hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, hScIdentity_6, hnA, ← hb]; exact hbe) (by rw [hScIdentity_6]; exact hscImpl)
    (by rw [hCardLeR, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold CondSuccCondition at hN' ⊢
  rw [c0, c1, c3Impl, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem subringIdentityEqSub_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = D x / x - D y / y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem addLeMax_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (jjImpl D δ (-1 / V) (c * (-1 / V)) + jjImpl D δ V c) ≤ max (w (subringIdentity D V)) (w (subringIdentity D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have hDU : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have hd0Impl : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have hCardEqMulLeMul_5 : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, hd0Impl, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) hd1Impl
  have key : 2 * (jjImpl D δ (-1 / V) (c * (-1 / V)) + jjImpl D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [jjImpl, symbol, Derivation.leibniz, smul_eq_mul, hDU]
    field_simp
    ring
  have hwUImpl : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, hwUImpl, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le hCardEqMulLeMul_5 h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have hSubringIdentityEqLeMaxOfLeRight : w (D (-1 / V) / (-1 / V)) = w (subringIdentity D V) := by
    rw [hDU, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have hmainImpl : w 2 * w (jjImpl D δ (-1 / V) (c * (-1 / V)) + jjImpl D δ V c) ≤
      w 2 * max (w (subringIdentity D V)) (w (subringIdentity D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, hSubringIdentityEqLeMaxOfLeRight]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd hmainImpl (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem subringIdentityIdentity_77 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hNeInProof : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * natDegreeIdentity D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * subringIdentity D (-u 3 / u 1) * (subringIdentity D ((u 2 + u 3) / u 1) - subringIdentity D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * subringIdentity D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * jjImpl D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            subringIdentity D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * subringIdentity D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * subringIdentity D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have hn0Impl := hNeInProof 0
  have hn1 := hNeInProof 1
  have hn2 := hNeInProof 2
  have hn3 := hNeInProof 3
  have hAddNeNegZero : u 1 + u 2 + u 3 ≠ 0 := fun h => hn0Impl (by rw [h0, h, neg_zero])
  unfold natDegreeIdentity
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem powStrictBound_40 (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h : (e * n) ^ 7 < ((G / c) ^ 7 * e ^ 2 / (a / c) ^ 5) ^ 7) :
    n * (a ^ 5 * c ^ 2) < G ^ 7 * e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1 : e * n < (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2 : (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 * (a ^ 5 * c ^ 2) = e * (G ^ 7 * e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4

theorem haNe_2 (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (hPolynomialEqZero_2 : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have coefficientNormInProof_5 : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hPolynomialEqZero_2.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' coefficientNormInProof_5 le_rfl
  exact lt_irrefl _ this

theorem haNe_3 (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (hPolynomialEqZero_2 : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have coefficientNormInProof_5 : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hPolynomialEqZero_2.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' coefficientNormInProof_5 le_rfl
  exact lt_irrefl _ this

theorem mulStrictBound_32 (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e = a / c * X ^ 7) : Y * a < G * X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (Y * a) ^ 7 := by field_simp
  have h1 : a / c * X ^ 7 ≤ X ^ 7 := by
    calc a / c * X ^ 7 ≤ 1 * X ^ 7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X ^ 7 := one_mul _
  have : (Y * a) ^ 7 < (G * X) ^ 7 := calc
    (Y * a) ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * X ^ 7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G * X) ^ 7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this

theorem powStrictBound_54 (a c G X J0Impl e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (hPolynomialEqZero_2 : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * J0Impl / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * J0Impl ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * J0Impl / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * J0Impl ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * J0Impl ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra hJImpl
  push Not at hJImpl
  have e3Impl : (G * J0Impl ^ 2) ^ 4 = G ^ 3 * (G * J0Impl ^ 8) := by field_simp
  have e4 : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := e4.symm
      _ ≤ (G * J0Impl ^ 2) ^ 4 := pow_le_pow_left₀ zero_le hJImpl 4
      _ = G ^ 3 * (G * J0Impl ^ 8) := e3Impl
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hPolynomialEqZero_2 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem powStrictBound_80 (a G X Y LamAlgebraicNumbersCondition : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (hPolynomialEqZero_2 : G < a)
    (hLamIdentity : Y * a < G * X) (hJImpl : G * LamAlgebraicNumbersCondition ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * LamAlgebraicNumbersCondition ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have mulBoundInProof_3 : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * LamAlgebraicNumbersCondition ^ 2 = G / a ^ 2 * (G * LamAlgebraicNumbersCondition ^ 2) := by field_simp
    rw [e1, mulBoundInProof_3]
    exact mul_lt_mul_of_pos_left hJImpl hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le hLamIdentity (by rw [mul_comm X]; exact mul_le_mul' hPolynomialEqZero_2.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left hLamIdentity hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, mulBoundInProof_3]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hPolynomialEqZero_2 (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left hLamIdentity (div_pos hX ha)

theorem powIdentity_753 (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem subringIdentityLeSup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : SubmoduleCondition D w δ q u)
    (hR : dEqAdd D w δ u = ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7)
    (hnA : maxCoordinateValuation w u = w (u 3)) (hscImpl : smallerPairValuationRatio w u = w (u 1) / w (u 3))
    (hEqInProof_61 : maxWronskianRatio D w u = w (u 1) / w (u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7)
    (hEqInProof_82 : pp D w u 1 3 = w (u 1) / w (u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u) (hle3 : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (hw2Impl : w (u 2) = w (u 3)) (hnnInProof_2 : w (u 2 + u 3) = w (u 0 + u 1))
    (hPolynomialEqZero_2 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * natDegreeIdentity D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * subringIdentity D (-u 3 / u 1) * (subringIdentity D ((u 2 + u 3) / u 1) - subringIdentity D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (subringIdentity D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (subringIdentity D (u 1 / u 3)) with hAlgebraMapEqEval
  have hHnn_2 : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ maxWronskianRatio D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have hs2Impl : σ 2 = 0 := by decide
  have hEquivIdentity : σ 3 = 1 := by decide
  have algebraMapInProof_146 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hs2Impl]
  have hEqInProof_48 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, hEquivIdentity]
  have hH : gam_3 D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * natDegreeIdentity D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * subringIdentity D (-u 3 / u 1) * (subringIdentity D ((u 2 + u 3) / u 1) - subringIdentity D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [gam_3, algebraMapInProof_146, hσ1, hEqInProof_48]
  have hGamEqPow_2 : w (gam_3 D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have hEquivIdentity_9 : maxCoordinateValuation w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => hle3 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have hpvImpl : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [hEquivIdentity_9, hnA]; rfl
  have aevalInProof_81 : CondSuccCondition D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
        unfold Arithmetic.LevelSeven.pairedWronskianRatio; rw [hpvImpl, hpvImpl, hs0, hs1, hs2Impl, hEquivIdentity, max_comm]
      have hEquivIdentity_6 : pp D w u 1 3 ≤ maxWronskianRatio D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [hpvImpl, hEquivIdentity, hs1]]
        exact hHnn_2 (u ∘ σ)
      rw [hNonnegativeEqUnfold_2]
      calc pairedWronskianRatio D w u < maxWronskianRatio D w u := hnn
        _ = pp D w u 1 3 := by rw [hEqInProof_61, hEqInProof_82]
        _ ≤ _ := hEquivIdentity_6
    · rw [algebraMapInProof_146, hσ1, hnnInProof_2]; exact hPolynomialEqZero_2.trans h13
    · rw [algebraMapInProof_146, hσ1, hEqInProof_48, hnnInProof_2]; exact hPolynomialEqZero_2
  have hlowImpl := hL σ (gam_3 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨aevalInProof_81, rfl⟩)
  unfold isUnitIffEval at hlowImpl
  rw [hR, hnA, hscImpl, hEqInProof_61, Fin.prod_univ_four, algebraMapInProof_146, hσ1, hσ2, hEqInProof_48, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, hGamEqPow_2, hw0, hw2Impl,
    ← powIdentity_753 (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at hlowImpl
  exact lt_irrefl _ hlowImpl

theorem sumUnivFourRoot (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : CondSuccCondition D w u) (h13 : w (u 1) < w (u 3)) (nonnegativeInProof_9 : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u)
    (hR : dEqAdd D w δ u = ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hNeInProof := hu.ne
  have hn0Impl := hNeInProof 0
  have hn1 := hNeInProof 1
  have hn2 := hNeInProof 2
  have hn3 := hNeInProof 3
  have hMap_2 : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hAddLeArithmetic : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hAddNeOff_4 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hAddEqValuation_8 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hnnInProof_2 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [hAddEqValuation_8, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have hw2Impl : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [hnnInProof_2]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 hAddLeArithmetic
  have hPolynomialEqZero_2 : w (u 0 + u 1) < w (u 1) := hN.2.1
  have hle3 : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact hw2Impl.le
    | 3 => exact le_rfl
  have hnA : maxCoordinateValuation w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => hle3 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have hscImpl : smallerPairValuationRatio w u = w (u 1) / w (u 3) := by
    unfold smallerPairValuationRatio; rw [hnA, hw0, hw2Impl, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, subringIdentity D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => subringIdentityEqSub_4 D (hNeInProof i) (hNeInProof j)
  set X := w (subringIdentity D (u 1 / u 3)) with hAlgebraMapEqEval
  set Y := w (subringIdentity D (u 0 / u 1)) with hAlgebraMapEqAeval
  set Z := w (subringIdentity D (u 2 / u 3)) with spaceInProof_38
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = subringIdentity D (u 0 / u 1) + subringIdentity D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have subringSubtype : ∀ i j, w (subringIdentity D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (hNeInProof i)]; simp [subringIdentity]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have hDir_8 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (subringIdentity D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have hMaxEqBy_47 : maxWronskianRatio D w u ≤ max (pairedWronskianRatio D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have hPowIdentity_9 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (pairedWronskianRatio D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [hDir_8 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (subringSubtype i j) 7))
    have hNonnegativeEqLeMaxLeft : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
    have hNonnegativeEqLeMaxRight_2 : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left hNonnegativeEqLeMaxLeft
    | 1, 0 => rw [hsym]; exact le_max_of_le_left hNonnegativeEqLeMaxLeft
    | 2, 3 => exact le_max_of_le_left hNonnegativeEqLeMaxRight_2
    | 3, 2 => rw [hsym]; exact le_max_of_le_left hNonnegativeEqLeMaxRight_2
    | 0, 2 => exact hPowIdentity_9 0 2 (by rw [hw0, hw2Impl])
    | 0, 3 => exact hPowIdentity_9 0 3 (by rw [hw0])
    | 1, 2 => exact hPowIdentity_9 1 2 (by rw [hw2Impl])
    | 1, 3 => exact hPowIdentity_9 1 3 rfl
    | 2, 0 => exact hPowIdentity_9 2 0 (by rw [hw2Impl, hw0, mul_comm])
    | 2, 1 => exact hPowIdentity_9 2 1 (by rw [hw2Impl, mul_comm])
    | 3, 0 => exact hPowIdentity_9 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact hPowIdentity_9 3 1 (mul_comm _ _)
  have hValueNeZero_27 : 0 < maxWronskianRatio D w u := lt_of_le_of_lt zero_le hnn
  have hMaxEqBy_22 : maxWronskianRatio D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 hMaxEqBy_47 with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have hPowEqBy_586 : w (u 1) / w (u 3) * X ^ 7 ≤ maxWronskianRatio D w u := by
    rw [← hDir_8 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : pairedWronskianRatio D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * maxWronskianRatio D w u := by
    have h := nonnegativeInProof_9
    rw [hR, hnA, hscImpl] at h
    exact powStrictBound_40 _ _ _ _ _ ha hc hValueNeZero_27 h
  have hEquivIdentity_10 : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ pairedWronskianRatio D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have hEquivIdentity_12 : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ pairedWronskianRatio D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw2Impl, hnA]
    rw [← this]; exact le_max_right _ _
  have hEqInProof_61 : maxWronskianRatio D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at hMaxEqBy_22; exact le_antisymm hMaxEqBy_22 hPowEqBy_586
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at hMaxEqBy_22
        exact (haNe_2 _ _ _ _ _ _ ha hc hPolynomialEqZero_2 h13.le hEquivIdentity_10 hK hMaxEqBy_22).elim
      · rw [hM, hM'] at hMaxEqBy_22
        exact (haNe_3 _ _ _ _ _ _ ha hc hPolynomialEqZero_2 h13.le hEquivIdentity_12 hK hMaxEqBy_22).elim
  have hLamIdentity : Y * w (u 1) < w (u 0 + u 1) * X :=
    mulStrictBound_32 _ _ _ _ _ _ _ ha hc h13.le hEquivIdentity_10 hK hEqInProof_61
  have hClosedBallMembership : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at hEqInProof_61; simp at hEqInProof_61; exact absurd hEqInProof_61 hValueNeZero_27.ne'
  have hArithmeticIdentity_10 : dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have ht2Impl : (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * Arithmetic.LevelSeven.maxNonnegative D w δ u ^ 8 ≤ dEqAdd D w δ u := by
    rw [hArithmeticIdentity_10]; unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_right (le_max_left _ _)
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, nonnegativeMaxNonnegative, map_mul, map_div₀, map_pow, hw0, hw2Impl]
  have hJ0Impl : w (u 0 + u 1) * w (jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact powStrictBound_54 _ _ _ _ _ _ _ _ ha hc hG hClosedBallMembership hPolynomialEqZero_2 hscImpl hEqInProof_61 hjs (by rw [← hR']; exact ht2Impl)
  have hcc : w (subringIdentity D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : subringIdentity D ((u 0 + u 1) / u 3) =
        u 0 * subringIdentity D (u 0 / u 1) / (u 0 + u 1) + subringIdentity D (u 1 / u 3) := by
      rw [subringIdentityEqSub_4 D hAddLeArithmetic hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact hLamIdentity.le
  have hJ1 : w (jjImpl D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have toFunFinsupp : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have evalIdentity : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [hAddEqValuation_8]; field_simp
    have hj := addLeMax_40 D w δ hδ hMap_2 (div_ne_zero hn1 hn3) (div_ne_zero hAddLeArithmetic hn3)
    rw [← evalIdentity, ← toFunFinsupp] at hj
    calc _ = w ((jjImpl D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (jjImpl D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have hPowEqBy_667 :
      w (u 0 + u 1) * w (jjImpl D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) hJ0Impl
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right hPolynomialEqZero_2 (pow_pos hClosedBallMembership 2))
  obtain ⟨r1, r2, addBound, hboundaryEq⟩ := powStrictBound_80 _ _ _ _ _ ha hG hClosedBallMembership hPolynomialEqZero_2 hLamIdentity hPowEqBy_667
  have hwbb : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, hnnInProof_2]
  have hSubringIdentityIdentity_18 : subringIdentity D (-u 3 / u 1) = -subringIdentity D (u 1 / u 3) := by
    rw [subringIdentityEqSub_4 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have hSubringIdentityIdentity_35 : subringIdentity D ((u 2 + u 3) / u 1) = u 0 * subringIdentity D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [hAddEqValuation_8, map_neg]
    rw [subringIdentityEqSub_4 D hAddNeOff_4 hn1, hD, map_add, hom, hAddEqValuation_8]
    field_simp
    ring
  have hSubringIdentityEqAdd_2 : w (subringIdentity D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [hSubringIdentityIdentity_35, map_div₀, map_mul, hw0]
  have hAddGt : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have hq1Impl : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos hAddGt 2)]; exact hq.bound _
  have hSupportHouseLeDegree : w (-(u 0 * (u 0 + u 1) * subringIdentity D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * natDegreeIdentity D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * subringIdentity D (-u 3 / u 1) * (subringIdentity D ((u 2 + u 3) / u 1) - subringIdentity D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [subringIdentityIdentity_77 D δ q u hsum hNeInProof hAddNeOff_4]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans hSupportHouseLeDegree
    rw [hSupportHouseLeDegree]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, hwbb]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, hwbb, hSubringIdentityEqAdd_2]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hq1Impl) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ addBound
      rw [map_mul, map_pow, hSubringIdentityIdentity_18, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [hwbb]
    · rw [map_mul, map_pow, map_pow, hwbb]; exact addBound
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact hboundaryEq
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [hAddEqValuation_8]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact subringIdentityLeSup D δ q u w hL hR hnA hscImpl hEqInProof_61 (hDir_8 1 3 rfl) hnn hle3 hw0 hw2Impl hnnInProof_2 hPolynomialEqZero_2 h13
    ha hc hwH h1b

theorem offInjective_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_24 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem unfoldEqInProof_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [unfoldLeAntisymmEq_24]
  rfl

theorem unfoldLeAntisymmEq_23 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [unfoldEqInProof_30]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [unfoldEqInProof_30] using h

theorem equivPerm_56 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : CondSuccCondition D w u) (h31 : w (u 3) < w (u 1)) (nonnegativeInProof_9 : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u)
    (hR : dEqAdd D w δ u = ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, e3Impl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have hvImpl : SubMatrixRelEqCases D (u ∘ σ) := offInjective_2 hu σ
  have hValueEqZero_16 : dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := unfoldLeAntisymmEq_24 w u σ
  have hEImpl : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := unfoldLeAntisymmEq_23 D w u σ
  have hN' : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
    unfold pairedWronskianRatio
    rw [unfoldEqInProof_30, unfoldEqInProof_30, e0, e1, e2, e3Impl, max_comm]
  have hScIdentity_6 : smallerPairValuationRatio w (u ∘ σ) = smallerPairValuationRatio w u := by
    unfold smallerPairValuationRatio
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, e3Impl]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have aevalInProof_81 : CondSuccCondition D w (u ∘ σ) := by
    refine ⟨hN' ▸ hEImpl ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, e3Impl] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, e3Impl] using h31
  have basisInProof_18 : SubmoduleCondition D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [hValueEqZero_16]
    exact hL (σ * τ) E hE
  have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w (u ∘ σ) := by rw [hN', hEImpl]; exact hnn
  have hNonnegativeEqBy_6 : (maxWronskianRatio D w (u ∘ σ) * pairedWronskianRatio D w (u ∘ σ)) ^ 7 < dEqAdd D w δ (u ∘ σ) := by
    rw [hN', hEImpl, hValueEqZero_16]; exact nonnegativeInProof_9
  have hPowIdentity_62 : dEqAdd D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / maxCoordinateValuation w (u ∘ σ)) ^ 7 *
      maxWronskianRatio D w (u ∘ σ) ^ 2 / smallerPairValuationRatio w (u ∘ σ) ^ 5) ^ 7 := by
    rw [hValueEqZero_16, hb', hA', hEImpl, hScIdentity_6]; exact hR
  exact sumUnivFourRoot hA hS K F D (u ∘ σ) hvImpl w δ q h2 hδ hq basisInProof_18 hNonnegativeEqUnfold_2 aevalInProof_81 h13 hNonnegativeEqBy_6 hPowIdentity_62

theorem subringIdentityIdentity_95 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_56 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem valueEqZero_843 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem oneBound_327 {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem subLeSubringIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ (-g) h - jjImpl D δ g h = -((δ (-g) + δ g) / g / 2) * subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, valueEqZero_843 hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (oneBound_327 h2 hg he)

theorem mulLeSubringIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (x * y) h - jjImpl D δ x h - jjImpl D δ y h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ (x * y) h - jjImpl D δ x h - jjImpl D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (oneBound_327 h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem subringIdentityBound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ 1 h = -(-δ 1 / 1 / 2) * subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (oneBound_327 h2 one_ne_zero he)

theorem unfoldSymbolEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring

theorem valueEqZero_1485 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp

theorem addLeM_9 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem mulBoundInProof_286 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * jjImpl D δ (-x) b - b * jjImpl D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (jjImpl D δ (-x) b - jjImpl D δ x b) ≤ w b * w (subringIdentity D b) :=
        mul_le_mul_right (subLeSubringIdentity_4 D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold subringIdentity; rw [mul_div_cancel₀ _ hb]

theorem addLeMax_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * jjImpl D δ (-x⁻¹) h + h * jjImpl D δ x (-(h * x))) ≤ max (w (D h)) (w (h * subringIdentity D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (subringIdentity D h)) (w (subringIdentity D x)) with hM
  have e1 := (subLeSubringIdentity_4 D hδ h2 hxi hh).trans (le_max_left _ (w (subringIdentity D x)))
  have e2 := (mulLeSubringIdentity_12 D hδ h2 hx hxi hh).trans (le_max_left _ (w (subringIdentity D x)))
  have e3Impl : w (jjImpl D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (subringIdentityBound D hδ h2 hh).trans (le_max_left _ _)
  have e4 := (subLeSubringIdentity_4 D hδ h2 hhx hx).trans (le_max_right (w (subringIdentity D h)) _)
  have e5 := (mulLeSubringIdentity_12 D hδ h2 hh hx hx).trans (le_max_right (w (subringIdentity D h)) _)
  have key : jjImpl D δ (-x⁻¹) h + jjImpl D δ x (-(h * x)) =
      (jjImpl D δ (-x⁻¹) h - jjImpl D δ x⁻¹ h) + jjImpl D δ (x * x⁻¹) h
        + -(jjImpl D δ (x * x⁻¹) h - jjImpl D δ x h - jjImpl D δ x⁻¹ h)
        + -(jjImpl D δ (-(h * x)) x - jjImpl D δ (h * x) x)
        + -(jjImpl D δ (h * x) x - jjImpl D δ h x - jjImpl D δ x x) := by
    rw [unfoldSymbolEq_6 D δ x (-(h * x)), unfoldSymbolEq_6 D δ h x, valueEqZero_1485]
    ring
  have hs : w (jjImpl D δ (-x⁻¹) h + jjImpl D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine addLeM_9
      (addLeM_9 (addLeM_9 (addLeM_9 e1 e3Impl) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact e4
    · rw [Valuation.map_neg]; exact e5
  rw [← mul_add, map_mul]
  have isHomogeneousTotalDegree_4 : w (D h) = w h * w (subringIdentity D h) := by
    rw [← map_mul]; unfold subringIdentity; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (isHomogeneousTotalDegree_4 ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem gamEqSubringIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (h01Impl : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    gam_3 D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * jjImpl D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * subringIdentity D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * subringIdentity D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        subringIdentity D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * subringIdentity D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero h01Impl h3
  unfold gam_3
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold natDegreeIdentity
  rw [show subringIdentity D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem nLtPow_5 {A c β E N Y l n : Γ} (hβ : 0 < β) (hCStrictBound : β < c) (hCNotMemAdjoin : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (intermediateFieldInProof_132 : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans hCStrictBound
  have hA : 0 < A := hc.trans_le hCNotMemAdjoin
  have hl2Impl : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left intermediateFieldInProof_132 N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right hl2Impl _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le hCStrictBound.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right hl2Impl _
        _ = β ^ 7 * E ^ 2 * A ^ 2 := by simp only [mul_comm, mul_assoc]
        _ < c ^ 9 * Y ^ 14 := K2
        _ = c ^ 2 * (c * Y ^ 2) ^ 7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c ^ 9 = c ^ 2 * c ^ 7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK : E * N * A ^ 3 < c ^ 3 * Y ^ 14 := by
      have h1 : A * (E * N * A ^ 3) < A * (c ^ 3 * Y ^ 14) := by
        calc A * (E * N * A ^ 3) = E * N * A ^ 4 := by
              rw [show A ^ 4 = A * A ^ 3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c ^ 4 * Y ^ 14 := K1
          _ = c * (c ^ 3 * Y ^ 14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left hCNotMemAdjoin _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1 : c ^ 3 * (l * n) ^ 7 < c ^ 3 * (Y ^ 2) ^ 7 := by
      calc c ^ 3 * (l * n) ^ 7 = (c * l ^ 7) * (c ^ 2 * n ^ 7) := by
            rw [mul_pow, show c ^ 3 = c * c ^ 2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E * A) * (N * A ^ 2) := mul_le_mul' hl hn
        _ = E * N * A ^ 3 := by
            rw [show A ^ 3 = A * A ^ 2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c ^ 3 * Y ^ 14 := hK
        _ = c ^ 3 * (Y ^ 2) ^ 7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)

theorem addLtSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : BoundMaxOfFnData w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (hNeInProof : ∀ i, v i ≠ 0) (h01Impl : v 0 + v 1 ≠ 0)
    (coeffInProof_53 : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (intermediateFieldInProof_132 : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * jjImpl D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (gam_3 D δ q v) = Y ^ 2) := by
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 h01Impl
  have hw2Impl : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w coeffInProof_53]
  have hla : subringIdentity D (-v 1 / v 3) = subringIdentity D (v 1 / v 3) := by rw [neg_div, subringIdentityIdentity_56]
  set la := subringIdentity D (v 1 / v 3) with lamInProof_122
  set powBoundInProof_14 := subringIdentity D (v 2 / v 3) with powBoundSubringIdentity
  set b := (v 0 + v 1) / v 3 with hBEqMatrix
  have complexInProof_10 : b ≠ 0 := div_ne_zero h01Impl h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have hDb : D b = -(v 2 / v 3) * powBoundInProof_14 := by
    rw [hBEqMatrix, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, powBoundSubringIdentity]
    unfold subringIdentity
    field_simp
    ring
  have hAddEqSubringIdentity : w (D b) = w powBoundInProof_14 := by
    rw [hDb, map_mul, Valuation.map_neg, map_div₀, hw2Impl, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w powBoundInProof_14 ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w powBoundInProof_14 ^ 7 = w (v 2 * v 3 * powBoundInProof_14 ^ 7) := by
          rw [map_mul, map_mul, map_pow, hw2Impl, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨i1Impl, i2Impl, i3Impl, i4Impl⟩ := nLtPow_5 hβ coeffInProof_53 h31 hl' hn' intermediateFieldInProof_132 K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le i1Impl
  have hMulEqBy_157 : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact i2Impl
  refine ⟨hAddEqSubringIdentity ▸ i1Impl, hMulEqBy_157, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact coeffInProof_53
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have hAddIdentity_171 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := gamEqSubringIdentity_6 D δ q v h3 h1 h01Impl hAddIdentity_171
  rw [← hBEqMatrix, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hOneIdentity_12 : w ((b * jjImpl D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have ecInProof_3 : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have hLogLeU : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le hLogLeU
      _ < Y ^ 2 := pow_lt_pow_left₀ (hAddEqSubringIdentity ▸ i1Impl) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ hMulEqBy_157 zero_le (by norm_num)
  have t3Impl : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact ecInProof_3 _ _ hMulEqBy_157 (hAddEqSubringIdentity ▸ i1Impl).le
  have univPiFinset : w (la * D b) < Y ^ 2 := by
    rw [map_mul, hAddEqSubringIdentity]; exact i4Impl
  have ltOfLeOfNeSubAddCancel : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact i3Impl
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) t3Impl) univPiFinset) ltOfLeOfNeSubAddCancel
  have hsum2 := Valuation.map_add_eq_of_lt_left w (hOneIdentity_12.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, hOneIdentity_12] at hsum2
  exact hsum2

theorem mapMulMulOneEq {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem prodEqPow_13 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNeInProof : ∀ i, u i ≠ 0) (h01Impl : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, h01Impl, h23,
      div_self ((Valuation.ne_zero_iff w).2 (hNeInProof 1)),
      div_self ((Valuation.ne_zero_iff w).2 (hNeInProof 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine mapMulMulOneEq w ?_ hr
  rw [Fin.prod_univ_four]
  have := hNeInProof 0
  have := hNeInProof 1
  have := hNeInProof 2
  have := hNeInProof 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem mulLtT {E N maxNonnegative S T : Γ} (hjs : maxNonnegative ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < maxNonnegative ^ 14) : E * N * S < T := by
  have h' : E * N < maxNonnegative ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem powStrictBound_91 {E maxNonnegative x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : maxNonnegative ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < maxNonnegative ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < maxNonnegative ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < maxNonnegative ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (maxNonnegative ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem powIdentity_609 {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem charZeroCharZeroOfInjectiveAlgebra_48 (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : CondSuccCondition D w u) (nonnegativeInProof_9 : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u)
    (coefficientNormInProof : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 < dEqAdd D w δ u) (hJImpl : smallerPairValuationRatio w u * maxWronskianRatio D w u ≤ maxNonnegative D w δ u)
    (hR : dEqAdd D w δ u = maxNonnegative D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hNeInProof := hu.ne
  have hAddNeOff_2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hAddNeOff_4 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hAddEqValuation_8 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hnnInProof_2 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [hAddEqValuation_8, Valuation.map_neg]
  have h01Impl : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (hnnInProof_2 ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : maxNonnegative D w δ u = w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7) * maxCoordinateValuation w u ^ 3 := by
    unfold maxNonnegative; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at nonnegativeInProof_9 coefficientNormInProof
  have intermediateFieldInProof_132 : pairedWronskianRatio D w u ≤ maxWronskianRatio D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (hNeInProof i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change maxCoordinateValuation w u = w (u i) at hi
  have hcaseImpl : maxCoordinateValuation w u = w (u 1) ∨ maxCoordinateValuation w u = w (u 3) := by
    fin_cases i
    · left; simpa [h01Impl] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases hcaseImpl with hA1 | hA3
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7) ≤ maxWronskianRatio D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7) ≤ pairedWronskianRatio D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := prodEqPow_13 w u hNeInProof h01Impl h23 (u 1) (u 3) (nonnegativeMaxNonnegative D δ u) (Or.inl ⟨rfl, rfl⟩)
    have hscImpl : smallerPairValuationRatio w u = w (u 3) / w (u 1) := by
      unfold smallerPairValuationRatio
      rw [h01Impl, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [hscImpl, hA1, ← map_div₀, ← map_div₀] at coefficientNormInProof
    rw [hA1] at nonnegativeInProof_9
    have K1 := mulLtT hsq (pow_pos (hpos 1) 4) nonnegativeInProof_9
    have K2 := powStrictBound_91 (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (hNeInProof 3) (hNeInProof 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (hNeInProof 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (hNeInProof 1)])
      hsq coefficientNormInProof
    obtain ⟨hDb, -, hfin⟩ := addLtSubringIdentity D w δ q hq u hsum hNeInProof hAddNeOff_2 hN.2.2 h31 _ _ _ hl hn intermediateFieldInProof_132
      K1 K2
    have mvPolynomialInProof_12 : u 1 * nonnegativeMaxNonnegative D δ u = (u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      have h1 := hNeInProof 1
      have h3 := hNeInProof 3
      unfold nonnegativeMaxNonnegative
      field_simp
    have hmn := mulBoundInProof_286 D hδ ofMulPow_2 (div_ne_zero (hNeInProof 1) (hNeInProof 3))
      (div_ne_zero hAddNeOff_2 (hNeInProof 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← mvPolynomialInProof_12]; exact hDb))
    rw [← mvPolynomialInProof_12] at hM
    have hH := hfin hM
    have hIs : GamEquivCondition D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (gam_3 D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have hlowImpl := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at hlowImpl
    unfold isUnitIffEval at hlowImpl
    rw [powIdentity_609 w _ _ _ _ _ (hNeInProof 1) h01Impl (by rw [hH, map_pow]), hR, hjs, hA1] at hlowImpl
    exact lt_irrefl _ hlowImpl
  ·
    have h13 : w (u 1) ≤ w (u 3) := hA3 ▸ hle 1
    obtain ⟨σ, algebraMapInProof_146, hσ1, hσ2, hEqInProof_48⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have hv0Impl : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, algebraMapInProof_146]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have hv2Impl : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have hOneIdentity_14 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, hEqInProof_48]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        maxWronskianRatio D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, hOneIdentity_14, hA3.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq hA3.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * subringIdentity D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        pairedWronskianRatio D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, hv2Impl, hOneIdentity_14, hA3.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq hA3.symm) 2)]
    have hsq := prodEqPow_13 w u hNeInProof h01Impl h23 (u 3) (u 1) (nonnegativeMaxNonnegative D δ u) (Or.inr ⟨rfl, rfl⟩)
    have hscImpl : smallerPairValuationRatio w u = w (u 1) / w (u 3) := by
      unfold smallerPairValuationRatio
      rw [h01Impl, h23, max_self, max_self, min_eq_left h13, hA3]
    rw [hscImpl, hA3, ← map_div₀, ← map_div₀] at coefficientNormInProof
    rw [hA3] at nonnegativeInProof_9
    have K1 := mulLtT hsq (pow_pos (hpos 3) 4) nonnegativeInProof_9
    have K2 := powStrictBound_91 (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (hNeInProof 1) (hNeInProof 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (hNeInProof 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (hNeInProof 3)])
      hsq coefficientNormInProof
    obtain ⟨hDb, hMulEqBy_157, hfin⟩ := addLtSubringIdentity D w δ q hq (u ∘ σ)
      (by rw [hv0Impl, hv1, hv2Impl, hOneIdentity_14]; linear_combination hsum) (fun i => hNeInProof (σ i))
      (by rw [hv0Impl, hv1]; exact hAddNeOff_4) (by rw [hv0Impl, hv1, hOneIdentity_14, hnnInProof_2]; exact hN.2.1)
      (by rw [hv1, hOneIdentity_14]; exact h13) _ _ _ hl hn intermediateFieldInProof_132 (by rw [hv1, hOneIdentity_14]; exact K1)
      (by rw [hv0Impl, hv1, hOneIdentity_14, hnnInProof_2]; exact K2)
    rw [hv0Impl, hv1, hOneIdentity_14, hAddEqValuation_8] at hDb hMulEqBy_157 hfin
    have h1 := hNeInProof 1
    have h3 := hNeInProof 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 hAddNeOff_2) h1
    have hmi := addLeMax_55 D hδ ofMulPow_2 hx hh
    have evalIdentity : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have toFunFinsupp : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have hSubringIdentityIdentity_54 : w (-(u 0 + u 1) / u 1 * subringIdentity D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * subringIdentity D (u 3 / u 1)) := by
      rw [subringIdentityIdentity_95 D h1 h3, subringIdentityIdentity_95 D h3 h1,
        show subringIdentity D (u 1) - subringIdentity D (u 3) = -(subringIdentity D (u 3) - subringIdentity D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [evalIdentity, toFunFinsupp, hSubringIdentityIdentity_54] at hmi
    have mvPolynomialInProof_12 : u 3 * nonnegativeMaxNonnegative D δ u = -(-(u 0 + u 1) / u 1 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) := by
      unfold nonnegativeMaxNonnegative
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        jjImpl D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← mvPolynomialInProof_12]; exact lt_of_le_of_lt hmi (max_lt hDb hMulEqBy_157))
    rw [← mvPolynomialInProof_12] at hM
    have hH := hfin hM
    have hEquivIdentity_9 : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [hA3, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have hHnn_4 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [hEquivIdentity_9]
      rfl
    have hep : maxWronskianRatio D w u ≤ maxWronskianRatio D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [hHnn_4, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ maxWronskianRatio D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w (u ∘ σ) = pairedWronskianRatio D w u := by
      unfold pairedWronskianRatio
      rw [hHnn_4, hHnn_4, algebraMapInProof_146, hσ1, hσ2, hEqInProof_48, max_comm]
    have aevalInProof_81 : CondSuccCondition D w (u ∘ σ) := by
      refine ⟨hNonnegativeEqUnfold_2 ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [hv0Impl, hv1, hnnInProof_2]; exact hnnInProof_2 ▸ hN.2.2
      · rw [hv0Impl, hv1, hOneIdentity_14, hnnInProof_2]; exact hN.2.1
    have hlowImpl := hL σ _ (Or.inl ⟨aevalInProof_81, rfl⟩)
    unfold isUnitIffEval at hlowImpl
    have hprodImpl : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [hprodImpl, hv0Impl, powIdentity_609 w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, hA3] at hlowImpl
    exact lt_irrefl _ hlowImpl

theorem addNegCancelZeroSubLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1 + δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1 + δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1 + δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1

theorem subIdentity_195 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ h g = - jjImpl D δ g h := by
  unfold jjImpl symbol; ring

theorem valueEqZero_1388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  unfold jjImpl symbol; ring

theorem mulLeSubringIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have hw2Impl : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ hw2Impl]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (subringIdentity D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem subringIdentityBound_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (traceInProof_6 : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (jjImpl D δ c h) ≤ w (subringIdentity D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : jjImpl D δ c h = δ c / c * subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity; rw [hc]; field_simp; ring
  have hw2Impl : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ hw2Impl]
  calc _ ≤ w 2 * w (subringIdentity D h) := mul_le_mul_left traceInProof_6 _
    _ = _ := mul_comm _ _

theorem addLeM_7 {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem subringIdentityIdentity_215 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (subringIdentity D g⁻¹) = w (subringIdentity D g) := by
  have : subringIdentity D g⁻¹ = - subringIdentity D g := by
    unfold subringIdentity; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem subLeMax_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (jjImpl D δ (-a) (-b) - jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hd := addNegCancelZeroSubLe hδ
  have e1 := mulLeSubringIdentity_13 D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := mulLeSubringIdentity_13 D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := subringIdentityBound_6 D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := subringIdentityBound_6 D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [subringIdentityIdentity_215] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := subIdentity_195 D δ (-b) a
  have s2 := subIdentity_195 D δ a b
  have e : jjImpl D δ (-a) (-b) - jjImpl D δ a b =
      (jjImpl D δ (-a) (-b) - jjImpl D δ (-1) (-b) - jjImpl D δ a (-b)) + jjImpl D δ (-1) (-b) -
        ((jjImpl D δ (-b) a - jjImpl D δ (-1) a - jjImpl D δ b a) + jjImpl D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact addLeM_7 w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem mulLeMax_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (jjImpl D δ b⁻¹ (a * b⁻¹) - jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hd := addNegCancelZeroSubLe hδ
  have hbiImpl : b⁻¹ ≠ 0 := inv_ne_zero hb
  have e3Impl := mulLeSubringIdentity_13 D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha hbiImpl hbiImpl
  have e4 := mulLeSubringIdentity_13 D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb hbiImpl ha
  have c := subringIdentityBound_6 D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [subringIdentityIdentity_121 D w hb] at e3Impl
  rw [mul_inv_cancel₀ hb] at e4
  have s3Impl := subIdentity_195 D δ (a * b⁻¹) b⁻¹
  have s4Impl := subIdentity_195 D δ b⁻¹ a
  have cardGt := subIdentity_195 D δ a b
  have z := valueEqZero_1388 D δ b⁻¹
  have e : jjImpl D δ b⁻¹ (a * b⁻¹) - jjImpl D δ a b = jjImpl D δ 1 a + 0 -
      ((jjImpl D δ (a * b⁻¹) b⁻¹ - jjImpl D δ a b⁻¹ - jjImpl D δ b⁻¹ b⁻¹) +
        (jjImpl D δ 1 a - jjImpl D δ b a - jjImpl D δ b⁻¹ a)) := by
    linear_combination s3Impl - s4Impl - z - cardGt
  rw [e]
  exact addLeM_7 w (c.trans (le_max_left _ _)) (by simp)
    (e3Impl.trans (le_max_right _ _)) (e4.trans (le_max_left _ _))

theorem powIdentity_1093 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : BoundMaxOfFnData w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (subringIdentity D g)) (w (subringIdentity D h)) < w (jjImpl D δ g h)) :
    w (natDegreeIdentity D δ q g h) = w (jjImpl D δ g h) ^ 2 := by
  have hEvalIdeal : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have coeffInProof_59 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * subringIdentity D h ^ 2 + q h / h ^ 2 * subringIdentity D g ^ 2 + subringIdentity D g * subringIdentity D h) <
      w (jjImpl D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (subringIdentity D h) ^ 2 := mul_le_mul_left hEvalIdeal _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (subringIdentity D g) ^ 2 := mul_le_mul_left coeffInProof_59 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have efImpl : natDegreeIdentity D δ q g h = jjImpl D δ g h ^ 2 +
      (q g / g ^ 2 * subringIdentity D h ^ 2 + q h / h ^ 2 * subringIdentity D g ^ 2 + subringIdentity D g * subringIdentity D h) := by
    unfold natDegreeIdentity; ring
  rw [efImpl, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem equivSumComp_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldLeAntisymmEq_39 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem xLtY_12 {A P Q s e p J X Y : Γ} (hA : 0 < A) (hJImpl : s * e < J)
    (extInProof_18 : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := extInProof_18
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right hJImpl (pow_pos hA 4)) (not_lt.2 h1)

theorem sumUnivFourLinearCombinationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u)
    (hV : max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u) : w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < maxCoordinateValuation w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change maxCoordinateValuation w u = w (u i) at hi
  have hMemIccIdentity : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hMemIccIdentity with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem twoNeZeroAlgebraMap (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) (hV : max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u)
    (hbe : w (u 0 + u 1) = smallerPairValuationRatio w u * maxCoordinateValuation w u) (hscImpl : smallerPairValuationRatio w u < 1) (nonnegativeInProof_9 : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u)
    (hJImpl : smallerPairValuationRatio w u * maxWronskianRatio D w u < maxNonnegative D w δ u) (hR : dEqAdd D w δ u = maxNonnegative D w δ u ^ 14) :
    False := by
  have ofMulPow_2 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have hToRealEqENNReal : 0 < maxCoordinateValuation w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := sumUnivFourLinearCombinationEq_3 w hu hV
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hMulEqMax_3 : smallerPairValuationRatio w u * maxCoordinateValuation w u = max (w (u 0)) (w (u 1)) := by
    unfold smallerPairValuationRatio; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ hToRealEqENNReal.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with mvPowerSeriesSlice
  set b := u 1 / u 3 with hcposInProof_3
  have ha : a ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 3)
  have hb : b ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hPowEqZpowNeg : u 3 / u 1 = b⁻¹ := by rw [hcposInProof_3, inv_div]
  have hPermIdentity : u 0 / u 1 = a * b⁻¹ := by
    rw [mvPowerSeriesSlice, hcposInProof_3, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (hNeInProof 3)]
  set Y := w (jjImpl D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : maxNonnegative D w δ u * maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u * maxCoordinateValuation w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [existsFrameFlat] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc maxCoordinateValuation w u = w (existsFrameFlat u 0) := by simp [existsFrameFlat, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (existsFrameFlat u i)) (Finset.mem_univ 0)
    unfold maxNonnegative
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold matrixIdentityEqToP
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 hToRealEqENNReal.ne')]
    have c0 : existsFrameFlat u 0 = u 2 := rfl
    have c1 : existsFrameFlat u 1 = u 3 := rfl
    have c2 : existsFrameFlat u 2 = u 0 := rfl
    have c3Impl : existsFrameFlat u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, c3Impl, hPowEqZpowNeg, hPermIdentity, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have hOneStrictBound_4 : w (subringIdentity D a) < Y := by
    refine xLtY_12 hToRealEqENNReal hJImpl hjs (by rw [hMulEqMax_3]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hToRealEqENNReal.ne'), map_mul, map_mul, map_pow, hu3]
  have eqnsInProof_3 : w (subringIdentity D b) < Y := by
    have hLeAntisymmIdentity : maxNonnegative D w δ u * maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u * maxCoordinateValuation w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine xLtY_12 hToRealEqENNReal hJImpl hLeAntisymmIdentity (by rw [hMulEqMax_3]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hToRealEqENNReal.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (subringIdentity D a)) (w (subringIdentity D b)) < Y := max_lt hOneStrictBound_4 eqnsInProof_3
  have hab : w (jjImpl D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (mulLeMax_15 D hδ ofMulPow_2 ha hb) hM
  have hnab : w (jjImpl D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (subLeMax_48 D hδ ofMulPow_2 ha hb) hM
  have hform : w (natDegreeIdentity D δ q (-a) (-b)) = Y ^ 2 := by
    rw [powIdentity_1093 D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [subringIdentityIdentity_215, subringIdentityIdentity_215, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have hs2Impl : σ 2 = 1 := by decide
  have hEquivIdentity : σ 3 = 3 := by decide
  have hv0Impl : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have hv2Impl : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, hs2Impl]
  have hOneIdentity_14 : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, hEquivIdentity]
  have hsvImpl := equivSumComp_10 hu σ
  have hEquivIdentity_9 : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := unfoldLeAntisymmEq_39 w u σ
  have hnot : ∀ v' : Fin 4 → F, SubMatrixRelEqCases D v' → w (v' 0 + v' 1) = maxCoordinateValuation w v' → ¬ CondSuccCondition D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < maxCoordinateValuation w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := powLeNonnegative_3 D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have valuationAlgebraMap_5 : ∀ i, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro i
    have aevalElim_16 : SubMatrixRelEqCases D (toFunInvFun i (u ∘ σ)) := equivSumComp_10 hsvImpl _
    have hnt : maxCoordinateValuation w (toFunInvFun i (u ∘ σ)) = maxCoordinateValuation w u := by unfold toFunInvFun; rw [unfoldLeAntisymmEq_39, hEquivIdentity_9]
    fin_cases i
    · refine hnot _ aevalElim_16 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = maxCoordinateValuation w u
      rw [hv0Impl, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ aevalElim_16 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = maxCoordinateValuation w u
      rw [hv0Impl, hv2Impl]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [hv0Impl, hOneIdentity_14, hv1, hs, Valuation.map_neg, hbe, hMulEqMax_3] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : GamEquivCondition D w δ q (u ∘ σ) (prodMemF D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨valuationAlgebraMap_5, Or.inl ⟨by rw [hEquivIdentity_9, hv0Impl, hu2], rfl⟩⟩
  have hlowImpl := hL σ _ hIs
  have permInProof_12 : prodMemF D δ q (u ∘ σ) = natDegreeIdentity D δ q (-a) (-b) := by
    unfold prodMemF; rw [hv1, hv2Impl, hOneIdentity_14, neg_div, neg_div]
  refine absurd hlowImpl (not_lt.2 ?_)
  rw [hR]
  unfold isUnitIffEval
  rw [permInProof_12, Fin.prod_univ_four, hv0Impl, hv1, hv2Impl, hOneIdentity_14]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, hform, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (maxCoordinateValuation w u * w (u 0) * w (u 1) * maxCoordinateValuation w u) ^ 2 * (Y ^ 2 / maxCoordinateValuation w u) ^ 7 / maxCoordinateValuation w u =
      maxNonnegative D w δ u ^ 2 := by
    have h8Impl : maxCoordinateValuation w u ^ 8 ≠ 0 := pow_ne_zero 8 hToRealEqENNReal.ne'
    apply mul_right_cancel₀ h8Impl
    rw [div_pow, ← mul_div_assoc, div_div, show maxCoordinateValuation w u ^ 7 * maxCoordinateValuation w u = maxCoordinateValuation w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ h8Impl, show maxNonnegative D w δ u ^ 2 * maxCoordinateValuation w u ^ 8 =
      (maxNonnegative D w δ u * maxCoordinateValuation w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem addLeMul_49 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h

theorem subLeMax_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ (-x) (-y) - jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
  have key : jjImpl D δ (-x) (-y) - jjImpl D δ x y =
      (δ (-y) + δ y) / (2 * y) * subringIdentity D x - (δ (-x) + δ x) / (2 * x) * subringIdentity D y := by
    unfold jjImpl symbol subringIdentity
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact addLeMul_49 hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem subringIdentityIdentity_196 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem sumUnivFourLeSup (hA : AlgImpl) (hS : EquivPermCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q) (hL : SubmoduleCondition D w δ q u)
    (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) (hV : max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u)
    (hbe : w (u 0 + u 1) = smallerPairValuationRatio w u * maxCoordinateValuation w u) (hscImpl : smallerPairValuationRatio w u < 1) (nonnegativeInProof_9 : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u)
    (hJImpl : smallerPairValuationRatio w u * maxWronskianRatio D w u < maxNonnegative D w δ u) (hR : dEqAdd D w δ u = maxNonnegative D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hExpIdentity_9 : w (u 2) < maxCoordinateValuation w u := lt_of_le_of_lt (le_max_left _ _) hV
  have hLtOfLeOfLtIdentity_5 : w (u 3) < maxCoordinateValuation w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hIABound : maxCoordinateValuation w u = w (u i) := hi
  have h0 : w (u 0) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < maxCoordinateValuation w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h hExpIdentity_9) hLtOfLeOfLtIdentity_5
    have : w (u i) < maxCoordinateValuation w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact hExpIdentity_9
      · exact hLtOfLeOfLtIdentity_5
    exact (ne_of_lt this) hIABound.symm
  have h1 : w (u 1) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have h0Impl : w (u 0) < maxCoordinateValuation w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h hExpIdentity_9) hLtOfLeOfLtIdentity_5
    exact absurd h0 (ne_of_lt h0Impl)
  have hNt : ∀ j, ¬ CondSuccCondition D w (toFunInvFun j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [toFunInvFun] using hj)
    · simp [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ hExpIdentity_9)] at h2'
      exact absurd (lt_trans h2' hExpIdentity_9) (by rw [h0]; exact lt_irrefl _)
    · simp [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ hLtOfLeOfLtIdentity_5)] at h2'
      exact absurd (lt_trans h2' hLtOfLeOfLtIdentity_5) (by rw [h0]; exact lt_irrefl _)
  have hjs : maxNonnegative D w δ u = matrixIdentityEqToP D w δ u := by
    simp only [maxNonnegative, hN, h0, ↓reduceIte]
  have hA : 0 < maxCoordinateValuation w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have hA0Impl : maxCoordinateValuation w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have w2Impl : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have submoduleExpSym : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le w2Impl (le_max_left _ _)
  have hScIdentity_6 : smallerPairValuationRatio w u = m / maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : matrixIdentityEqToP D w δ u =
      w (u 2) * w (u 3) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / maxCoordinateValuation w u ^ 2 := by
    unfold matrixIdentityEqToP
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : smallerPairValuationRatio w u * maxWronskianRatio D w u < matrixIdentityEqToP D w δ u := hjs ▸ hJImpl
  have step : ∀ i j x, w (u i) * w (u j) = maxCoordinateValuation w u * x →
      m * x * w (subringIdentity D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (smallerPairValuationRatio w u)) (hpp i j)) hJ'
    have e1 : smallerPairValuationRatio w u * pp D w u i j = m * x * w (subringIdentity D (u i / u j)) ^ 7 / maxCoordinateValuation w u ^ 2 := by
      unfold pp
      rw [hScIdentity_6, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < maxCoordinateValuation w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have hPrimrecSuccEqZero_4 : w (subringIdentity D (u 1 / u 3)) < w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have hobImpl : w (subringIdentity D (u 2 / u 1)) < w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (subringIdentity D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have hMvPolynomialIdentity_33 : w (subringIdentity D (u 2 / u 3)) < w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (subringIdentity D (u 2 / u 3)) = w (subringIdentity D (u 2 / u 1) + subringIdentity D (u 1 / u 3)) := by
          rw [e, subringIdentityIdentity_196 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w hobImpl hPrimrecSuccEqZero_4
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, subringIdentity D (-x / y) = subringIdentity D (x / y) := by
    intro x y; unfold subringIdentity; rw [neg_div, map_neg, neg_div_neg_eq]
  have hHnn_5 : w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)) = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := subLeMax_31 D hδ ofMulPow_2 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt hPrimrecSuccEqZero_4 hMvPolynomialIdentity_33)
    rw [neg_div, neg_div]
    calc _ = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3) +
          (jjImpl D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - jjImpl D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have hform : w (prodMemF D δ q u) = w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set j0Impl := w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (subringIdentity D (-u 1 / u 3)) < j0Impl := (hon _ _).symm ▸ hPrimrecSuccEqZero_4
    have hb' : w (subringIdentity D (-u 2 / u 3)) < j0Impl := (hon _ _).symm ▸ hMvPolynomialIdentity_33
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have hLtOfLeOfLtIdentity_13 : 0 < j0Impl := lt_of_le_of_lt zero_le hPrimrecSuccEqZero_4
    have sq : ∀ a b : Γ, a < j0Impl → b < j0Impl → a * b < j0Impl ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * j0Impl := mul_le_mul' le_rfl hb.le
        _ < j0Impl * j0Impl := mul_lt_mul_of_pos_right ha hLtOfLeOfLtIdentity_13
    unfold prodMemF natDegreeIdentity
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, hHnn_5]
    rw [Valuation.map_pow, hHnn_5]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : GamEquivCondition D w δ q u (prodMemF D δ q u / u 0) := Or.inr ⟨hNt, Or.inl ⟨h0, rfl⟩⟩
  have hlowImpl := hL (Equiv.refl _) _ hIs
  have hnuImpl : isUnitIffEval w u (prodMemF D δ q u / u 0) = dEqAdd D w δ u := by
    rw [hR, hjs]
    unfold isUnitIffEval matrixIdentityEqToP
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, hform, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (hnuImpl ▸ hlowImpl)


theorem hasSumGtSum_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem unfoldLeSupLe {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem valuePos_92 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) : 0 < maxCoordinateValuation w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (unfoldLeSupLe w u 0)

theorem mulEqMin {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < maxCoordinateValuation w u) :
    smallerPairValuationRatio w u * maxCoordinateValuation w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold smallerPairValuationRatio; exact div_mul_cancel₀ _ hA.ne'

theorem oneBound_268 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < maxCoordinateValuation w u) :
    smallerPairValuationRatio w u ≤ 1 := by
  unfold smallerPairValuationRatio
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (unfoldLeSupLe w u 0) (unfoldLeSupLe w u 1))

theorem valuePos_206 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) : 0 < smallerPairValuationRatio w u := by
  have hA := valuePos_92 w hu
  unfold smallerPairValuationRatio
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem addEqMul_65 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) : w (u 0 + u 1) = smallerPairValuationRatio w u * maxCoordinateValuation w u := by
  rw [mulEqMin w u (valuePos_92 w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hasSumGtSum_2 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold CondSuccCondition at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0 + u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0 + u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0 + u 1) := max_eq_left h1
    · have h3 : w (u 3) ≤ w (u 2 + u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2 + u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2 + u 3) := max_eq_left h3

theorem oneStrictBound_124 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (hnn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) : smallerPairValuationRatio w u < 1 := by
  have hA := valuePos_92 w hu
  refine lt_of_le_of_ne (oneBound_268 w u hA) fun h1 => ?_
  have hb := addEqMul_65 w hu hnn hN
  rw [h1, one_mul] at hb
  have key := powLeNonnegative_3 D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem maxStrictBound_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < maxCoordinateValuation w u)
    (h : smallerPairValuationRatio w u < 1) : max (w (u 0)) (w (u 1)) < maxCoordinateValuation w u ∨ max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u := by
  unfold smallerPairValuationRatio at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem nLtPow_4 {E N s : Γ} (inStrictNormalCrossingPosition_4 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem powLeNonnegative_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (hN : CondSuccCondition D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 ≤ (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 := by
  have hA := valuePos_92 w hu
  have hAddEqValuation_8 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hasSumGtSum_2 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hAddEqValuation_8, Valuation.map_neg]
  have h01Impl : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : maxCoordinateValuation w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (unfoldLeSupLe w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact h01Impl.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have hscImpl : smallerPairValuationRatio w u = 1 := by
    have hNeInProof : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold smallerPairValuationRatio
    rw [hnA, h01Impl, h23, ← h13, max_self, min_self, div_self hNeInProof]
  rw [hscImpl, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (maxWronskianRatio D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := powLeNonnegative_3 D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (pairedWronskianRatio D w u)]
  exact key

end hnnInProof_4

theorem maxNonnegativeValuePos : ArithmeticPointsCondition := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have hSubMembership := hS K F D u hu w δ q h2 hδ hq
  have hZImpl : dEqAdd D w δ u = maxNonnegative_2 D w δ u := hSubMembership.2.2 hnn
  have hToRealEqENNReal := hnnInProof_4.valuePos_92 w hu
  have hE : 0 < maxWronskianRatio D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : smallerPairValuationRatio w u ≤ 1 := hnnInProof_4.oneBound_268 w u hToRealEqENNReal
  have hs0 : 0 < smallerPairValuationRatio w u := hnnInProof_4.valuePos_206 w hu
  unfold Arithmetic.LevelSeven.maxNonnegative_2 at hZImpl
  set R := dEqAdd D w δ u with hSubmoduleConditionEqMaxSubmodule
  set E := maxWronskianRatio D w u with hBallIdentity_2
  set N := pairedWronskianRatio D w u with hXIdentity_2
  set s := smallerPairValuationRatio w u with hsdef
  set J := maxNonnegative D w δ u with hJdef
  set b := w (u 0 + u 1) with hBEqMatrix
  set A := maxCoordinateValuation w u with hAEqAdd
  have hPowEqLeMaxOfLeLeft : (E * N) ^ 7 ≤ R := hZImpl ▸ le_max_of_le_left (le_max_left _ _)
  have hPowEqLeMaxOfLeLeft_2 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := hZImpl ▸ le_max_of_le_left (le_max_right _ _)
  have hPowEqLeMaxOfLeRight : (s * E) ^ 6 * J ^ 8 ≤ R := hZImpl ▸ le_max_of_le_right (le_max_left _ _)
  have hIdealEqBy_2 : J ^ 14 ≤ R := hZImpl ▸ le_max_of_le_right (le_max_right _ _)
  have nonnegativeInProof_9 : (E * N) ^ 7 < R := by
    by_contra hc
    have hREqLeAntisymm : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) hPowEqLeMaxOfLeLeft
    by_cases hN : CondSuccCondition D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact hnnInProof_4.charZeroCharZeroOfInjectiveAlgebra_39 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hREqLeAntisymm
      · exact hnnInProof_4.maxNonnegativeSubringIdentity hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hREqLeAntisymm
      · exact hnnInProof_4.keyPerm_3 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h hREqLeAntisymm
    · have hbe := hnnInProof_4.addEqMul_65 w hu hnn hN
      have hslt := hnnInProof_4.oneStrictBound_124 w hu hnn hN
      rcases hnnInProof_4.maxStrictBound_2 w u hToRealEqENNReal hslt with hV | hV
      · exact hnnInProof_4.charZeroCharZeroOfInjectiveAlgebra_41 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hREqLeAntisymm
      · exact hnnInProof_4.permEquiv hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt hREqLeAntisymm
  have factorialInProof_189 : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [hZImpl]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le nonnegativeInProof_9 h) (lt_irrefl _)
    · exact h
  by_cases hN : CondSuccCondition D w u
  ·
    have coefficientNormInProof : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact hnnInProof_4.sumUnivFourRoot hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h nonnegativeInProof_9
          (le_antisymm (not_lt.1 hc) hPowEqLeMaxOfLeLeft_2)
      · exact lt_of_le_of_lt (hnnInProof_4.powLeNonnegative_2 w hu hN h) nonnegativeInProof_9
      · by_contra hc
        exact hnnInProof_4.equivPerm_56 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h nonnegativeInProof_9
          (le_antisymm (not_lt.1 hc) hPowEqLeMaxOfLeLeft_2)
    have hJImpl : J < s * E := by
      by_contra hc
      push Not at hc
      refine hnnInProof_4.charZeroCharZeroOfInjectiveAlgebra_48 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN nonnegativeInProof_9 coefficientNormInProof hc
        (le_antisymm ?_ hIdealEqBy_2)
      have hPowEqBy_768 : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [hZImpl]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right hPowEqBy_768) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt nonnegativeInProof_9 coefficientNormInProof) h) (lt_irrefl _)
      · exact h
    have hPowEqBy_554 : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hJImpl.le 6) le_rfl
    have hREqPow : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ hPowEqLeMaxOfLeRight
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [hZImpl]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right hPowEqBy_554))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt nonnegativeInProof_9 coefficientNormInProof) h) (lt_irrefl _)
      · exact h
    have hT2Impl : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hJImpl.le 8)
    refine ⟨hnnInProof_4.nLtPow_4 hE (lt_of_lt_of_le nonnegativeInProof_9 (hREqPow ▸ hT2Impl)), fun h => absurd hN h,
      fun _ => ⟨hREqPow, hJImpl, nonnegativeInProof_9, coefficientNormInProof⟩⟩
  ·
    have hbe : b = s * A := hnnInProof_4.addEqMul_65 w hu hnn hN
    have hslt := hnnInProof_4.oneStrictBound_124 w hu hnn hN
    have hPowIdentity_755 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ hToRealEqENNReal.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have hJImpl : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (factorialInProof_189 _ (hPowIdentity_755 ▸ hlt.le) ?_ le_rfl) hIdealEqBy_2
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases hnnInProof_4.maxStrictBound_2 w u hToRealEqENNReal hslt with hV | hV
      · exact hnnInProof_4.twoNeZeroAlgebraMap hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt nonnegativeInProof_9 hc hR
      · exact hnnInProof_4.sumUnivFourLeSup hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt nonnegativeInProof_9 hc hR
    have hREqLeAntisymm : R = (s * E) ^ 14 := by
      refine le_antisymm (factorialInProof_189 _ hPowIdentity_755.le ?_ (pow_le_pow_left₀ zero_le hJImpl 14)) (hPowIdentity_755 ▸ hPowEqLeMaxOfLeLeft_2)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hJImpl 8)
    exact ⟨hnnInProof_4.nLtPow_4 hE (hREqLeAntisymm ▸ nonnegativeInProof_9), fun _ => ⟨hslt, hREqLeAntisymm⟩, fun h => absurd h hN⟩

end Arithmetic.LevelSeven
