import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.SubmoduleLiftCondition
variable {K ι T : Type} [Field K] [Fintype ι] [AddCommGroup T] {v : AbsoluteValue K ℝ} {r r' : ℝ} {s t : K}

def mulSumProdUnivTwo (l : (Fin 2 → ι) × (Fin 2 → ι) → K) (y z : ι → K) : K := ∑ q, l q * ((∏ s, y (q.1 s)) * ∏ s, z (q.2 s))
theorem powIdentity_227 (l : (Fin 2 → ι) × (Fin 2 → ι) → K) (c d : K) (y z : ι → K) : mulSumProdUnivTwo l (c • y) (d • z) = c ^ 2 * d ^ 2 * mulSumProdUnivTwo l y z := by
  simp only [mulSumProdUnivTwo, Finset.mul_sum, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ => by ring
theorem matrixIdentity_5 (h : v s ≤ r) (h' : v t ≤ r') : v (s * t) ≤ r * r' := (v.map_mul s t).trans_le (mul_le_mul h h' (v.nonneg t) ((v.nonneg s).trans h))

variable (sumLeMul : IsNonarchimedean v)
include sumLeMul
theorem ad (h : v s ≤ r) (h' : v t ≤ r) : v (s + t) ≤ r := (sumLeMul s t).trans (max_le h h')
theorem constantCoeffEqAdd (h : v s ≤ r) (h' : v t ≤ r) : v (s - t) ≤ r := sub_eq_add_neg s t ▸ ad sumLeMul h ((v.map_neg t).trans_le h')
theorem detNeAlgebraMap (h : v s = 1) (h' : v (t - s) ≤ r) (r1 : r < 1) : v t = 1 := le_antisymm (sub_add_cancel t s ▸ ad sumLeMul (h'.trans r1.le) h.le) (not_lt.1 fun q =>
  (max_lt q r1).not_ge (h ▸ sub_sub_cancel t s ▸ constantCoeffEqAdd sumLeMul (le_max_left _ _) (h'.trans (le_max_right _ _))))
theorem evalMemMul {M : Type} [Fintype M] {l : M × M → K} {u w : M → K} (hl : ∀ q, v (l q) ≤ 1) (tendstoGtAtTop : 0 ≤ r * r') (hu : ∀ m, v (u m) ≤ r) (hw : ∀ m, v (w m) ≤ r') :
    v (∑ q, l q * (u q.1 * w q.2)) ≤ r * r' :=
  Finset.sum_induction _ (v · ≤ r * r') (fun _ _ => ad sumLeMul) (by simpa using tendstoGtAtTop) fun q _ => (matrixIdentity_5 (hl q) (matrixIdentity_5 (hu _) (hw _))).trans_eq (one_mul _)

theorem aevalDistinct {l : (Fin 2 → ι) × (Fin 2 → ι) → K} (hl : ∀ q, v (l q) ≤ 1) {y z e : ι → K} (he : ∀ i, v (e i) ≤ 1) (tendstoGtAtTop : 0 ≤ r) (r1 : r ≤ 1) (hy : ∀ i, v (y i - e i) ≤ r) (hz : ∀ i, v (z i - e i) ≤ r) :
    v (mulSumProdUnivTwo l y z) ≤ 1 ∧ v (mulSumProdUnivTwo l y z - mulSumProdUnivTwo l e z) ≤ r ∧ v (mulSumProdUnivTwo l y z - mulSumProdUnivTwo l y e) ≤ r ∧ v (mulSumProdUnivTwo l y z - mulSumProdUnivTwo l y e - mulSumProdUnivTwo l e z + mulSumProdUnivTwo l e e) ≤ r * r := by
  have a : ∀ {y : ι → K}, (∀ i, v (y i - e i) ≤ r) → (∀ m : Fin 2 → ι, v (∏ s, y (m s)) ≤ 1) ∧ ∀ m : Fin 2 → ι, v (∏ s, y (m s) - ∏ s, e (m s)) ≤ r := fun {y} h => by
    have b : ∀ i, v (y i) ≤ 1 := fun i => sub_add_cancel (y i) (e i) ▸ ad sumLeMul ((h i).trans r1) (he i)
    simp only [Fin.prod_univ_two]
    refine ⟨fun m => (matrixIdentity_5 (b _) (b _)).trans_eq (one_mul _), fun m => ?_⟩
    rw [show y (m 0) * y (m 1) - e (m 0) * e (m 1) = y (m 0) * (y (m 1) - e (m 1)) + e (m 1) * (y (m 0) - e (m 0)) by ring]
    exact ad sumLeMul ((matrixIdentity_5 (b _) (h _)).trans_eq (one_mul _)) ((matrixIdentity_5 (he _) (h _)).trans_eq (one_mul _))
  refine ⟨(evalMemMul sumLeMul hl (by simp) (a hy).1 (a hz).1).trans_eq (one_mul _), le_trans (congrArg v ?_).le ((evalMemMul sumLeMul hl (by simpa) (a hy).2 (a hz).1).trans_eq (mul_one _)),
    le_trans (congrArg v ?_).le ((evalMemMul sumLeMul hl (by simpa) (a hy).1 (a hz).2).trans_eq (one_mul _)), le_trans (congrArg v ?_).le (evalMemMul sumLeMul hl (by positivity) (a hy).2 (a hz).2)⟩ <;>
  · simp only [mulSumProdUnivTwo, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring

theorem rangeEqIdeal {x : T → ι → K} {L : ι × ι → (Fin 2 → ι) × (Fin 2 → ι) → K} {n : ℕ} {a b : T} (ne : ∀ a, x a ≠ 0)
    (add : ∀ a b, ∃ c : K, ∀ q, mulSumProdUnivTwo (L q) (x a) (x b) = c * (x (a + b) q.1 * x (a - b) q.2)) (hL : ∀ q j, v (L q j) ≤ 1)
    (valuationLtOne : ∀ a, (⨆ i, v (x a i)) ^ 4 ≤ ⨆ q, v (mulSumProdUnivTwo (L q) (x a) (x a))) (valuationLeOne : v n = 1) (hn : n • (a - b) = 0)
    (cg : ∀ i j, v (x a i * x b j - x a j * x b i) < (⨆ i, v (x a i)) * ⨆ i, v (x b i)) : ∃ c : K, c ≠ 0 ∧ x (a - b) = c • x 0 := by
  have : Nonempty ι := (Function.ne_iff.1 (ne 0)).nonempty
  let P : T → (ι → K) → Prop := fun a y => ∃ c : K, c ≠ 0 ∧ y = c • x a
  have pxImpl : ∀ a, P a (x a) := fun a => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have addLtR : ∀ {a b y z s t}, P a y → P b z → P (a + b) s → P (a - b) t → ∃ c : K, ∀ k l, mulSumProdUnivTwo (L (k, l)) y z = c * s k * t l := by
    rintro a b _ _ _ _ ⟨c1, -, rfl⟩ ⟨c2, -, rfl⟩ ⟨c3Impl, toNNRealSubmodule, rfl⟩ ⟨ofNatCond, powBoundInProof_3, rfl⟩
    obtain ⟨c, h⟩ := add a b
    refine ⟨c1 ^ 2 * c2 ^ 2 * c / (c3Impl * ofNatCond), fun k l => ?_⟩
    simp only [powIdentity_227, h, Pi.smul_apply, smul_eq_mul]
    field_simp
  have le : ∀ a i, v (x a i) ≤ ⨆ i, v (x a i) := fun a => Finite.le_ciSup fun i => v (x a i)
  have psImpl : ∀ a, 0 < ⨆ i, v (x a i) := fun a => (Function.ne_iff.1 (ne a)).elim fun i h => (v.pos h).trans_le (le a i)
  have finrankEqProd : ∀ a j, v (x a j) = ⨆ i, v (x a i) → ∃ y, P a y ∧ y j = 1 ∧ (∀ i, v (y i) ≤ 1 ∧ x a i = x a j * y i) ∧ ∃ k l, 1 ≤ v (mulSumProdUnivTwo (L (k, l)) y y) := fun a j h => by
    have p := h ▸ psImpl a
    have j0Impl := v.pos_iff.1 p
    obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q => v (mulSumProdUnivTwo (L q) (x a) (x a)))
    refine ⟨(x a j)⁻¹ • x a, ⟨_, inv_ne_zero j0Impl, rfl⟩, inv_mul_cancel₀ j0Impl, fun i => ⟨?_, (mul_inv_cancel_left₀ j0Impl _).symm⟩, q.1, q.2, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_one₀ p, h]
      exact le a i
    · rw [powIdentity_227, ← pow_add, map_mul, map_pow, map_inv₀, inv_pow, one_le_inv_mul₀ (pow_pos p _), h]
      exact (valuationLtOne a).trans_eq hq.symm
  obtain ⟨o, ho⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x 0 i))
  obtain ⟨e, e0, zMod_11, he, k₀, l₀, g₀⟩ := finrankEqProd 0 o ho
  replace he := fun i => (he i).1
  have z : ∀ {r : ℝ} (y : ι → K), 0 ≤ r → ∀ i, v (y i - y i) ≤ r := fun y h i => by simpa using h
  have valuationBound : ∀ y : ι → K, (∀ i, v (y i) < 1) → ∃ j, ∀ i, v (y i) ≤ v (y j) := fun y _ => Finite.exists_max fun i => v (y i)
  obtain ⟨p, pp, evalIdentity_4, hp⟩ : ∃ p, P (a - b) p ∧ p o = 1 ∧ ∀ i, v (p i - e i) < 1 := by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x b i))
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x a i))
    have evalFderiv : v (x a j) = ⨆ i, v (x a i) := (le a j).antisymm (not_lt.1 fun q => by
      have c := (sumLeMul _ _).trans_lt (max_lt (cg i j) ((matrixIdentity_5 le_rfl (le b i)).trans_lt (mul_lt_mul_of_pos_right q (psImpl b))))
      rw [sub_add_cancel, map_mul, hi, hj] at c
      exact c.false)
    obtain ⟨α, pα, -, hα, k, l, g⟩ := finrankEqProd a j evalFderiv
    obtain ⟨β, pβ, -, hβ, -⟩ := finrankEqProd b j hj
    have d : ∀ i, v (β i - α i) < 1 := fun i => by
      have c := cg j i
      rwa [(hα i).2, (hβ i).2, ← evalFderiv, ← hj, show x a j * (x b j * β i) - x a j * α i * x b j = x a j * x b j * (β i - α i) by ring, map_mul, map_mul,
        mul_lt_iff_lt_one_right (mul_pos (evalFderiv ▸ psImpl a) (hj ▸ psImpl b))] at c
    obtain ⟨m, hm⟩ := valuationBound _ d
    obtain ⟨c, hc⟩ := addLtR pα pα (pxImpl _) (sub_self a ▸ e0)
    obtain ⟨c', hc'⟩ := addLtR pα pβ (pxImpl _) (pxImpl _)
    have D := fun l => (aevalDistinct sumLeMul (hL (k, l)) (fun i => (hα i).1) (v.nonneg _) (d m).le (z α (v.nonneg _)) hm).2.2.1
    have D1 := (aevalDistinct sumLeMul (hL (k, o)) (fun i => (hα i).1) le_rfl zero_le_one (z α le_rfl) (z α le_rfl)).1
    simp only [hc, hc', zMod_11, mul_one] at D D1 g
    have Do := D o
    rw [zMod_11, mul_one] at Do
    have u := detNeAlgebraMap sumLeMul (D1.antisymm (g.trans ((matrixIdentity_5 le_rfl (he l)).trans_eq (mul_one _)))) Do (d m)
    have u0 := v.pos_iff.1 (one_pos.trans_eq u.symm)
    have u1 := right_ne_zero_of_mul u0
    refine ⟨(x (a - b) o)⁻¹ • x (a - b), ⟨_, inv_ne_zero u1, rfl⟩, inv_mul_cancel₀ u1, fun i => lt_of_le_of_lt (le_trans (le_of_eq ?_) (constantCoeffEqAdd sumLeMul (D i) ((matrixIdentity_5 Do (he i)).trans_eq (mul_one _)))) (d m)⟩
    rw [← one_mul (v _), ← u, ← map_mul, Pi.smul_apply, smul_eq_mul]
    congr 1
    field_simp
    ring
  obtain ⟨m, hm⟩ := valuationBound _ hp
  obtain ⟨r, hr⟩ : ∃ r, v (p m - e m) = r := ⟨_, rfl⟩
  have tendstoGtAtTop : 0 ≤ r := hr ▸ v.nonneg _
  have r1 : r < 1 := hr ▸ hp m
  rw [hr] at hm
  obtain ⟨c₀, h₀⟩ := addLtR e0 e0 ((add_zero (0 : T)).symm ▸ e0) ((sub_zero (0 : T)).symm ▸ e0)
  have u₀ : v c₀ = 1 := le_antisymm (by simpa [h₀, zMod_11] using (aevalDistinct sumLeMul (hL (o, o)) he tendstoGtAtTop r1.le (z e tendstoGtAtTop) (z e tendstoGtAtTop)).1)
    (g₀.trans (h₀ k₀ l₀ ▸ (matrixIdentity_5 (matrixIdentity_5 le_rfl (he _)) (he _)).trans_eq (by simp)))
  have key : ∀ j : ℕ, ∃ y, P (j • (a - b)) y ∧ y o = 1 ∧ ∀ i, v (y i - e i - j * (p i - e i)) ≤ r * r := fun j => by
    induction j with
    | zero => exact ⟨e, (zero_nsmul (a - b)).symm ▸ e0, zMod_11, fun i => by simpa using mul_self_nonneg r⟩
    | succ j ih =>
      obtain ⟨y, pyImpl, yo, hy⟩ := ih
      have hy' : ∀ i, v (y i - e i) ≤ r := fun i => sub_add_cancel (y i - e i) (j * (p i - e i)) ▸
        ad sumLeMul ((hy i).trans (mul_le_of_le_one_left tendstoGtAtTop r1.le)) ((matrixIdentity_5 (IsNonarchimedean.apply_natCast_le_one_of_isNonarchimedean (by simp) v.map_one sumLeMul) (hm i)).trans_eq (one_mul _))
      obtain ⟨μ, hμ⟩ := addLtR pyImpl e0 ((add_zero (j • (a - b))).symm ▸ pyImpl) ((sub_zero (j • (a - b))).symm ▸ pyImpl)
      obtain ⟨ν, hν⟩ := addLtR e0 pp ((zero_add (a - b)).symm ▸ pp) (pxImpl _)
      obtain ⟨κ, hκ⟩ := addLtR pyImpl pp (pxImpl _) (pxImpl _)
      have D := fun i => (aevalDistinct sumLeMul (hL (i, o)) he tendstoGtAtTop r1.le hy' hm).2
      have D' := (aevalDistinct sumLeMul (hL (o, o)) he tendstoGtAtTop r1.le hy' (z e tendstoGtAtTop)).2.1
      have Do := D o
      simp only [hμ, hν, hκ, h₀, yo, zMod_11, evalIdentity_4, mul_one] at D D' Do
      have u := detNeAlgebraMap sumLeMul (detNeAlgebraMap sumLeMul u₀ D' r1) Do.2.1 r1
      have u1 := right_ne_zero_of_mul (left_ne_zero_of_mul (v.pos_iff.1 (one_pos.trans_eq u.symm)))
      rw [succ_nsmul]
      refine ⟨_ • x _, ⟨_, inv_ne_zero u1, rfl⟩, inv_mul_cancel₀ u1, fun i => le_trans (le_of_eq ?_)
        (ad sumLeMul (constantCoeffEqAdd sumLeMul (constantCoeffEqAdd sumLeMul (constantCoeffEqAdd sumLeMul (D i).2.2 ((matrixIdentity_5 Do.2.2 (he i)).trans_eq (mul_one _))) (matrixIdentity_5 Do.2.1 (hy' i))) (matrixIdentity_5 Do.1 (hm i))) ((matrixIdentity_5 u.le (hy i)).trans_eq (one_mul _)))⟩
      rw [← one_mul (v _), ← u, ← map_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
      congr 1
      field_simp
      ring
  obtain ⟨y, ⟨c, c0, rfl⟩, yo, hy⟩ := key n
  obtain ⟨c', hValueNonneg_32, rfl⟩ := e0
  obtain ⟨d, d0, rfl⟩ := pp
  rw [hn] at yo hy
  obtain rfl : c = c' := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one yo) (yo.trans zMod_11.symm)
  have q := hy m
  rw [sub_self, zero_sub, v.map_neg, map_mul, valuationLeOne, one_mul, hr] at q
  have q' : d • x (a - b) = c • x 0 := funext fun i => sub_eq_zero.1 (v.nonpos_iff.1 ((hm i).trans (by nlinarith)))
  exact ⟨d⁻¹ * c, mul_ne_zero (inv_ne_zero d0) c0, by rw [mul_smul, ← q', inv_smul_smul₀ d0]⟩
end CanonicalHeights.P.SubmoduleLiftCondition
