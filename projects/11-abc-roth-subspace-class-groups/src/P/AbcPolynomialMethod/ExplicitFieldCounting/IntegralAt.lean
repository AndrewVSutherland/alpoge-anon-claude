import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory

namespace AbsoluteValueIsNonarchimedean_4

open Polynomial

variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

def IntegralAtImpl (p : F[X]) : Prop := ∀ n, w (p.coeff n) ≤ 1

variable {w}

theorem infinitePlaceLeLogHeight (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, w (f i) ≤ x) : w (∑ i ∈ s, f i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans (sup_le (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sumEqRange_2 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, w (f i) < x) : w (∑ i ∈ s, f i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans_lt (sup_lt_iff.2 ⟨h c (Finset.mem_insert_self c s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩)

theorem coordLeWithZero (hw : IsNonarchimedean w) (x y : F) : w (x - y) ≤ w x ⊔ w y := by
  have h := hw x (-y)
  rwa [← sub_eq_add_neg, w.map_neg] at h

theorem prodLeOne_6 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) h

theorem prodLeE (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (x y : ι → F) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ i ∈ s, w (x i) ≤ 1) (hy : ∀ i ∈ s, w (y i) ≤ 1)
    (hxy : ∀ i ∈ s, w (x i - y i) ≤ e) : w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert c s hc ih =>
    have hs : ∀ i ∈ s, i ∈ insert c s := fun i hi => Finset.mem_insert_of_mem hi
    have hc' := Finset.mem_insert_self c s
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    have key : x c * ∏ i ∈ s, x i - y c * ∏ i ∈ s, y i =
        x c * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x c - y c) * ∏ i ∈ s, y i := by ring
    rw [key]
    refine (hw _ _).trans (sup_le ?_ ?_)
    · rw [map_mul]
      calc w (x c) * w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ 1 * e :=
            mul_le_mul (hx c hc') (ih (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
              (fun i hi => hxy i (hs i hi))) (w.nonneg _) zero_le_one
        _ = e := one_mul e
    · rw [map_mul]
      calc w (x c - y c) * w (∏ i ∈ s, y i) ≤ e * 1 :=
            mul_le_mul (hxy c hc') (prodLeOne_6 s y fun i hi => hy i (hs i hi)) (w.nonneg _) he
        _ = e := mul_one e

theorem IntegralAtImpl.mul (hw : IsNonarchimedean w) {p r : F[X]} (hp : IntegralAtImpl w p)
    (hr : IntegralAtImpl w r) : IntegralAtImpl w (p * r) := by
  intro n
  rw [coeff_mul]
  refine infinitePlaceLeLogHeight hw _ _ zero_le_one fun x _ => ?_
  rw [map_mul]
  calc w (p.coeff x.1) * w (r.coeff x.2) ≤ 1 * 1 :=
        mul_le_mul (hp _) (hr _) (w.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem IntegralAtImpl.intermediateFieldGt (hw : IsNonarchimedean w) {p r : F[X]} (hp : IntegralAtImpl w p)
    (hr : IntegralAtImpl w r) : IntegralAtImpl w (p - r) := fun n => by
  rw [coeff_sub]
  exact (coordLeWithZero hw _ _).trans (sup_le (hp n) (hr n))

theorem integralAt_2 {c : F} (hc : w c ≤ 1) : IntegralAtImpl w (C c) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem integralAt : IntegralAtImpl w (X : F[X]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

theorem integralAtMemSub (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (z : ι → F)
    (hz : ∀ a, w (z a) ≤ 1) : IntegralAtImpl w (∏ a ∈ s, (X - C (z a))) := by
  refine Finset.prod_induction _ (IntegralAtImpl w) (fun p r hp hr => hp.mul hw hr) ?_
    fun a _ => integralAt.intermediateFieldGt hw (integralAt_2 (hz a))
  rw [← C_1]
  exact integralAt_2 (by simp)

variable {d : ℕ}

def univErase_20 (z γ : Fin d → F) : F[X] := ∑ b, C (γ b) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))

theorem polynomialUnivEqUnivErase (z γ : Fin d → F) (i : Fin d) : AbsoluteValueDualNumberTheory.polynomialUniv z γ i = -(univErase_20 z γ).coeff i := by
  unfold AbsoluteValueDualNumberTheory.polynomialUniv univErase_20
  rw [coeff_neg]

theorem univEqSub_4 (z : Fin d → F) (b : Fin d) :
    (∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree = d - 1 := by
  rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)]
  simp [Finset.card_erase_of_mem]

theorem univEraseEqSum (z γ : Fin d → F) : (univErase_20 z γ).coeff (d - 1) = ∑ b, γ b := by
  rw [univErase_20, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, ← univEqSub_4 z b,
    (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)).coeff_natDegree, mul_one]

theorem univEraseEqZero (z γ : Fin d → F) {n : ℕ} (hn : d ≤ n) :
    (univErase_20 z γ).coeff n = 0 := by
  rw [univErase_20, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := b.pos
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [univEqSub_4]; omega), mul_zero]

theorem integralAtUnivErase {z γ : Fin d → F} (h : ∀ i, w (AbsoluteValueDualNumberTheory.polynomialUniv z γ i) ≤ 1) :
    IntegralAtImpl w (univErase_20 z γ) := fun n => by
  by_cases hn : n < d
  · have := h ⟨n, hn⟩
    rwa [polynomialUnivEqUnivErase, w.map_neg] at this
  · rw [univEraseEqZero z γ (not_lt.1 hn)]
    simp

theorem univEraseIdentity_3 (z γ : Fin d → F) (c : F) :
    univErase_20 z (fun b => γ b * (z b - c)) =
      (X - C c) * univErase_20 z γ - C (∑ b, γ b) * ∏ a, (X - C (z a)) := by
  simp only [univErase_20, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [map_mul, map_sub]
  ring

def polynomialMvPolynomial_14 (z β : Fin d → F) (U : Finset (Fin d)) (b : Fin d) : F := β b * ∏ c ∈ U, (z b - z c)

theorem integralAtUnivErase_2 (hw : IsNonarchimedean w) {z β : Fin d → F} (hz : ∀ a, w (z a) ≤ 1)
    (hβ : IntegralAtImpl w (univErase_20 z β)) (U : Finset (Fin d)) :
    IntegralAtImpl w (univErase_20 z (polynomialMvPolynomial_14 z β U)) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : polynomialMvPolynomial_14 z β ∅ = β := funext fun b => by simp [polynomialMvPolynomial_14]
    rw [e]
    exact hβ
  | insert c U hc ih =>
    have e : polynomialMvPolynomial_14 z β (insert c U) = fun b => polynomialMvPolynomial_14 z β U b * (z b - z c) := by
      funext b
      simp only [polynomialMvPolynomial_14, Finset.prod_insert hc]
      ring
    rw [e, univEraseIdentity_3, ← univEraseEqSum]
    exact ((integralAt.intermediateFieldGt hw (integralAt_2 (hz c))).mul hw ih).intermediateFieldGt hw
      ((integralAt_2 (ih _)).mul hw (integralAtMemSub hw _ z hz))

theorem mLeAdd_8 (hw : IsNonarchimedean w) {x y : F} {m : ℝ} (hx : w x = m) (hy : w y < m) :
    m ≤ w (x + y) := by
  have h := hw (x + y) (-y)
  rw [add_neg_cancel_right, w.map_neg, hx] at h
  rcases le_sup_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 hy)

end AbsoluteValueIsNonarchimedean_4

open AbsoluteValueIsNonarchimedean_4 in
theorem notLtOnePos : AbsoluteValueDualNumberTheory.AbsoluteValueIsNonarchimedean_4 := by
  intro F _ w d q z β hw hq hn hz hs hβ a
  by_contra hlt
  have hM : q ≤ w (β a) := not_lt.1 hlt
  have hq0Impl : 0 < q := one_pos.trans hq
  have hM0Impl : 0 < w (β a) := hq0Impl.trans_le hM
  set U := Finset.univ.filter (fun c => ¬ w (z c - z a) < 1) with hU
  set N := Finset.univ.filter (fun b => w (z b - z a) < 1) with hN
  have hint : w (∑ b, polynomialMvPolynomial_14 z β U b) ≤ 1 := by
    rw [← univEraseEqSum]
    exact integralAtUnivErase_2 hw hz (integralAtUnivErase hs) U _
  have hsupp : ∑ b, polynomialMvPolynomial_14 z β U b = ∑ b ∈ N, polynomialMvPolynomial_14 z β U b := by
    rw [hN, Finset.sum_filter_of_ne]
    intro b _ hb
    by_contra hb'
    exact hb (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩) (sub_self _)))
  have hfac : w (∏ c ∈ U, (z a - z c)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : ¬ w (z c - z a) < 1 := (Finset.mem_filter.1 hc).2
    refine le_antisymm ((coordLeWithZero hw _ _).trans (sup_le (hz a) (hz c))) ?_
    rw [w.map_sub]
    exact not_lt.1 hc'
  have hErrBound : ∀ b ∈ N, w (polynomialMvPolynomial_14 z β U b - β a * ∏ c ∈ U, (z a - z c)) < w (β a) := by
    intro b hb
    have hb' : w (z b - z a) < 1 := (Finset.mem_filter.1 hb).2
    have split : polynomialMvPolynomial_14 z β U b - β a * ∏ c ∈ U, (z a - z c) =
        (β b - β a) * ∏ c ∈ U, (z b - z c) +
          β a * (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) := by
      simp only [polynomialMvPolynomial_14]
      ring
    rw [split]
    refine (hw _ _).trans_lt (sup_lt_iff.2 ⟨?_, ?_⟩)
    · rw [map_mul]
      calc w (β b - β a) * w (∏ c ∈ U, (z b - z c)) ≤ w (β b - β a) * 1 :=
            mul_le_mul_of_nonneg_left (prodLeOne_6 _ _ fun c _ =>
              (coordLeWithZero hw _ _).trans (sup_le (hz b) (hz c))) (w.nonneg _)
        _ = w (β b - β a) := mul_one _
        _ ≤ q * w (z b - z a) := hβ b a
        _ < q := mul_lt_of_lt_one_right hq0Impl hb'
        _ ≤ w (β a) := hM
    · rw [map_mul]
      have hd : w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (z b - z a) :=
        prodLeE hw U _ _ (w.nonneg _)
          (fun c _ => (coordLeWithZero hw _ _).trans (sup_le (hz b) (hz c)))
          (fun c _ => (coordLeWithZero hw _ _).trans (sup_le (hz a) (hz c)))
          (fun c _ => by rw [sub_sub_sub_cancel_right])
      calc w (β a) * w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (β a) * w (z b - z a) :=
            mul_le_mul_of_nonneg_left hd (w.nonneg _)
        _ < w (β a) * 1 := mul_lt_mul_of_pos_left hb' hM0Impl
        _ = w (β a) := mul_one _
  have haN : a ∈ N := by simp [hN]
  have hcard : w (N.card : F) = 1 :=
    hn _ (Finset.card_pos.2 ⟨a, haN⟩) ((Finset.card_filter_le _ _).trans (by simp))
  have hsplit : ∑ b ∈ N, polynomialMvPolynomial_14 z β U b = (N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (polynomialMvPolynomial_14 z β U b - β a * ∏ c ∈ U, (z a - z c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hmainImpl : w (β a) ≤ w (∑ b, polynomialMvPolynomial_14 z β U b) := by
    rw [hsupp, hsplit]
    refine mLeAdd_8 hw ?_ (sumEqRange_2 hw _ _ hM0Impl hErrBound)
    rw [map_mul, map_mul, hcard, hfac, one_mul, mul_one]
  linarith

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory
