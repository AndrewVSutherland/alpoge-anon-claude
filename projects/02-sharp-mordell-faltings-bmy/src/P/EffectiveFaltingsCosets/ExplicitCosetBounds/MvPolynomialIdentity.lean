module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ValuationConditionFramesCondition
open MvPolynomial Arithmetic.V.EffectiveForm

variable {K K₀ ι : Type} [Field K] [Field K₀]

section Values
variable (z : Arithmetic.V.PointImpl K K₀) {x y : K}

private lemma pointEq (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  unfold Arithmetic.V.PointImpl.val
  rw [dif_pos hx]

private lemma addNePadicValRat (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma algebraMapInProof_2 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma mapNegNegMemEq (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [pointEq z (neg_mem hx), pointEq z hx]
  exact map_neg z.φ ⟨x, hx⟩

private lemma valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z (one_mem z.A)]
  exact map_one z.φ

private lemma padicValIntIdentity (n : ℤ) : z.val (n : K) = n := by
  rw [pointEq z (intCast_mem z.A n),
    show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from Subtype.ext (by simp)]
  exact map_intCast z.φ n

private lemma eqOrNeInvZeroEq (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (hvImpl : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hvImpl (valueEqZero_2 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← algebraMapInProof_2 z hx hi, mul_inv_cancel₀ hx0, valuationEqOne z]

end Values

section Compatible
variable [CharZero K] [CharZero K₀]

private def OnFunFuncCondition (z : Arithmetic.V.PointImpl K K₀) (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀) (x : K) : Prop :=
  x ∈ z.A ∧ D x ∈ z.A ∧ z.val (D x) = D₀ (z.val x)

variable {z : Arithmetic.V.PointImpl K K₀} {D : Derivation ℚ K K} {D₀ : Derivation ℚ K₀ K₀} {x y : K}

private lemma OnFunFuncCondition.add (hx : OnFunFuncCondition z D D₀ x) (hy : OnFunFuncCondition z D D₀ y) :
    OnFunFuncCondition z D D₀ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, ?_, ?_⟩
  · rw [map_add]
    exact add_mem hx.2.1 hy.2.1
  · rw [map_add, addNePadicValRat z hx.2.1 hy.2.1, addNePadicValRat z hx.1 hy.1, map_add, hx.2.2, hy.2.2]

private lemma OnFunFuncCondition.mul (hx : OnFunFuncCondition z D D₀ x) (hy : OnFunFuncCondition z D D₀ y) :
    OnFunFuncCondition z D D₀ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, ?_, ?_⟩
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul, addNePadicValRat z (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1),
      algebraMapInProof_2 z hx.1 hy.2.1, algebraMapInProof_2 z hy.1 hx.2.1, algebraMapInProof_2 z hx.1 hy.1, D₀.leibniz, smul_eq_mul, smul_eq_mul,
      hx.2.2, hy.2.2]

private lemma intCastMemMapIntCast (n : ℤ) : OnFunFuncCondition z D D₀ (n : K) := by
  refine ⟨intCast_mem z.A n, ?_, ?_⟩
  · rw [D.map_intCast]
    exact zero_mem z.A
  · rw [D.map_intCast, valueEqZero_2 z, padicValIntIdentity z, D₀.map_intCast]

private lemma OnFunFuncCondition.fderivIdentity (hx : OnFunFuncCondition z D D₀ x) (hi : x⁻¹ ∈ z.A) (hvImpl : z.val x ≠ 0) :
    OnFunFuncCondition z D D₀ x⁻¹ := by
  have hD : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by rw [D.leibniz_inv, smul_eq_mul, sq, neg_mul]
  have hm : x⁻¹ * x⁻¹ * D x ∈ z.A := mul_mem (mul_mem hi hi) hx.2.1
  refine ⟨hi, ?_, ?_⟩
  · rw [hD]
    exact neg_mem hm
  · rw [hD, mapNegNegMemEq z hm, algebraMapInProof_2 z (mul_mem hi hi) hx.2.1, algebraMapInProof_2 z hi hi, eqOrNeInvZeroEq z hx.1 hi hvImpl, hx.2.2,
      D₀.leibniz_inv, smul_eq_mul, sq, neg_mul]

private lemma aevalInProof_37 (W : ι → K) (hW : ∀ i, OnFunFuncCondition z D D₀ (W i)) (p : MvPolynomial ι ℤ) :
    OnFunFuncCondition z D D₀ (aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCastMemMapIntCast c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hW i)

end Compatible

section denInProof_15
variable (W : ι → K) (w : ι → K₀) (h : Specialises W w)

include h in
private lemma mvPolynomialNeZero {q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) : aeval W q ≠ 0 :=
  fun h0 => hq (h q h0)

include h in
private lemma aevalIdentity_471 {p q p' q' : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0)
    (hq' : aeval w q' ≠ 0) (he : aeval W p / aeval W q = aeval W p' / aeval W q') :
    aeval w p / aeval w q = aeval w p' / aeval w q' := by
  rw [div_eq_div_iff (mvPolynomialNeZero W w h hq) (mvPolynomialNeZero W w h hq')] at he
  rw [div_eq_div_iff hq hq']
  have h0 : aeval W (p * q' - p' * q) = 0 := by rw [map_sub, map_mul, map_mul, he, sub_self]
  have h1 := h _ h0
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at h1

private def subringInProof_388 : Subring K where
  carrier := {x | ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [div_add_div _ _ (mvPolynomialNeZero W w h hq) (mvPolynomialNeZero W w h hq'), map_add, map_mul, map_mul,
        map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
private def mvPolynomialAeval_58 (x : K) : K₀ :=
  if hx : ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q then
    aeval w hx.choose / aeval w hx.choose_spec.choose else 0

include h in
private lemma aevalIdentity_831 {p q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) :
    mvPolynomialAeval_58 W w (aeval W p / aeval W q) = aeval w p / aeval w q := by
  have hx : ∃ p' q' : MvPolynomial ι ℤ, aeval w q' ≠ 0 ∧ aeval W p / aeval W q = aeval W p' / aeval W q' :=
    ⟨p, q, hq, rfl⟩
  rw [mvPolynomialAeval_58, dif_pos hx]
  exact aevalIdentity_471 W w h hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2.symm

private lemma aevalMemSubring_5 (p : MvPolynomial ι ℤ) : aeval W p ∈ subringInProof_388 W w h :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

private def subringInProof_333 : subringInProof_388 W w h →+* K₀ where
  toFun x := mvPolynomialAeval_58 W w x
  map_one' := by
    have := aevalIdentity_831 W w h (p := 1) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_zero' := by
    have := aevalIdentity_831 W w h (p := 0) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show mvPolynomialAeval_58 W w (aeval W p / aeval W q * (aeval W p' / aeval W q')) =
      mvPolynomialAeval_58 W w (aeval W p / aeval W q) * mvPolynomialAeval_58 W w (aeval W p' / aeval W q')
    rw [div_mul_div_comm, ← map_mul (aeval W) p p', ← map_mul (aeval W) q q', aevalIdentity_831 W w h hm,
      aevalIdentity_831 W w h hq, aevalIdentity_831 W w h hq', map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show mvPolynomialAeval_58 W w (aeval W p / aeval W q + aeval W p' / aeval W q') =
      mvPolynomialAeval_58 W w (aeval W p / aeval W q) + mvPolynomialAeval_58 W w (aeval W p' / aeval W q')
    rw [div_add_div _ _ (mvPolynomialNeZero W w h hq) (mvPolynomialNeZero W w h hq'), ← map_mul (aeval W) p q',
      ← map_mul (aeval W) q p', ← map_add (aeval W) (p * q') (q * p'), ← map_mul (aeval W) q q',
      aevalIdentity_831 W w h hm, aevalIdentity_831 W w h hq, aevalIdentity_831 W w h hq',
      div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

private def arithmeticPoint_2 : Arithmetic.V.PointImpl K K₀ := ⟨subringInProof_388 W w h, subringInProof_333 W w h⟩

private lemma arithmeticPointIdentity {x : K} (hx : x ∈ subringInProof_388 W w h) :
    (arithmeticPoint_2 W w h).val x = mvPolynomialAeval_58 W w x :=
  pointEq (arithmeticPoint_2 W w h) (x := x) hx

private lemma arithmeticPointEqAeval (p : MvPolynomial ι ℤ) :
    (arithmeticPoint_2 W w h).val (aeval W p) = aeval w p := by
  rw [arithmeticPointIdentity W w h (aevalMemSubring_5 W w h p)]
  simpa using aevalIdentity_831 W w h (p := p) (q := 1) (by rw [map_one]; exact one_ne_zero)

end denInProof_15

theorem mvPolynomialIdentity_10 {K K₀ ι : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [Fintype ι] (W : ι → K)
    (w : ι → K₀) (h : Specialises W w) :
    ∃ z : Arithmetic.V.PointImpl K K₀,
      (∀ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 →
        aeval W p / aeval W q ∈ z.A ∧ z.val (aeval W p / aeval W q) = aeval w p / aeval w q) ∧
      ∀ (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀), (∀ i, D (W i) ∈ z.A ∧ z.val (D (W i)) = D₀ (w i)) →
        ∀ a ∈ z.A, D a ∈ z.A ∧ z.val (D a) = D₀ (z.val a) := by
  refine ⟨arithmeticPoint_2 W w h, fun p q hq => ⟨⟨p, q, hq, rfl⟩, ?_⟩, fun D D₀ hD a ha => ?_⟩
  · rw [arithmeticPointIdentity W w h ⟨p, q, hq, rfl⟩]
    exact aevalIdentity_831 W w h hq
  · have coeffReverse : ∀ i, W i ∈ (arithmeticPoint_2 W w h).A ∧ (arithmeticPoint_2 W w h).val (W i) = w i := by
      intro i
      have h1 := aevalMemSubring_5 W w h (X i)
      have h2 := arithmeticPointEqAeval W w h (X i)
      simp only [aeval_X] at h1 h2
      exact ⟨h1, h2⟩
    have hW : ∀ i, OnFunFuncCondition (arithmeticPoint_2 W w h) D D₀ (W i) := fun i =>
      ⟨(coeffReverse i).1, (hD i).1, by rw [(hD i).2, (coeffReverse i).2]⟩
    obtain ⟨p, q, hq, rfl⟩ := ha
    have hi : (aeval W q)⁻¹ ∈ (arithmeticPoint_2 W w h).A := ⟨1, q, hq, by rw [map_one, one_div]⟩
    have hvImpl : (arithmeticPoint_2 W w h).val (aeval W q) ≠ 0 := by
      rw [arithmeticPointEqAeval W w h q]
      exact hq
    have hc := (aevalInProof_37 W hW p).mul ((aevalInProof_37 W hW q).fderivIdentity hi hvImpl)
    rw [← div_eq_mul_inv] at hc
    exact hc.2

end Corollaries.LogCotangent.ValuationConditionFramesCondition

