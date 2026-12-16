module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IntermediateFieldGt
public import P.EllipticGaloisImages.WeierstrassAffinePoints.XRepAffine

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma xRepConditionToAffine : XRepCondition_2 val (0 : W.toAffine.Point) := Or.inl rfl

private lemma XRepCondition_2.neg' (hW : ValuationWithZeroMultiplicativeData val W) {T : W.toAffine.Point}
    (hT : XRepCondition_2 val T) : XRepCondition_2 val (-T) := by
  classical
  simpa using XRepCondition_2.intermediateFieldGt hW xRepConditionToAffine hT

open Classical in
private lemma XRepCondition_2.add' (hW : ValuationWithZeroMultiplicativeData val W) {S T : W.toAffine.Point}
    (hS : XRepCondition_2 val S) (hT : XRepCondition_2 val T) :
    XRepCondition_2 val (S + T) := by
  simpa using XRepCondition_2.intermediateFieldGt hW hS (XRepCondition_2.neg' hW hT)

open Classical in
private lemma XRepCondition_2.xRepCondition_2 (hW : ValuationWithZeroMultiplicativeData val W) {T : W.toAffine.Point}
    (hT : XRepCondition_2 val T) (n : ℕ) : XRepCondition_2 val (n • T) := by
  induction n with
  | zero => simpa using (xRepConditionToAffine : XRepCondition_2 val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using XRepCondition_2.add' hW ih hT

open Classical in
private lemma xRepCondition_3 (hW : ValuationWithZeroMultiplicativeData val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : XRepCondition_2 val (e (d • a))) : XRepCondition_2 val (e a) := by
  have hk := XRepCondition_2.xRepCondition_2 hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem xRepCondition (hW : ValuationWithZeroMultiplicativeData val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2Impl : c ≠ -1)
    (hcongrImpl : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → XRepCondition_2 val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [XRepCondition_2, not_or, not_lt] at hk'
  obtain ⟨hSingleIdentityDivisibility, hx1⟩ := hk'
  have hNeInProof : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (hcongrImpl a hx1).le hx1)
  have hOneLeC_3 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hC2NeNonZeroDivisors : c + 1 ≠ 0 := fun h => hc2Impl (eq_neg_of_add_eq_zero_left h)
  rcases xRepAffine_2 hW (hNeInProof _ hca) hSingleIdentityDivisibility hx2 hx1 (hcongrImpl a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (xRepCondition_3 hW e hC2NeNonZeroDivisors h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (xRepCondition_3 hW e hOneLeC_3 h)

end Corollaries
