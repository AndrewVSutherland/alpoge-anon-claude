import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inductionOnEmpty_2 : FamIndepCondition_4 := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.aevalEqAlgebraMap
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, f4, -, pairIdentity_2⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • aMemB Ω s - ∑ y ∈ Y, Finsupp.single y 1 : EqnLocallyOpensToBaseData Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : pImpl Ω (n • aMemB Ω s - ∑ y ∈ Y, Finsupp.single y 1 : EqnLocallyOpensToBaseData Ω F) ≤ pImpl Ω (n • aMemB Ω s) :=
    withZeroExpLeExpLe hC.placeCondition (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • aMemB Ω s - ∑ y ∈ Y, Finsupp.single y 1 : EqnLocallyOpensToBaseData Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.aevalIffNeZero hC.ratFunc_3)
  have ho : ∀ j φ, y.oneLeFinrank j (φ / y.aevalIff_4 ^ (n * low s y)) ↔ y.oneLeFinrank (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [PlaceImpl.oneLeFinrank]
    rw [y.valuationIdentityIff h, y.valuationIdentityIff (div_ne_zero h hp), y.valuationIdentityIdentity_2 hC.unfoldVAdd h hp,
      y.valuationIdentityIdentity hC.unfoldVAdd (y.aevalIffNeZero hC.ratFunc_3), y.evalIdentity_6 hC.ratFunc_3, hE]
    omega
  have hr : ∀ φ ∈ pImpl Ω E, y.oneLeFinrank 0 (φ / y.aevalIff_4 ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.placeCondition Ω F _ _).1 h y)
  let μ₀ : pImpl Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.aevalIff_4 ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.algebraMapIdentity_12 hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ pImpl Ω E, μ φ = y.val (φ / y.aevalIff_4 ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : pImpl Ω E ⊓ LinearMap.ker μ = pImpl Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.iffAlgebraMap hC (hr φ h1), ho] at h2
      refine (hC.placeCondition Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.placeCondition Ω F _ _).1 h1 x
    · intro h
      have h1 := withZeroExpLeExpLe hC.placeCondition (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.iffAlgebraMap hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.placeCondition Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ pImpl Ω E, μ v ≠ 0
  · have hm := (detLogGt hF ht hs0 y).algebraMapInProof_6 (k.meanInProof ht) (-n)
    have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s y b.1 ^ n)⁻¹) = fun b => -n * logLeNatAbs (detLog s y b.1) :=
      funext fun b => by rw [logInvEq, subEqCard_2, neg_mul]
    have := ((k.heightInProof_5 L Ω t ht F _ _ μ (fun b => (detLog s y b.1 ^ n)⁻¹)
      ((k.spanRange_3.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (f4 b))).2 (e ▸ hm.1)).1 fun b v hvImpl => by
        rw [hμ' v hvImpl, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (f4 b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle hvImpl)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v hvImpl => by_contra fun h' => h ⟨v, hvImpl, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pairIdentity_2
    linarith

end Arithmetic.Parshin.Inter
