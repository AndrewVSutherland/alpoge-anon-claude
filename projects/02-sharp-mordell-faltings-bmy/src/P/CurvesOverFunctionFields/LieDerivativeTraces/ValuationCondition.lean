import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module LieDerivativeTraces
open scoped Classical

namespace FamilySingleNonnegTheory

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finsuppEqMul (x : PlaceImpl k F) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single x (1 : ℤ) : EqnLocallyOpensToBaseData k F) = 1 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_single_index rfl]

theorem degreeNonneg {E : EqnLocallyOpensToBaseData k F} (hE : 0 ≤ E) : 0 ≤ E.asIdealEqP :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [IrreducibleSubmoduleCondition k F]

theorem finrankBound_104 (hC : CardInjectiveSupportMonomialPrimes) (Φ : Frame k F) (D : EqnLocallyOpensToBaseData k F) (x : PlaceImpl k F) :
    finrank k (pImpl k D) ≤ finrank k (pImpl k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.saturationInProof k F Φ D
  have h2 := hC.saturationInProof k F Φ (D - Finsupp.single x 1)
  have hd : EqnLocallyOpensToBaseData.asIdealEqP (D - Finsupp.single x 1) = D.asIdealEqP - 1 := by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, finsuppEqMul]
  have hle : pImpl k (Φ.K - D) ≤ pImpl k (Φ.K - (D - Finsupp.single x 1)) := by
    apply withZeroExpLeExpLe (k := k) (F := F) hC.placeCondition
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.ratFunc_5 k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {t : Ω}

def ValuationCondition (C : MvPolynomialDenCondition L F t) (η : ℝ) (E : EqnLocallyOpensToBaseData Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.asIdealEqP * η - c ≤ ringHomEqSupport C n 0 - ringHomEqSupport C n E ∧
    (0 ≤ η → ∀ a ≥ c, FinrankIntegralIdentityCondition (C.ν n) (C.X.R n (-E)) a → FinrankIntegralIdentityCondition (C.ν n) (C.X.R n 0) a)

omit [IrreducibleSubmoduleCondition Ω F] in
theorem algebIdentity_2 (C : MvPolynomialDenCondition L F t) (η : ℝ) : ValuationCondition C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [EqnLocallyOpensToBaseData.asIdealEqP], fun _ _ _ h => by simpa using h⟩⟩

theorem valuationConditionFinsupp_2 (hC : CardInjectiveSupportMonomialPrimes) (hA : NormValuationMeanVData) (familyInProof_4 : SubmoduleIntegralIdentityCondition) (hB : ElimInrCondition L t)
    (C : MvPolynomialDenCondition L F t) (hBuImpl : ∀ n ≥ (2 : ℤ), SubmoduleSpanCondition_2 (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : EqnLocallyOpensToBaseData Ω F} (hE : 0 ≤ E) (x : PlaceImpl Ω F)
    (hsdImpl : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ ringHomEqSupport C n E - ringHomEqSupport C n (E + Finsupp.single x 1))
    (hg : ValuationCondition C η E) : ValuationCondition C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, hEImpl⟩ := hg
  obtain ⟨c', n₁, hs⟩ := hsdImpl
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have hn0Impl : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ hn0Impl
  obtain ⟨i1Impl, i2Impl⟩ := hEImpl n hn0Impl
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have hAddBound_20 : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have hdegImpl : EqnLocallyOpensToBaseData.asIdealEqP (E + Finsupp.single x 1) = E.asIdealEqP + 1 := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, finsuppEqMul]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => i2Impl hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [hdegImpl]
    push_cast
    nlinarith
  ·
    set D : EqnLocallyOpensToBaseData Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = pImpl Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = pImpl Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : pImpl Ω (D - Finsupp.single x 1) ≤ pImpl Ω D := by
      apply withZeroExpLeExpLe (k := Ω) (F := F) hC.placeCondition
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have hle0 : pImpl Ω D ≤ C.X.R n 0 := by
      apply withZeroExpLeExpLe (k := Ω) (F := F) hC.placeCondition
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := finrankBound_104 hC C.X D x
    have hfin : FiniteDimensional Ω (pImpl Ω D) := hC.ratFunc_5 Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (pImpl Ω (D - Finsupp.single x 1)) = finrank Ω (pImpl Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have gam_3 := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (hBuImpl n hn2) hle0
      refine (familyInProof_4 L Ω t hB F (C.ν n) _ a gam_3).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ ringHomEqSupport C n E - ringHomEqSupport C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : ringHomEqSupport C n E = integralIdentity_2 (C.ν n) (pImpl Ω D) := rfl
      have e2 : ringHomEqSupport C n (E + Finsupp.single x 1) = integralIdentity_2 (C.ν n) (pImpl Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem degreeBoundInProof_5 {k F : Type} [Field k] [Field F] [Algebra k F] {E : EqnLocallyOpensToBaseData k F} (hE : 0 ≤ E)
    (x : PlaceImpl k F) : E x ≤ E.asIdealEqP := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact degreeNonneg hE

theorem valuationCondition_2 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    {t : Ω} (hC : CardInjectiveSupportMonomialPrimes) (hA : NormValuationMeanVData) (familyInProof_4 : SubmoduleIntegralIdentityCondition) (hB : ElimInrCondition L t) (C : MvPolynomialDenCondition L F t)
    (hBuImpl : ∀ n ≥ (2 : ℤ), SubmoduleSpanCondition_2 (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, ArithmeticHeightCondition C x h → η ≤ h)
    (familyInProof_3 : ∀ x, ∃ h, ArithmeticHeightCondition C x h)
    (numInProof_5 : ∀ x h, ArithmeticHeightCondition C x h → ∀ E ≥ (0 : EqnLocallyOpensToBaseData Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ ringHomEqSupport C n E - ringHomEqSupport C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : EqnLocallyOpensToBaseData Ω F), ValuationCondition C η E := by
  suffices H : ∀ m : ℕ, ∀ E : EqnLocallyOpensToBaseData Ω F, 0 ≤ E → E.asIdealEqP = m → ValuationCondition C η E by
    intro E hE
    exact H E.asIdealEqP.toNat E hE (by have := degreeNonneg hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := degreeBoundInProof_5 hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact algebIdentity_2 C η
  | succ m ih =>
    intro E hE hd
    have hNeInProof : E ≠ 0 := by
      rintro rfl
      simp [EqnLocallyOpensToBaseData.asIdealEqP] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hNeInProof
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have distInProof_12 : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : EqnLocallyOpensToBaseData.asIdealEqP (E - Finsupp.single x 1) = m := by
      rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, finsuppEqMul, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := familyInProof_3 x
    have := valuationConditionFinsupp_2 hC hA familyInProof_4 hB C hBuImpl (hη x h hh) distInProof_12 x (numInProof_5 x h hh _ distInProof_12) (ih _ distInProof_12 hd₀)
    rwa [sub_add_cancel] at this

end FamilySingleNonnegTheory

theorem elimInr_19 : MatrixBaseCondition := by
  intro hC hA hBuImpl familyInProof_4 familyInProof_3 numInProof_5 L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := FamilySingleNonnegTheory.valuationCondition_2 hC hA familyInProof_4 hB C (fun n hn => (hBuImpl L Ω F t hB hg C n hn).1) hη
    (familyInProof_3 L Ω F t hB hg C) (numInProof_5 L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end Arithmetic.FunctionFieldCurves.Height
