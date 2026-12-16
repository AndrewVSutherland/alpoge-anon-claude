import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.ValuationSubringIntermediateField

open Module FunctionFieldCurves
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem dIdentity_16 {ι : Type} [Fintype ι] (s : ι → F) (D : EqnLocallyOpensToBaseData Ω F)
    (hgeImpl : ∀ (P : PlaceImpl Ω F) i, P.oneLeFinrank (-(D P)) (s i))
    (hex : ∀ P : PlaceImpl Ω F, ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) ≤ -(D P)) : aMemB Ω s = D := by
  have hlowImpl : ∀ P : PlaceImpl Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases hgeImpl P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases hgeImpl P i with h | h
      · exact absurd h hi
      · exact h
  have hfunImpl : (fun P => -low s P) = ⇑D := by
    funext P
    rw [hlowImpl P, neg_neg]
  unfold aMemB
  rw [hfunImpl]
  ext P
  exact EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem valuationIdentityEqToFinset (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.valuationIdentity a = P.valuationIdentity b := by
  have h1 := (valuationIffValuationIdentity hC P hb).1 h.le
  have h2 := (valuationIffValuationIdentity hC P ha).1 h.ge
  rw [P.valuationIdentityIff ha] at h1
  rw [P.valuationIdentityIff hb] at h2
  omega

theorem sqrtBound (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.valuationIdentity w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.valuationIdentity (g i) = e) ∧ ∀ i ∈ d, P.oneLeFinrank e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have hordImpl := valuationIdentityEqToFinset hC P (pow_ne_zero 3 hj0) hw h
  rw [P.orderIdentity_3 hC.unfoldVAdd hj0, hwe] at hordImpl
  have hje : P.valuationIdentity (g j) = e := by push_cast at hordImpl; omega
  refine ⟨⟨j, hj, hj0, hje⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← hje]
  exact (valuationIffValuationIdentity hC P hj0).1 hle

theorem evalEqZero_3 (hC : CardInjectiveSupportMonomialPrimes) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : EqnLocallyOpensToBaseData Ω F)
    (hP : ∀ P : PlaceImpl Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.valuationIdentity (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.oneLeFinrank (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ aMemB Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ pImpl Ω (m • K + 0) := by
  have : Infinite (PlaceImpl Ω F) := hC.ratFunc_8 Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (PlaceImpl Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, hi0Impl, -⟩ := (hP P₀).1
    intro h
    exact hi0Impl (congrFun h ⟨i, hi⟩)
  · apply dIdentity_16
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, hi0Impl, inlInProof_59⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, hi0Impl, by simp [inlInProof_59]⟩
  · intro i hi
    rw [hC.placeCondition]
    intro P
    simpa using (hP P).2 i hi

theorem oneStrictBound_7 {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : FieldPointAbsoluteValueStrictData L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, logLeNatAbs (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, logLeNatAbs])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, logLeNatAbs])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [IrreducibleSubmoduleCondition Ω F] in
theorem algebraicClosureLePow (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : FieldPointAbsoluteValueStrictData L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ sSupInProof X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := oneStrictBound_7 b
  by_cases hB : BddAbove {s | ∃ w z, ContinuousOnPtsCondition b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold sSupInProof
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold sSupInProof
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem valuationIdentityMemMul (k : SchemeBranchSmoothCurveIntegralData) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : ElimInrCondition L t)
    (hg : 2 ≤ genusImpl Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : ValuationSubringValuationIdentity L t X l m) (P : PlaceImpl Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.valuationIdentity q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.oneLeFinrank (-(3 * X.K P)) q := by
  have hC := k.aevalEqAlgebraMap
  obtain ⟨b, -⟩ := existsMeanFinite k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : PlaceImpl Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have hgeImpl : ∀ q ∈ l, P.oneLeFinrank (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.placeCondition Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, hgeImpl⟩
  set E : EqnLocallyOpensToBaseData Ω F := (3 : ℤ) • X.K + 0 with hBallIdentity_2
  have hdegImpl : 2 * (genusImpl Ω F : ℤ) ≤ E.asIdealEqP := by
    have hK := hC.ratFunc_7 Ω F X
    have h0 : (0 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = 0 := by simp [EqnLocallyOpensToBaseData.asIdealEqP]
    rw [hBallIdentity_2, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hK, h0]
    have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.ratFunc_14 Ω F E P hdegImpl
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hNeInProof : pImpl Ω (E - Finsupp.single P 1) ≠ pImpl Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, hdescInProof_2, mvPolynomialInProof_37⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (withZeroExpLeExpLe hC.placeCondition hle) hNeInProof)
  have hAddEqBy_229 : ¬ P.oneLeFinrank (-(E P) + 1) v := by
    intro h
    apply mvPolynomialInProof_37
    rw [hC.placeCondition]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : EqnLocallyOpensToBaseData Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : EqnLocallyOpensToBaseData Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.placeCondition Ω F E v).1 hdescInProof_2 Q
  have hv0Impl : v ≠ 0 := fun h => hAddEqBy_229 (Or.inl h)
  have hValuationIdentityIdentity_14 : P.valuationIdentity v ≤ -(E P) := by
    rw [P.valuationIdentityIff hv0Impl] at hAddEqBy_229
    omega
  obtain ⟨c, hc0, hcnImpl⟩ := algebraicClosureLePow X 3 b v
  have hcvImpl : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c hdescInProof_2
  obtain ⟨isAdicCompleteIdeal, -, hsum⟩ := (hl b).2 (c • v) hcvImpl (hcnImpl.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hallImpl : ∀ q ∈ l, P.oneLeFinrank (-(3 * X.K P) + 1) (isAdicCompleteIdeal q • q) := by
    intro q hq
    have hq1Impl : P.oneLeFinrank (-(3 * X.K P) + 1) q := by
      by_cases hq0Impl : q = 0
      · exact Or.inl hq0Impl
      · have h1 := hgeImpl q hq
        rw [P.valuationIdentityIff hq0Impl] at h1 ⊢
        have h2 := hno q hq hq0Impl
        omega
    rw [Algebra.smul_def]
    simpa using P.algebraMapInProof_3 hC.unfoldVAdd (P.algebraMapInProof_4 hC.ratFunc (isAdicCompleteIdeal q)) hq1Impl
  have hs := P.sumMembership hC.addValuationWithTop l _ _ hallImpl
  rw [← hsum, Algebra.smul_def, P.valuationIdentityIff (mul_ne_zero ((map_ne_zero _).2 hc0) hv0Impl),
    P.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc hc0] at hs
  rw [hE] at hValuationIdentityIdentity_14
  omega

end Arithmetic.Parshin.CanonicalClassInequality.ValuationSubringIntermediateField

namespace Arithmetic.Parshin.CanonicalClassInequality

open FunctionFieldCurves ValuationSubringIntermediateField

theorem unfoldCan : ArithmeticCondition_214 := by
  unfold ArithmeticCondition_214 ValuationSubringIntermediateField GenusExtCondition
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.aevalEqAlgebraMap
  have hcan := valuationIdentityMemMul k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := evalEqZero_3 hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have hOverBound : ∀ P : PlaceImpl Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.valuationIdentity i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.oneLeFinrank (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.valuationIdentity i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.oneLeFinrank (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, hq0Impl, hQMembership_3⟩, hgeImpl⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (valuationIffValuationIdentity hC P hq0Impl).2 (by rw [hQMembership_3]; exact hgeImpl q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨hsuImpl, hsg, -⟩ := hA.sec P.R P.hAlgebraMapMemR
    rw [hsup, ← map_pow] at hsuImpl hsg
    refine ⟨sqrtBound hC P d ExplicitConstantsFormCarrier.s (pow_ne_zero n hq0Impl) _ ?_ hsuImpl,
      sqrtBound hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) hq0Impl) _ ?_ hsg⟩
    · rw [P.orderIdentity_3 hC.unfoldVAdd hq0Impl, hQMembership_3]
      ring
    · rw [P.orderIdentity_3 hC.unfoldVAdd hq0Impl, hQMembership_3]
      push_cast
      ring
  obtain ⟨hs1, hs2Impl⟩ := evalEqZero_3 hC ExplicitConstantsFormCarrier.s d n E.X.K fun P => (hOverBound P).1
  obtain ⟨hg1, hg2⟩ := evalEqZero_3 hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (hOverBound P).2
  exact ⟨hs1, hg1, fun i hi => ⟨hs2Impl i hi, hg2 i hi⟩⟩

end Arithmetic.Parshin.CanonicalClassInequality
