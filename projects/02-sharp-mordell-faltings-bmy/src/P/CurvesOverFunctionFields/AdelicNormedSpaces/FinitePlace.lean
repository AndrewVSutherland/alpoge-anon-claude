import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField
open scoped NNReal

namespace LiftInjNonnegNegIffTheory

theorem valueNonneg_5 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ logLeNatAbs x := by
  simp only [logLeNatAbs, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem valueNeg {x : ℝ≥0} (h : 1 < x) : logLeNatAbs x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [logLeNatAbs]
  linarith

theorem xLtOne_3 {x : ℝ≥0} (h : 0 < logLeNatAbs x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [logLeNatAbs] at h
  linarith

theorem xEqY_22 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) : x = y := by
  simp only [logLeNatAbs, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem powEqMul_6 (x : ℝ≥0) (n : ℤ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  simp only [logLeNatAbs, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem valuationEqWithZero {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F) : P.valuationIdentity 0 = 0 := by
  unfold PlaceImpl.valuationIdentity
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold PlaceImpl.sSupIsLocalRing
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem orderIff_2 (N : GenElimCondition L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem tMemE (N : GenElimCondition L t) : t ∈ N.1 :=
  orderIff_2 N (mem_adjoin_simple_self L t)

theorem algebraMapMembership_46 (N : GenElimCondition L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (tMemE N) (orderIff_2 N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem algebraMapLeOne_8 (b : FieldPointAbsoluteValueStrictData L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem valueNonneg_427 (b : FieldPointAbsoluteValueStrictData L t) (c : L) (h : 0 < logLeNatAbs (b.1 (t - algebraMap L Ω c))) :
    0 ≤ logLeNatAbs (b.1 t) := by
  apply valueNonneg_5
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (xLtOne_3 h).le (algebraMapLeOne_8 b c)

theorem algebraMapIdentity_26 (b : FieldPointAbsoluteValueStrictData L t) {c c' : L} (h : 0 < logLeNatAbs (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < logLeNatAbs (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra hNeInProof
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hNeInProof))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (xLtOne_3 h) (xLtOne_3 h')
  exact h2.ne h1

theorem valueNeg_8 (b : FieldPointAbsoluteValueStrictData L t) (N : GenElimCondition L t) : ∃ w ∈ N.1, logLeNatAbs (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, tMemE N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (algebraMapMembership_46 N c), ?_⟩
    rw [map_inv₀, logInvEq, hc]
    norm_num

def finitePlace_3 (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : PlaceImpl L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  hAlgebraMapMemR c := algebraMapLeOne_8 b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := valueNeg_8 b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (valueNonneg_5 hle).not_gt hlt

theorem finitePlaceIff_4 (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (a : N.1) :
    a ∈ (finitePlace_3 N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem adjoinSimpleGen_4 (cl : CardInjectiveSupportMonomialPrimes) (hb : ElimInrCondition L t) (N : GenElimCondition L t) : IrreducibleSubmoduleCondition L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : IrreducibleSubmoduleCondition L L⟮t⟯ := ⟨hb.isAlgClosedInProof_2, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.ratFunc_31 L L⟮t⟯ N.1

theorem finitePlaceIdentity_14 (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] (b : FieldPointAbsoluteValueStrictData L t) (a : N.1)
    (ha : a ≠ 0) : logLeNatAbs (b.1 a) = (finitePlace_3 N b).valuationIdentity a * logLeNatAbs (b.1 (finitePlace_3 N b).aevalIff_4) := by
  set P := finitePlace_3 N b
  have hvImpl : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.evalIdentity_6 cl.ratFunc_3
  have hz0Impl := P.aevalIffNeZero cl.ratFunc_3
  set z := P.aevalIff_4
  set n := P.valuationIdentity a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hz0Impl)
  have onePosFinrank : P.valuationIdentity u = 0 := by
    rw [hu, cl.unfoldVAdd L N.1 P _ _ ha (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz]
    ring
  have hbu : logLeNatAbs (b.1 u) = 0 := by
    have h1 : 0 ≤ logLeNatAbs (b.1 u) := valueNonneg_5 ((finitePlaceIff_4 N b u).mp
      ((cl.placeCondition_2 L N.1 P u).mpr ((P.valuationIdentityIff hu0).mpr onePosFinrank.ge)))
    have h2 : 0 ≤ logLeNatAbs (b.1 (u⁻¹ : N.1)) := valueNonneg_5 ((finitePlaceIff_4 N b u⁻¹).mp
      ((cl.placeCondition_2 L N.1 P u⁻¹).mpr ((P.valuationIdentityIff (inv_ne_zero hu0)).mpr
        (by rw [P.orderIdentity cl.unfoldVAdd hu0, onePosFinrank, neg_zero]))))
    rw [hvImpl, map_inv₀, ← hvImpl, logInvEq] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ hz0Impl, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have hz1Impl : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hz0Impl)
  rw [hau, hvImpl, map_mul, map_zpow₀, ← hvImpl, ← hvImpl, mulBoundInProof_5 hu1 (zpow_ne_zero _ hz1Impl), hbu, powEqMul_6]
  ring

theorem finitePlacePos (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] (b : FieldPointAbsoluteValueStrictData L t) :
    0 < logLeNatAbs (b.1 (finitePlace_3 N b).aevalIff_4) := by
  set P := finitePlace_3 N b
  have hvImpl : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.evalIdentity_6 cl.ratFunc_3
  have hz0Impl := P.aevalIffNeZero cl.ratFunc_3
  have hn : ¬P.oneLeFinrank 0 P.aevalIff_4⁻¹ := by
    rw [P.valuationIdentityIff (inv_ne_zero hz0Impl), P.orderIdentity cl.unfoldVAdd hz0Impl, hz]
    norm_num
  have hlt : 1 < b.1 (P.aevalIff_4⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.placeCondition_2 L N.1 P _).mp ((finitePlaceIff_4 N b _).mpr (not_lt.mp h)))
  have h := valueNeg hlt
  rw [hvImpl, map_inv₀, ← hvImpl, logInvEq] at h
  linarith

theorem finitePlaceIdentity_10 (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] (b : FieldPointAbsoluteValueStrictData L t) :
    b.mvPolynomialIdentity N = logLeNatAbs (b.1 (finitePlace_3 N b).aevalIff_4) := by
  have hpos := finitePlacePos cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (finitePlace_3 N b).aevalIff_4.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, valueEqZero_57] at hs
    exact lt_irrefl _ hs
  have e : logLeNatAbs (b.1 w) = _ := finitePlaceIdentity_14 cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (finitePlace_3 N b).valuationIdentity ⟨w, hw⟩ := by
    by_contra h
    have : ((finitePlace_3 N b).valuationIdentity ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have hPrimrecSuccIdentity : (1 : ℝ) ≤ (finitePlace_3 N b).valuationIdentity ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem valuePos_219 (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] (b : FieldPointAbsoluteValueStrictData L t) : 0 < b.mvPolynomialIdentity N := by
  rw [finitePlaceIdentity_10 cl N b]
  exact finitePlacePos cl N b

theorem finitePlaceIdentity_16 (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] (b : FieldPointAbsoluteValueStrictData L t) (a : N.1) :
    logLeNatAbs (b.1 a) = (finitePlace_3 N b).valuationIdentity a * b.mvPolynomialIdentity N := by
  rw [finitePlaceIdentity_10 cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [valuationEqWithZero, valueEqZero_57]
  · exact finitePlaceIdentity_14 cl N b a ha

theorem valuePos_237 (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] {b b' : FieldPointAbsoluteValueStrictData L t}
    (h : finitePlace_3 N b = finitePlace_3 N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < logLeNatAbs (b.1 a)) :
    0 < logLeNatAbs (b'.1 a) := by
  have e : logLeNatAbs (b.1 a) = _ := finitePlaceIdentity_16 cl N b ⟨a, ha⟩
  have e' : logLeNatAbs (b'.1 a) = _ := finitePlaceIdentity_16 cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := valuePos_219 cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((finitePlace_3 N b).valuationIdentity ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (valuePos_219 cl N b')

theorem exfalsoValueNonnegEq (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] {b b' : FieldPointAbsoluteValueStrictData L t}
    (h : finitePlace_3 N b = finitePlace_3 N b') : b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  obtain ⟨w, hw, hww, hNeInProof⟩ : ∃ w ∈ N.1, logLeNatAbs (b.1 w) = logLeNatAbs (b'.1 w) ∧ logLeNatAbs (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, tMemE N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := valueNonneg_427 b c2 (valuePos_237 cl N h.symm (algebraMapMembership_46 N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := valueNonneg_427 b' c1 (valuePos_237 cl N h (algebraMapMembership_46 N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := valuePos_237 cl N h (algebraMapMembership_46 N c1) (by rw [h1]; norm_num)
      have hc := algebraMapIdentity_26 b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, algebraMapMembership_46 N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : logLeNatAbs (b.1 w) = _ := finitePlaceIdentity_16 cl N b ⟨w, hw⟩
  have e' : logLeNatAbs (b'.1 w) = _ := finitePlaceIdentity_16 cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((finitePlace_3 N b).valuationIdentity ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at hNeInProof
    exact hNeInProof rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem readCondition_14 (cl : CardInjectiveSupportMonomialPrimes) (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] {b b' : FieldPointAbsoluteValueStrictData L t}
    (h : finitePlace_3 N b = finitePlace_3 N b') : FieldPointAbsoluteValueStrictData.ReadCondition N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : logLeNatAbs (b.1 a) = _ := finitePlaceIdentity_16 cl N b ⟨a, ha⟩
    have e' : logLeNatAbs (b'.1 a) = _ := finitePlaceIdentity_16 cl N b' ⟨a, ha⟩
    rw [← h, ← exfalsoValueNonnegEq cl N h] at e'
    exact xEqY_22 ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem finitePlaceIdentity_13 (N : GenElimCondition L t) [IrreducibleSubmoduleCondition L N.1] {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    finitePlace_3 N b = finitePlace_3 N b' :=
  PlaceImpl.pEqQ (ValuationSubring.ext _ _ fun a => by
    rw [finitePlaceIff_4, finitePlaceIff_4, h a a.2])

end LiftInjNonnegNegIffTheory

open LiftInjNonnegNegIffTheory in
theorem finitePlaceReadCondition : PlaceConditionCondition_7 := by
  intro cl hE L Ω _ _ _ t hb N
  have := adjoinSimpleGen_4 cl hb N
  refine ⟨this, finitePlace_3 N, ?_, fun b b' => ⟨readCondition_14 cl N, finitePlaceIdentity_13 N⟩, finitePlaceIdentity_16 cl N⟩
  intro P
  obtain ⟨b, hBNotMemRoots⟩ := hE L Ω t hb N P
  exact ⟨b, PlaceImpl.pEqQ (ValuationSubring.ext _ _ fun a => (finitePlaceIff_4 N b a).trans (hBNotMemRoots a))⟩

end Arithmetic.FunctionFieldCurves
