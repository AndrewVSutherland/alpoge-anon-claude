import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace CoeffFrameCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem genEqMul {i : S.ι} {β : S.endInProof} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem redIdentity_22 (hV : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) {i : S.ι} {β : S.endInProof}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.polynomialIdentityIdentity i _ _ ((genEqMul h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [IrreducibleSubmoduleCondition Ω F]

theorem comp (hC : CardInjectiveSupportMonomialPrimes) (hsk : GenusRangeBoundCondition_2) (hM : IdealMvPolynomialCutMoveData X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.endInProof, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.topInProof β).1 (M.gen X β * X.D (M.z (S.topInProof β).1)) = 1 ∧
      β.2.valuationIdentity (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.endInProof, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.topInProof β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.oneLeFinrank 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : PlaceImpl L (S.K i), (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound →
      M.v (S.topInProof ⟨i, P⟩).1 (g * X.D (M.z (S.topInProof ⟨i, P⟩).1)) = 1 := by
  have hV := hM.toValuationAlgebraMapInjRedData
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.redIff (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.wittVectorRangeBound i).asIdealEqP := rfl
  have loc : ∀ P : PlaceImpl L (S.K i), ∃ a ∈ M.idealMvPowerSeries ⟨i, P⟩,
      M.v (S.topInProof ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.oneLeFinrank 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (genEqMul e1 g).trans_le (hg1 i)
    have hgjImpl : M.v (S.topInProof ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (genEqMul e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.idealMvPowerSeries ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgjImpl h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have hred : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.polynomialIdentityIffCoeff ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [hred]
      exact redIdentity_22 hV e1 (hg1 i)
  have hρ : ∀ P : PlaceImpl L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.valuationIdentity (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.wittVectorRangeBound i) P := by
    intro P
    obtain ⟨e1, -, e3Impl⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.redIff e1.le).1 e1
    refine ⟨h0, ?_⟩
    have e3' : P.valuationIdentity (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := e3Impl
    have s1' : P.valuationIdentity (S.gen ⟨i, P⟩) = (S.X i).K P + S.wittVectorRangeBound i P := s1
    rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd h0 s0] at e3'
    rw [Finsupp.add_apply]
    omega
  have hordImpl : ∀ P : PlaceImpl L (S.K i), ((S.X i).K + S.wittVectorRangeBound i) P ≤ P.valuationIdentity (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, hgeImpl, hm⟩ := loc P
    obtain ⟨h0, hPowEqLeMulOfOneLeRight_2⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.unfoldVAdd L (S.K i) P _ _ ha0 h0, hPowEqLeMulOfOneLeRight_2]
    have := (P.valuationIdentityIff ha0).1 hgeImpl
    omega
  have hlength : ∀ D : EqnLocallyOpensToBaseData L (S.K i), (∀ P, -(D P) ≤ P.valuationIdentity (M.red i (g * X.D (M.z i)))) → 0 ≤ D.asIdealEqP := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ pImpl L D :=
      (hC.placeCondition L (S.K i) D _).2 fun P => (P.valuationIdentityIff hr0).2 (hD P)
    rw [hC.arithmeticCondition_5 L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := hlength (-((S.X i).K + S.wittVectorRangeBound i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact hordImpl P
    rw [EqnLocallyOpensToBaseData.mapNegEq, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, hgeImpl, hm⟩ := loc P
    obtain ⟨h0, hPowEqLeMulOfOneLeRight_2⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.valuationIdentity (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.wittVectorRangeBound i) P := by
      refine le_antisymm ?_ (hordImpl P)
      by_contra hgt
      have h := hlength (-((S.X i).K + S.wittVectorRangeBound i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := hordImpl Q
          omega
      have h1 : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (1 : ℤ) : EqnLocallyOpensToBaseData L (S.K i)) = 1 := by
        simp [EqnLocallyOpensToBaseData.asIdealEqP]
      rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.mapNegEq, ← hdi, h1] at h
      have := hd i
      omega
    have hPrimrecSuccEqZero_4 : P.valuationIdentity (M.red i a) = 0 := by
      rw [← hm, hC.unfoldVAdd L (S.K i) P _ _ ha0 h0, hPowEqLeMulOfOneLeRight_2] at hex
      omega
    have hvalImpl : P.val (M.red i a) ≠ 0 := (P.valuationIdentityIff_2 hC ha0 hgeImpl).2 hPrimrecSuccEqZero_4
    have ihInProof_2 := hM.redEqTop_3 hb ha
    have hj0 : M.red (S.topInProof ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply hvalImpl
      rw [h] at ihInProof_2
      exact ihInProof_2.trans (((S.topInProof ⟨i, P⟩).2.iffAlgebraMap hC (PlaceImpl.inlInProof_5 _ 0)).2
        (PlaceImpl.inlInProof_5 _ 1))
    have hvj : M.v (S.topInProof ⟨i, P⟩).1 a = 1 := (hV.redIff ha.2.2).2 hj0
    rw [← genEqMul (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hvj]; exact hlt), hvj]

theorem rangeEqIdeal (hC : CardInjectiveSupportMonomialPrimes) (hsk : GenusRangeBoundCondition_2) (hM : IdealMvPolynomialCutMoveData X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.endInProof, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.topInProof β).1 (M.gen X β * X.D (M.z (S.topInProof β).1)) = 1 ∧
      β.2.valuationIdentity (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.submonoidMatrix) (hdegImpl : ∑ i, S.d i = 2 * (genusImpl Ω F : ℤ) - 2)
    (hg : 2 ≤ genusImpl Ω F) {f : F}
    (hf : ∀ β : S.endInProof, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.topInProof β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.oneLeFinrank 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have hbig : 1 < b c := hc ▸ lt_of_lt_of_le hlt (hi0Impl i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans hbig).ne'
  have hValuationIdentity_4 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [hValuationIdentity_4, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact hi0Impl j (Finset.mem_univ _)
  have hValuationIdentityIdentity_3 : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [hValuationIdentity_4, hc, inv_mul_cancel₀ hbc]
  have finsuppSingle_53 : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ hbig
  have hH : ∀ β : S.endInProof, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.topInProof β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.oneLeFinrank 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact finsuppSingle_53 _ _ h1
    · rw [mul_div_assoc]
      exact finsuppSingle_53 _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.algebraMapInProof_3 hC.unfoldVAdd (y.algebraMapInProof_4 hC.ratFunc c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, hValuationIdentityIdentity_3⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.endInProof) ∈ S.rangeBound
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.rangeBoundIffTop.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end CoeffFrameCondition

theorem genTop : FilterConditionFreeRingCondition := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.endInProof, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.topInProof β).1 (M.gen X β * X.D (M.z (S.topInProof β).1)) = 1 ∧
      β.2.valuationIdentity (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, e3Impl⟩ := (K.form.formsImpl L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [EtaleCoordinates.mvPolynomialEqEval_2, EtaleCoordinates.ratFuncEqTop, zpow_neg_one, div_inv_eq_mul] at e1 e2 e3Impl
    exact ⟨e1, e2, e3Impl⟩
  have hm := CoeffFrameCondition.rangeEqIdeal K.aevalEqAlgebraMap K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (CoeffFrameCondition.genEqMul (hF β).1 f).trans_le (hm β.1)

end Arithmetic.Parshin.CanonicalClassInequality
