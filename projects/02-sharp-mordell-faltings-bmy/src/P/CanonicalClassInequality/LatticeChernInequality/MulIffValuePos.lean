import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

omit [IrreducibleSubmoduleCondition Ω F] in
theorem lowLeValuationIdentity_2 {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : PlaceImpl Ω F) :
    (∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.valuationIdentity (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = n}.Finite :=
    (Set.finite_range fun i => P.valuationIdentity (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have hNeInProof : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem hNeInProof hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem lowIdentity_25 (hC : CardInjectiveSupportMonomialPrimes) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : PlaceImpl Ω F) : aMemB Ω s P = -low s P := by
  unfold aMemB
  apply EqnLocallyOpensToBaseData.wittVectorIdentity_3
  have hsub : (Function.support fun P : PlaceImpl Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : PlaceImpl Ω F | P.valuationIdentity (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := lowLeValuationIdentity_2 s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.ratFunc_4 Ω F _ i.2).subset hsub

omit [IrreducibleSubmoduleCondition Ω F] in
theorem valueNonneg_394 {D : EqnLocallyOpensToBaseData Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.asIdealEqP :=
  Finsupp.sum_nonneg fun P _ => h P

omit [IrreducibleSubmoduleCondition Ω F] in
theorem valuePos_175 {D : EqnLocallyOpensToBaseData Ω F} (h : ∀ P, 0 ≤ D P) {P : PlaceImpl Ω F} (hP : 0 < D P) :
    0 < D.asIdealEqP := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.asIdealEqP = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem placeEqLow (hC : CardInjectiveSupportMonomialPrimes) (S : Finset F) (hS : rootsInProof S) :
    (∀ s ∈ S, s ∈ pImpl Ω (natDegreeBound Ω S)) ∧ 0 ≤ (natDegreeBound Ω S).asIdealEqP ∧ ∀ P : PlaceImpl Ω F,
      natDegreeBound Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.valuationIdentity s = -natDegreeBound Ω S P := by
  obtain ⟨s0, hs0, hs0Impl⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, hs0Impl⟩
  have hRangeNotMem : ∀ P, natDegreeBound Ω S P = -low (fun s : S => (s : F)) P := fun P => lowIdentity_25 hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨hRangeNotMem P, ?_⟩⟩
  · rw [hC.placeCondition Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [hRangeNotMem, neg_neg]
      exact (lowLeValuationIdentity_2 _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (natDegreeBound Ω S + evalLePow Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, hRangeNotMem, valuationIdentityIdentity_4 hC.ratFunc_4 hs0Impl]
      have := (lowLeValuationIdentity_2 _ hex P).2 ⟨s0, hs0⟩ hs0Impl
      simp only at this
      omega
    have := valueNonneg_394 hle
    rwa [EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 Ω F s0 hs0Impl, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (lowLeValuationIdentity_2 _ hex P).1
    exact ⟨i, i.2, hi, by rw [hRangeNotMem, neg_neg]; exact e⟩

theorem mulIff_68 (hC : CardInjectiveSupportMonomialPrimes) (a : F) (E : EqnLocallyOpensToBaseData Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ pImpl Ω (E - evalLePow Ω a) ↔ φ ∈ pImpl Ω E := by
  rw [hC.placeCondition Ω F, hC.placeCondition Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, valuationIdentityIdentity_4 hC.ratFunc_4 ha]
  by_cases hφ : φ = 0
  · simp [hφ, PlaceImpl.oneLeFinrank]
  rw [P.valuationIdentityIff (mul_ne_zero ha hφ), P.valuationIdentityIff hφ, hC.unfoldVAdd Ω F P a φ ha hφ]
  omega

theorem valuePos_177 (hC : CardInjectiveSupportMonomialPrimes) (u : F) (hu : AlgebraMapCondition_6 Ω [u]) :
    0 < (natDegreeBound Ω ({1, u} : Finset F)).asIdealEqP := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : PlaceImpl Ω F, ¬P.oneLeFinrank 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.ratFunc_15 Ω F u h
    exact hnc c hc
  rw [P.valuationIdentityIff hu0] at hP
  have hm := (placeEqLow (Ω := Ω) hC ({1, u} : Finset F) (oneNeZeroInProof_2 u)).1
  have h1 : ∀ Q : PlaceImpl Ω F, 0 ≤ natDegreeBound Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.placeCondition Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.valuationIdentityIff one_ne_zero, Q.valuationIdentityIffExp hC.unfoldVAdd] at this
    omega
  have h2 := (hC.placeCondition Ω F _ u).mp (hm u (by simp)) P
  rw [P.valuationIdentityIff hu0] at h2
  exact valuePos_175 h1 (P := P) (by omega)

theorem placeLeValuationIdentity (hC : CardInjectiveSupportMonomialPrimes) (u : F) (hu : AlgebraMapCondition_6 Ω [u]) :
    {c : Ω | ∃ P : PlaceImpl Ω F, 2 ≤ P.valuationIdentity (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.frameCondition Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have hNeInProof : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.oneLeFinrank 1 (u - algebraMap Ω F c) := (P.valuationIdentityIff hNeInProof).mpr (by omega)
  refine ⟨P, ?_, P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hg⟩
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  obtain ⟨hDz, hK⟩ := Φ.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  set z := P.aevalIff_4 with ratFunc_83
  have hMulIdentity_56 : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.valuationIdentity (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ hz0Impl]
  have listHeightLog : h ≠ 0 := div_ne_zero hNeInProof hz0Impl
  have hAddNonneg_2 : 1 ≤ P.valuationIdentity h := by
    rw [hh, P.valuationIdentityIdentity_2 hC.unfoldVAdd hNeInProof hz0Impl, hz]
    omega
  have hHMemR : h ∈ P.R := (hC.placeCondition_2 Ω F P h).mpr ((P.valuationIdentityIff listHeightLog).mpr (by omega))
  have key := (hC.ratFunc_11 Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ hMulIdentity_56]; exact P.R.one_mem) h hHMemR
  have integerInProof_19 : P.oneLeFinrank 0 (a h) := (hC.placeCondition_2 Ω F P _).mp key
  have hagImpl : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have hAlgebraMapEqAdd_2 : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ hMulIdentity_56, smul_eq_mul, smul_eq_mul]
  have hgeImpl : P.oneLeFinrank 1 ((D z)⁻¹) := by
    rw [← hagImpl, hAlgebraMapEqAdd_2]
    refine hC.addValuationWithTop Ω F P 1 _ _ ?_ ?_
    · simpa using P.algebraMapInProof_3 hC.unfoldVAdd ((P.valuationIdentityIff hz0Impl).mpr hz.ge) integerInProof_19
    · rw [mul_one]
      exact (P.valuationIdentityIff listHeightLog).mpr hAddNonneg_2
  rw [P.valuationIdentityIff (inv_ne_zero hMulIdentity_56), P.orderIdentity hC.unfoldVAdd hMulIdentity_56] at hgeImpl
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem mulIffValuePos : ArithmeticCondition_134 := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => placeEqLow hB.1 S hS, fun a E ha φ => mulIff_68 hB.1 a E ha φ,
    fun u hu => ⟨placeLeValuationIdentity hB.1 u hu, valuePos_177 hB.1 u hu⟩⟩

end Arithmetic.Parshin.LatticeChernInequality
