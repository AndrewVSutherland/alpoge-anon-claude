module
public import P.SmallPlaneModels.FunctionFieldReduction.BIdentity
import P.SmallPlaneModels.ChartEquations.MulLeftWithZero

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

variable {sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition}

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem mapDomainEqDegree_2 (sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition) (D : Dv k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem mapDomainNonneg (sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition) {D : Dv k L} (hD : 0 ≤ D) (P : valuationSubringInProof k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have hrestImpl : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) hrestImpl (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem MapDomainCondition.cardFactorialEqMapDomain_4 (hspImpl : R.MapDomainCondition sp) {f : L} (hf : R.valuationValueGroup f = 1) :
    natDegreeBound cardFactorial (R.existsPresheafStalk f) = (natDegreeBound k f).mapDomain sp := by
  have hfb : R.existsPresheafStalk f ≠ 0 := isLocalRingIff.2 hf
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hfb coeffEqZero_4
  have hmem : f ∈ pImpl (-natDegreeBound k f) := (addIff_4 rEqZero).2 (by simp)
  have hle := (addIff_4 hfb).1 (hspImpl _ f hmem)
  have hn : Finsupp.mapDomain sp (-natDegreeBound k f) = -Finsupp.mapDomain sp (natDegreeBound k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := dEqE (D := -natDegreeBound cardFactorial (R.existsPresheafStalk f)) (E := -(natDegreeBound k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, mapDomainEqDegree_2, pderivLeTotalDegree, pderivLeTotalDegree])
  exact neg_inj.1 e

theorem MapDomainCondition.cardFactorialEqMapDomain_3 (hspImpl : R.MapDomainCondition sp) {t : L} (ht : R.MemTranscendentalTranscendentalData t) :
    (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻ = (natDegreeBound k t)⁻.mapDomain sp := by
  have htbImpl : R.existsPresheafStalk t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (addIff_4 htbImpl).1 (hspImpl _ t (tMembership_11 t))
  refine dEqE ?_ (by rw [mapDomainEqDegree_2, ht.cardFactorialEqDegree])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem IsSmoothIsSaturatedCondition.canonicalHeightsIdentity_10 (h : R.IsSmoothIsSaturatedCondition) {D : Dv k L}
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) : canonicalHeights_2 (D.mapDomain sp) = canonicalHeights_2 D := by
  have e₁ := canonicalHeightsEqDegree hD
  have e₂ := canonicalHeightsEqDegree (k := cardFactorial) (L := FrameCondition) (D := D.mapDomain sp)
    (by rw [mapDomainEqDegree_2, ← h.genusIdentity]; exact hD)
  rw [mapDomainEqDegree_2, ← h.genusIdentity] at e₂
  omega

theorem MapDomainCondition.mapDomainIdentity_5 (hspImpl : R.MapDomainCondition sp) (h : R.IsSmoothIsSaturatedCondition) {D : Dv k L}
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) : R.submoduleCardFactorial (pImpl D) = pImpl (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.algebraMapInProof_15
  exact ht.submoduleEqOfLeOfFinrankLeEq (fun f hf => hspImpl D f hf) (h.canonicalHeightsIdentity_10 hD).le

theorem MapDomainCondition.valuationIdentityIdentity_52 (hspImpl : R.MapDomainCondition sp) {D : Dv k L} {s : L}
    (hs : s ∈ pImpl D) (h0 : R.existsPresheafStalk s ≠ 0) {P : valuationSubringInProof k L}
    (hP : (sp P).valuationIdentity (R.existsPresheafStalk s) = -D.mapDomain sp (sp P)) : P.valuationIdentity s = -D P := by
  have hvImpl : R.valuationValueGroup s = 1 := isLocalRingIff.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 coeffEqZero_4
  have hE : 0 ≤ natDegreeBound k s + D := (addIff_4 hs0).1 hs
  have key := (mapDomainNonneg sp hE P).2
  rw [Finsupp.mapDomain_add, ← hspImpl.cardFactorialEqMapDomain_4 hvImpl, Finsupp.add_apply, Finsupp.add_apply, valuationIdentityIdentity_3,
    valuationIdentityIdentity_3, hP] at key
  have lo := (valuationIdentityIff_3 hs0).1 hs P
  omega

theorem transcendentalTranscendental_2 {x : L} (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) {D : Dv k L} (hD : 0 ≤ D)
    (hm : x ∈ pImpl D) (hd : D.degree ≤ (natDegreeBound cardFactorial (R.existsPresheafStalk x))⁻.degree) : R.MemTranscendentalTranscendentalData x := by
  have hvImpl := oneIdentity_37 hx
  have hxk : Transcendental k x := transcendentalInProof hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨iffValuationLeOneIff.2 hvImpl.le, hx, le_antisymm (finrankBound_43 hx) ?_⟩
  have hle : (natDegreeBound k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (addIff_4 hx0).1 hm
  have hdegImpl : (natDegreeBound k x)⁻.degree ≤ D.degree := by
    have := OfSubmoduleQuotientExpEqOneTheory.degreeNonneg (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := degreeEqFinrank hxk
  have b := degreeEqFinrank hx
  omega

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
