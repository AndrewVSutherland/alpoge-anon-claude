import P.CurvesOverFunctionFields.LieDerivativeTraces.DerivationFrame

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

theorem pushEqSMembership (E : EqnLocallyOpensToBaseData Ω F) (β : S.endInProof) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => PlaceImpl L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem pushIdentity_6 (E E' : EqnLocallyOpensToBaseData Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, pushEqSMembership M _ ⟨i, P⟩, pushEqSMembership M _ ⟨i, P⟩, pushEqSMembership M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem pushEqZero : M.push 0 = 0 := by simpa using pushIdentity_6 M 0 0

theorem singleIdentity_31 (γ β : S.endInProof) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem pushEqSingle (x : PlaceImpl Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [pushEqSMembership M _ ⟨i, P⟩, singleIdentity_31 _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem pushEqSum (E : EqnLocallyOpensToBaseData Ω F) (i : S.ι) :
    (M.push E i).asIdealEqP = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [pushEqZero, EqnLocallyOpensToBaseData.asIdealEqP]
  | add E E' h h' =>
    rw [pushIdentity_6, Pi.add_apply, EqnLocallyOpensToBaseData.mLeAdd, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [pushEqSingle, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [EqnLocallyOpensToBaseData.asIdealEqP]
    · simp [Pi.single_eq_of_ne (Ne.symm h), EqnLocallyOpensToBaseData.asIdealEqP]

theorem pushIdentity_11 (E : EqnLocallyOpensToBaseData Ω F) : ∑ i, (M.push E i).asIdealEqP = E.asIdealEqP := by
  simp only [pushEqSum, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum]

theorem pushEqZero_2 {E : EqnLocallyOpensToBaseData Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.rangeBound) {β : S.endInProof} (hβ : β ∈ S.rangeBound) :
    M.push E β.1 β.2 = 0 := by
  rw [pushEqSMembership]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem finsuppEqSum_20 {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [finsuppIdentity_20, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [finsuppIdentity_20, if_neg h])

theorem pushEqImage {D : Finset (PlaceImpl Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.endInProof) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [pushEqSMembership, finsuppEqSum_20 D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [IrreducibleSubmoduleCondition Ω F] {t : Ω} {X : Frame Ω F} {b : FieldPointAbsoluteValueStrictData L t} {M}

theorem finrankEqGenus (cl : CardInjectiveSupportMonomialPrimes) (matrixIdentity_5 : SkelGaussSumVertexParData) (arrGt : SubgroupCoreConditionCondition) (rr : RangeBoundGenusCondition) (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F)
    (hM : IdealMvPolynomialCutMoveData X b.1 M) (n : ℤ) (E : EqnLocallyOpensToBaseData Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.rangeBound)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ genusImpl L (S.K i) = 0 ∧ 0 ≤ (M.push E i).asIdealEqP)
    (h2 : ∀ β ∈ S.rangeBound, β.1 ∈ T → (S.topInProof β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).asIdealEqP)
    (h4 : 0 < (n - 1) * (2 * genusImpl Ω F - 2) + E.asIdealEqP) :
    (finrank L (S.mvPowerSeries_2 n (M.push E)) : ℤ) = (2 * n - 1) * (genusImpl Ω F - 1) + E.asIdealEqP ∧
      ∀ y ∈ S.mvPowerSeries_2 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) ∧ M.ratFuncEqTop X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => pushEqZero_2 M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pushIdentity_11,
    matrixIdentity_5.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).asIdealEqP = n * (2 * genusImpl Ω F - 2) + E.asIdealEqP := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, cl.ratFunc_7]
  have e3Impl := cl.ratFunc_10 Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((arrGt L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
