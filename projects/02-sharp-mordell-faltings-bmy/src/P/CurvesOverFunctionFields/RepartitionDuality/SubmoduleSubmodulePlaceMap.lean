import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem finiteDimensionalBound_2 {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (modInProof : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have hkerImpl : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← hkerImpl]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have hFiniteDimensionalEqEquiv : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have distInProof_15 : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B modInProof] at distInProof_15
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) distInProof_15
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem placeInProof_15 (C : ↥(submodulePlace k F) →ₗ[k] ↥(submodulePlace k F))
    (c : PlaceImpl k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : PlaceImpl k F → F) P = c P ((v : PlaceImpl k F → F) P)) (j : ℕ)
    (v : ↥(submodulePlace k F)) (P : PlaceImpl k F) :
    ((C ^ j) v : PlaceImpl k F → F) P = (c P ^ j) ((v : PlaceImpl k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem singlePlace (P : PlaceImpl k F) (w : F) :
    (Pi.single P w : PlaceImpl k F → F) ∈ submodulePlace k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra hNeInProof
  exact hQ (by rw [Pi.single_eq_of_ne hNeInProof]; exact Or.inl rfl)

private theorem sumIdentity_557 (hT : SubmoduleFiniteDimensionalCondition_2) (C : ↥(submodulePlace k F) →ₗ[k] ↥(submodulePlace k F))
    (c : PlaceImpl k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : PlaceImpl k F → F) P = c P ((v : PlaceImpl k F → F) P))
    (S : Finset (PlaceImpl k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, FiniteDimensionalLinearMapCondition (c P)) :
    FiniteDimensionalLinearMapCondition C ∧ linearMapTrace_2 C = ∑ P ∈ S, linearMapTrace_2 (c P) := by
  choose n hn using hP
  let m : PlaceImpl k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let Wf : PlaceImpl k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have hmSImpl : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have hLinearMapIdentity_11 : ∀ P ∈ S, Wf P = LinearMap.range (c P ^ m P) := fun P h => by simp [Wf, h]
  have hBotIdentity_6 : ∀ P ∉ S, Wf P = ⊥ := fun P h => by simp [Wf, h]
  have hFiniteDimensionalIdentity_9 : ∀ P ∈ S, FiniteDimensional k ↥(Wf P) := fun P h => by
    rw [hLinearMapIdentity_11 P h, hmSImpl P h]; exact hn P h
  have hInvFunIdentity : ∀ P, ∀ w ∈ Wf P, c P w ∈ Wf P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [hLinearMapIdentity_11 P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [hBotIdentity_6 P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(submodulePlace k F) := (Submodule.pi Set.univ Wf).comap (submodulePlace k F).subtype
  have hmemW : ∀ v, v ∈ W ↔ ∀ P, (v : PlaceImpl k F → F) P ∈ Wf P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v hvImpl
    rw [hmemW] at hvImpl ⊢
    intro P
    rw [hC]
    exact hInvFunIdentity P _ (hvImpl P)
  have hpowImpl : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [hmemW]
    intro P
    rw [placeInProof_15 C c hC]
    by_cases h : P ∈ S
    · rw [hLinearMapIdentity_11 P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [hBotIdentity_6 P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(Wf P) := fun P => LinearMap.codRestrict (Wf P)
    ((LinearMap.proj P).comp ((submodulePlace k F).subtype.comp W.subtype)) (fun v => (hmemW v.1).1 v.2 P)
  have hSingleEqBy_2 : ∀ P (w : ↥(Wf P)), (⟨Pi.single P (w : F), singlePlace P w⟩ : ↥(submodulePlace k F)) ∈ W := by
    intro P w
    rw [hmemW]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (Wf Q).zero_mem
  let ι : ∀ P, ↥(Wf P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (submodulePlace k F) ((LinearMap.single k (fun _ : PlaceImpl k F => F) P).comp
      (Wf P).subtype) (fun w => singlePlace P w)) (fun w => hSingleEqBy_2 P w)
  have hSingleIdentity_14 : ∀ P (w : ↥(Wf P)), (((ι P w : ↥(submodulePlace k F))) : PlaceImpl k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have hPlace_15 : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(submodulePlace k F)) : PlaceImpl k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, hSingleIdentity_14, hPlace_15]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (hmemW v.1).1 v.2 Q
      rw [hBotIdentity_6 Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(Wf (P : PlaceImpl k F)) := fun P => hFiniteDimensionalIdentity_9 P.1 P.2
  have hFiniteDimensionalEqBy_4 : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, htrImpl⟩ := hT k _ C W _ hinv hFiniteDimensionalEqBy_4 hpowImpl
  refine ⟨hfin, htrImpl.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := hFiniteDimensionalIdentity_9 P hP
  rw [LinearMap.trace_comp_comm']
  have hPowEqBy_705 : ∀ w, (c P ^ m P) w ∈ Wf P := by
    intro w; rw [hLinearMapIdentity_11 P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (Wf P) (m P) (hInvFunIdentity P) (hFiniteDimensionalIdentity_9 P hP) hPowEqBy_705).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(submodulePlace k F)))) : PlaceImpl k F → F) P = c P w
  rw [hC, hSingleIdentity_14, Pi.single_eq_same]

private def submoduleInProof_678 (P : PlaceImpl k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.hAlgebraMapMemR c) ha

private noncomputable def submoduleSubtype_3 (P : PlaceImpl k F) : F →ₗ[k] F :=
  (submoduleInProof_678 P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submoduleInProof_678 P)).choose_spec

private theorem submoduleSubtypeMembership (P : PlaceImpl k F) (v : F) : submoduleSubtype_3 P v ∈ P.R := by
  simp only [submoduleSubtype_3]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submoduleInProof_678 P)).choose_spec v).2

private theorem submoduleSubtypeEqV (P : PlaceImpl k F) {v : F} (hvImpl : v ∈ P.R) : submoduleSubtype_3 P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (submoduleInProof_678 P)).choose_spec
    ⟨v, show v ∈ submoduleInProof_678 P from hvImpl⟩
  simpa [submoduleSubtype_3] using congrArg Subtype.val this

private theorem submoduleSubsetSpanMem_12 {α : PlaceImpl k F → F}
    (h : {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 (α P)}.Finite) : α ∈ submodulePlace k F :=
  Submodule.subset_span h

private theorem wittVectorIff_3 {α : PlaceImpl k F → F} : α ∈ wittVector_3 k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [wittVector_3, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def submodulePlace_4 : Submodule k (PlaceImpl k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.hAlgebraMapMemR c) (hα P)

section MaxCandidateOrderCondition

variable [IrreducibleSubmoduleCondition k F]


private theorem placeInProof_12 (hZImpl : PlaceValuationIdentityCondition_6) (c : F) :
    {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (hZImpl k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem mulMembership_41 (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (c : F) {α : PlaceImpl k F → F}
    (hα : α ∈ submodulePlace k F) : (fun P => c * α P) ∈ submodulePlace k F := by
  have h : submodulePlace k F ≤ (submodulePlace k F).comap
      (LinearMap.pi fun P : PlaceImpl k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine submoduleSubsetSpanMem_12 (((placeInProof_12 hZImpl c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.algebraMapInProof_3 hM h.1 h.2)
  exact h hα

private noncomputable def linearMapPlace (hR : PlaceCondition_3) : ↥(submodulePlace k F) →ₗ[k] ↥(submodulePlace k F) :=
  (LinearMap.pi fun P : PlaceImpl k F => submoduleSubtype_3 P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    submoduleSubsetSpanMem_12 (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (submoduleSubtypeMembership P _)))

private noncomputable def linearMapPlace_2 (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (c : F) :
    ↥(submodulePlace k F) →ₗ[k] ↥(submodulePlace k F) :=
  (LinearMap.pi fun P : PlaceImpl k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => mulMembership_41 hM hZImpl c hα


private def submodulePlace_5 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (E : EqnLocallyOpensToBaseData k F) :
    Submodule k (PlaceImpl k F → F) where
  carrier := {α | ∀ P, P.oneLeFinrank (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.oneLeFinrank _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (hα P)


private noncomputable def linearMapCodRestrict (hI : PlaceCondition_2) (E : EqnLocallyOpensToBaseData k F) :
    ↥(pImpl k E) →ₗ[k] ↥(submodulePlace k F) :=
  LinearMap.codRestrict (submodulePlace k F) (LinearMap.pi fun _ : PlaceImpl k F => (pImpl k E).subtype)
    fun h => submoduleSubsetSpanMem_12 (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have hEImpl : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [hEImpl, neg_zero] at this
      exact hP this)


private theorem placeSubmoduleSubtype (hR : PlaceCondition_3) (v : ↥(submodulePlace k F)) (P : PlaceImpl k F) :
    ((linearMapPlace hR v : ↥(submodulePlace k F)) : PlaceImpl k F → F) P = submoduleSubtype_3 P ((v : PlaceImpl k F → F) P) :=
  rfl

private theorem placeInProof_20 (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (c : F) (v : ↥(submodulePlace k F))
    (P : PlaceImpl k F) :
    ((linearMapPlace_2 hM hZImpl c v : ↥(submodulePlace k F)) : PlaceImpl k F → F) P = c * (v : PlaceImpl k F → F) P :=
  rfl

private theorem submodulePlaceSubmodule_2 (hR : PlaceCondition_3) :
    submodulePlace_2 (0 : EqnLocallyOpensToBaseData k F) ≤ (submodulePlace_4 : Submodule k (PlaceImpl k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem submodulePlaceSubmodule (hR : PlaceCondition_3) :
    (submodulePlace_4 : Submodule k (PlaceImpl k F → F)) ≤ submodulePlace k F :=
  fun _ hα => submoduleSubsetSpanMem_12 (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem maxIdentity_48 (hZImpl : PlaceValuationIdentityCondition_6) (c : F) (P : PlaceImpl k F) :
    mapRangeMax k c P = max 0 (-(P.valuationIdentity c)) := by
  unfold mapRangeMax
  refine EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [PlaceImpl.valuationEqWithZero]
  · exact (hZImpl k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem vMemLinearMap_3 (hI : PlaceCondition_2) (E : EqnLocallyOpensToBaseData k F) {v : ↥(submodulePlace k F)}
    (hvImpl : ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) ((v : PlaceImpl k F → F) P)) (hd : (v : PlaceImpl k F → F) ∈ wittVector_3 k F) :
    v ∈ LinearMap.range (linearMapCodRestrict hI E) := by
  obtain ⟨h, hh⟩ := wittVectorIff_3.mp hd
  have hL : h ∈ pImpl k E := (hI k F E h).mpr fun P => hh P ▸ hvImpl P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem wittVectorMembership_6 (hM : PlaceValuationIdentityCondition_2) (hZImpl : PlaceValuationIdentityCondition_6) (c : F) {v : ↥(submodulePlace k F)}
    (hvImpl : (v : PlaceImpl k F → F) ∈ wittVector_3 k F) :
    ((linearMapPlace_2 hM hZImpl c v : ↥(submodulePlace k F)) : PlaceImpl k F → F) ∈ wittVector_3 k F := by
  obtain ⟨h, hh⟩ := wittVectorIff_3.mp hvImpl
  exact wittVectorIff_3.mpr ⟨c * h, fun P => by rw [placeInProof_20, hh P]⟩

private theorem existsSubmoduleFiniteDimensional_2 (hI : PlaceCondition_2) (hF : FiniteDimensionalCondition) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (hZImpl : PlaceValuationIdentityCondition_6) (c : F)
    (hQ : FiniteDimensional k (↥(submodulePlace k F) ⧸ ((submodulePlace_4 : Submodule k (PlaceImpl k F → F)).comap
      (submodulePlace k F).subtype ⊔ (wittVector_3 k F).comap (submodulePlace k F).subtype))) :
    ∃ W : Submodule k ↥(submodulePlace k F), FiniteDimensional k W ∧
      ∀ a ∈ (submodulePlace_4 : Submodule k (PlaceImpl k F → F)).comap (submodulePlace k F).subtype,
        linearMapPlace_2 hM hZImpl c a ∈ (submodulePlace_4 : Submodule k (PlaceImpl k F → F)).comap (submodulePlace k F).subtype ⊔ W := by
  have hE : ∀ P, mapRangeMax k c P = max 0 (-(P.valuationIdentity c)) := maxIdentity_48 hZImpl c
  let X := (submodulePlace_5 hM hA hC (mapRangeMax k c)).comap (submodulePlace k F).subtype
  have modInProof : (submodulePlace_4 : Submodule k (PlaceImpl k F → F)).comap (submodulePlace k F).subtype ≤ X := by
    intro v hvImpl
    have hv' : ∀ P : PlaceImpl k F, (v : PlaceImpl k F → F) P ∈ P.R := hvImpl
    show ∀ P : PlaceImpl k F, P.oneLeFinrank (-(mapRangeMax k c P)) ((v : PlaceImpl k F → F) P)
    intro P
    exact P.leTransInProof (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (mapRangeMax k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (wittVector_3 k F).comap (submodulePlace k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (linearMapCodRestrict hI (mapRangeMax k c)))
      fun v hvImpl => vMemLinearMap_3 hI _ hvImpl.1 hvImpl.2
  obtain ⟨W, hW, indepInProof_38⟩ := finiteDimensionalBound_2 _ _ X modInProof hQ hXB
  refine ⟨W, hW, fun a ha => indepInProof_38 ?_⟩
  have ha' : ∀ P : PlaceImpl k F, (a : PlaceImpl k F → F) P ∈ P.R := ha
  show ∀ P : PlaceImpl k F, P.oneLeFinrank (-(mapRangeMax k c P)) (c * (a : PlaceImpl k F → F) P)
  intro P
  have h := P.algebraMapInProof_3 hM (Or.inr le_rfl : P.oneLeFinrank (P.valuationIdentity c) c) ((hR k F P _).mp (ha' P))
  refine P.leTransInProof ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.valuationIdentity c))
  omega

private noncomputable def submoduleSubtypeLinearMap (P : PlaceImpl k F) (f g : F) : F →ₗ[k] F :=
  submoduleSubtype_3 P ∘ₗ LinearMap.mulLeft k f ∘ₗ submoduleSubtype_3 P ∘ₗ LinearMap.mulLeft k g -
    submoduleSubtype_3 P ∘ₗ LinearMap.mulLeft k g ∘ₗ submoduleSubtype_3 P ∘ₗ LinearMap.mulLeft k f

omit [IrreducibleSubmoduleCondition k F] in
private theorem linearMapSubApplyMem (P : PlaceImpl k F) (f g u : F) : submoduleSubtypeLinearMap P f g u ∈ P.R := by
  simp only [submoduleSubtypeLinearMap, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (submoduleSubtypeMembership P _) (submoduleSubtypeMembership P _)

omit [IrreducibleSubmoduleCondition k F] in
private theorem valueEqZero_992 (P : PlaceImpl k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : submoduleSubtypeLinearMap P f g u = 0 := by
  simp only [submoduleSubtypeLinearMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [submoduleSubtypeEqV P (mul_mem hg hu), submoduleSubtypeEqV P (mul_mem hf (mul_mem hg hu)),
    submoduleSubtypeEqV P (mul_mem hf hu), submoduleSubtypeEqV P (mul_mem hg (mul_mem hf hu))]
  ring

omit [IrreducibleSubmoduleCondition k F] in
private theorem mulEqZero_72 (P : PlaceImpl k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    submoduleSubtypeLinearMap P f g * submoduleSubtypeLinearMap P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact valueEqZero_992 P hf hg (linearMapSubApplyMem P f g v)

omit [IrreducibleSubmoduleCondition k F] in
private theorem valueEqZero_1031 (hT : SubmoduleFiniteDimensionalCondition_2) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    linearMapTrace_2 φ = 0 := by
  have hpowImpl : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v hvImpl => by
    rw [Submodule.mem_bot] at hvImpl ⊢
    rw [hvImpl, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance hpowImpl).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end MaxCandidateOrderCondition

theorem submoduleSubmodulePlaceMap : PlaceValuationIdentityCondition_6 → PlaceConditionCondition_20 := by
  intro hZImpl hV hL hT hCardLeR _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(submodulePlace k F) :=
    (submodulePlace_4 : Submodule k (PlaceImpl k F → F)).comap (submodulePlace k F).subtype
  let B : Submodule k ↥(submodulePlace k F) := (wittVector_3 k F).comap (submodulePlace k F).subtype
  let π := linearMapPlace (k := k) (F := F) hR
  let mF := linearMapPlace_2 (k := k) hM hZImpl f
  let gMemIdeal := linearMapPlace_2 (k := k) hM hZImpl Φ.x
  have hAMembership_3 : ∀ v, π v ∈ A := fun v P => submoduleSubtypeMembership P _
  have hSubtypeIdentity_16 : ∀ v ∈ A, π v = v := fun v hvImpl => Subtype.ext (funext fun P => submoduleSubtypeEqV P (hvImpl P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (linearMapCodRestrict hI (0 : EqnLocallyOpensToBaseData k F)))
      fun v hvImpl => vMemLinearMap_3 hI _ (fun P => by simpa using (hR k F P _).mp (hvImpl.1 P)) hvImpl.2
  obtain ⟨γ, hγ⟩ := hCardLeR k F
  have aevalInProof_86 := (hγ 0).1
  have hle : Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 (0 : EqnLocallyOpensToBaseData k F) ⊔ wittVector_3 k F) ≤ A ⊔ B := by
    intro v hvImpl
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hvImpl
    have ha' : a ∈ (submodulePlace_4 : Submodule k (PlaceImpl k F → F)) := submodulePlaceSubmodule_2 hR ha
    have haAImpl : a ∈ submodulePlace k F := submodulePlaceSubmodule hR ha'
    have hMem_21 : b ∈ submodulePlace k F := by
      have hb' : b = (v : PlaceImpl k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 haAImpl
    exact Submodule.mem_sup.mpr ⟨⟨a, haAImpl⟩, ha', ⟨b, hMem_21⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(submodulePlace k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v hvImpl => hle hvImpl)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ gMemIdeal = gMemIdeal ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [placeInProof_20, placeInProof_20, placeInProof_20, placeInProof_20]
    ring)
  obtain ⟨-, hvan⟩ := hV k ↥(submodulePlace k F) A B π mF gMemIdeal hAMembership_3 hSubtypeIdentity_16 hAB hQ
    (fun _ hvImpl => wittVectorMembership_6 hM hZImpl f hvImpl) (fun _ hvImpl => wittVectorMembership_6 hM hZImpl Φ.x hvImpl) hcomm
    (existsSubmoduleFiniteDimensional_2 hI hF hM hA hC hR hZImpl f hQ) (existsSubmoduleFiniteDimensional_2 hI hF hM hA hC hR hZImpl Φ.x hQ)
  have hCc : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ gMemIdeal - π ∘ₗ gMemIdeal ∘ₗ π ∘ₗ mF) v : PlaceImpl k F → F) P =
      submoduleSubtypeLinearMap P f Φ.x ((v : PlaceImpl k F → F) P) := fun _ _ => rfl
  have hfin := (placeInProof_12 (k := k) hZImpl f).union (placeInProof_12 (k := k) hZImpl Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, linearMapTrace_2 (submoduleSubtypeLinearMap P f Φ.x) = Φ.finrankBound P f := fun P => by
    have h := (hL k F Φ P f Φ.x (submoduleSubtype_3 P) (submoduleSubtypeMembership P) fun _ hvImpl => submoduleSubtypeEqV P hvImpl).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := sumIdentity_557 hT _ (fun P => submoduleSubtypeLinearMap P f Φ.x) hCc hfin.toFinset
    (fun P hP => mulEqZero_72 P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (submoduleSubtype_3 P) (submoduleSubtypeMembership P) fun _ hvImpl => submoduleSubtypeEqV P hvImpl).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact valueEqZero_1031 hT _ (mulEqZero_72 P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.finrankBound P f
        = ∑ P ∈ hfin.toFinset, linearMapTrace_2 (submoduleSubtypeLinearMap P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = linearMapTrace_2 (π ∘ₗ mF ∘ₗ π ∘ₗ gMemIdeal - π ∘ₗ gMemIdeal ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := hvan

end Arithmetic.FunctionFieldCurves
