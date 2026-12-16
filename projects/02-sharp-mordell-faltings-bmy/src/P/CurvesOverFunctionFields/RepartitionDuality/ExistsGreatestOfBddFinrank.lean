import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem placeIff_3 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (E : EqnLocallyOpensToBaseData k F)
    (α : PlaceImpl k F → F) : α ∈ submodulePlace_2 E ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.inlInProof_5 _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem submoduleSpanMonoLe_3 {E E' : EqnLocallyOpensToBaseData k F} (h : E ≤ E') : submodulePlace_2 E ≤ submodulePlace_2 E' :=
  Submodule.span_mono fun _ hα P => P.leTransInProof (by have := h P; omega) (hα P)

omit [IrreducibleSubmoduleCondition k F] in
private theorem degreeNonneg {D : EqnLocallyOpensToBaseData k F} (h : 0 ≤ D) : 0 ≤ D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [IrreducibleSubmoduleCondition k F] in
private theorem finsuppEqMul (P : PlaceImpl k F) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) = 1 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

private theorem finsuppLeSubmodule (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition)
    (hP : PlaceValuationIdentityCondition_5) (E : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F) :
    ∃ e : PlaceImpl k F → F,
      submodulePlace_2 (E + Finsupp.single P 1) ≤ submodulePlace_2 E ⊔ Submodule.span k {e} := by
  have hz : P.valuationIdentity P.aevalIff_4 = 1 := P.evalIdentity_6 hP
  have hz0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hP
  set e : PlaceImpl k F → F := Pi.single P (P.aevalIff_4 ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [submodulePlace_2, Submodule.span_le]
  intro α hα
  have hIdealIdentity_33 : P.oneLeFinrank (-(E P + 1)) (α P) := by simpa using hα P
  have hzmImpl : P.oneLeFinrank (E P + 1) (P.aevalIff_4 ^ (E P + 1)) :=
    Or.inr (by rw [P.valuationIdentityIdentity hM hz0Impl, hz, mul_one])
  have hznImpl : P.oneLeFinrank (-(E P + 1)) (P.aevalIff_4 ^ (-(E P + 1))) :=
    Or.inr (by rw [P.valuationIdentityIdentity hM hz0Impl, hz, mul_one])
  have h0 : P.oneLeFinrank 0 (α P * P.aevalIff_4 ^ (E P + 1)) := by simpa using P.algebraMapInProof_3 hM hIdealIdentity_33 hzmImpl
  have h1 := P.algebraMapInProof_8 hV h0
  set c := P.val (α P * P.aevalIff_4 ^ (E P + 1))
  have hmem : α - c • e ∈ submodulePlace_2 E := by
    rw [placeIff_3 hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.aevalIff_4 ^ (E P + 1) - algebraMap k F c) * P.aevalIff_4 ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ hz0Impl, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.algebraMapInProof_3 hM h1 hznImpl
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have hFinsuppIdentity_3 : Q.oneLeFinrank (-((E + Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at hFinsuppIdentity_3
      simpa [he, Pi.single_eq_of_ne hQ] using hFinsuppIdentity_3
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem placeCard (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition)
    (hP : PlaceValuationIdentityCondition_5) (n : ℕ) : ∀ E B : EqnLocallyOpensToBaseData k F, E ≤ B → (B - E).asIdealEqP = n →
      ∃ s : Finset (PlaceImpl k F → F), (s.card : ℤ) ≤ (B - E).asIdealEqP ∧
        submodulePlace_2 B ≤ submodulePlace_2 E ⊔ Submodule.span k (s : Set (PlaceImpl k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B algebraMapInProof_155 hdegImpl
  by_cases hBEImpl : B = E
  · subst hBEImpl
    exact ⟨∅, by simp [EqnLocallyOpensToBaseData.asIdealEqP], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact hBEImpl (Finsupp.ext fun Q => le_antisymm (hno Q) (algebraMapInProof_155 Q))
  have hFinsuppEqBy_3 : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using algebraMapInProof_155 Q
  have coeffInProof_54 : (B - (E + Finsupp.single P 1)).asIdealEqP = (B - E).asIdealEqP - 1 := by
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.mLeAdd, finsuppEqMul, EqnLocallyOpensToBaseData.aevalLeTotalDegree]; ring
  have hnn := degreeNonneg (sub_nonneg.mpr hFinsuppEqBy_3)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).asIdealEqP.toNat (by omega) _ B hFinsuppEqBy_3
    (by omega)
  obtain ⟨e, he⟩ := finsuppLeSubmodule hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc submodulePlace_2 B ≤ submodulePlace_2 (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (submodulePlace_2 E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = submodulePlace_2 E ⊔ Submodule.span k ((insert e s : Finset _) : Set (PlaceImpl k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem bBound_30 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace k F) (B : EqnLocallyOpensToBaseData k F) :
    ∃ B₁ : EqnLocallyOpensToBaseData k F, B ≤ B₁ ∧ α ∈ submodulePlace_2 B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : PlaceImpl k F => max 0 (-(P.valuationIdentity (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.oneLeFinrank 0 (x P)
      rintro (h | h)
      · rw [h, P.valuationEqWithZero] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl k F => max 0 (-(P.valuationIdentity (x P))), le_sup_left, ?_⟩
    rw [placeIff_3 hM hA hC]
    intro P
    have hB : max 0 (-(P.valuationIdentity (x P))) ≤ (B ⊔ EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl k F =>
        max 0 (-(P.valuationIdentity (x P)))) P := by
      rw [Finsupp.sup_apply, EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.valuationIdentity (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (submoduleSpanMonoLe_3 le_sup_left hx) (submoduleSpanMonoLe_3 le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem finiteDimensionalSubmodule_5 {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have hkerImpl : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ hkerImpl.symm).trans f.quotKerEquivRange).symm

private theorem wittVectorMembership_8 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition)
    (hP : PlaceValuationIdentityCondition_5) (hI : PlaceCondition_2) (hL : FiniteDimensionalCondition) {B B₁ : EqnLocallyOpensToBaseData k F} (htargetInProof : B ≤ B₁)
    (hdegImpl : (B₁ - B).asIdealEqP ≤ (Module.finrank k (pImpl k B₁) : ℤ) - Module.finrank k (pImpl k B))
    {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace_2 B₁) : α ∈ submodulePlace_2 B ⊔ wittVector_3 k F := by
  obtain ⟨s, hs, hle⟩ := placeCard hM hA hC hV hP _ B B₁ htargetInProof
    (Int.toNat_of_nonneg (degreeNonneg (sub_nonneg.mpr htargetInProof))).symm
  let c : F →ₗ[k] (PlaceImpl k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (PlaceImpl k F → F))).map (submodulePlace_2 B).mkQ
  have hT : ∀ x ∈ submodulePlace_2 B₁, (submodulePlace_2 B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (submodulePlace_2 B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have hCBound_2 : ∀ (D : EqnLocallyOpensToBaseData k F) (f : F), c f ∈ submodulePlace_2 D ↔ f ∈ pImpl k D := by
    intro D f
    rw [placeIff_3 hM hA hC, hI k F]
    rfl
  let ψ : pImpl k B₁ →ₗ[k] (PlaceImpl k F → F) ⧸ submodulePlace_2 B := (submodulePlace_2 B).mkQ ∘ₗ c ∘ₗ (pImpl k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((hCBound_2 B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have hkerImpl : (LinearMap.ker ψ).map (pImpl k B₁).subtype ≤ pImpl k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (submodulePlace_2 B).mkQ (c f) = 0 := hf
    exact (hCBound_2 B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have hkerle := Submodule.finrank_mono hkerImpl
  rw [Submodule.finrank_map_subtype_eq] at hkerle
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have hTleImpl : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (submodulePlace_2 B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ submodulePlace_2 B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (submodulePlace_2 B).mkQ (c f) = (submodulePlace_2 B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem existsGreatestOfBddFinrank : FinrankConditionPlaceCondition_4 := by
  intro hAI isOfFinAddOrderInProof_5 hL stepsInProof _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := isOfFinAddOrderInProof_5 k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : EqnLocallyOpensToBaseData k F, z = E.asIdealEqP + 1 - Module.finrank k (pImpl k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have regularOnAlgebraMap_2 : ∀ B, B₀ ≤ B → (Module.finrank k (pImpl k B) : ℤ) = B.asIdealEqP + 1 - g := by
    intro B hB
    have h1 := stepsInProof k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree] at h1
    omega
  have hvan : ∀ B, B₀ ≤ B → submodulePlace k F ≤ submodulePlace_2 B ⊔ wittVector_3 k F := by
    intro B hB α hα
    obtain ⟨B₁, hBBound_19, hα₁⟩ := bBound_30 hM hA hC hα B
    refine wittVectorMembership_8 hM hA hC hV hP hI hL hBBound_19 ?_ hα₁
    have := regularOnAlgebraMap_2 B hB
    have := regularOnAlgebraMap_2 B₁ (hB.trans hBBound_19)
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := placeCard hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (degreeNonneg (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (subringInProof_12 k E) := by
    have h : submodulePlace k F ≤ (submodulePlace_2 E ⊔ wittVector_3 k F) ⊔ Submodule.span k (s : Set (PlaceImpl k F → F)) :=
      (hvan _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact finiteDimensionalSubmodule_5 h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have hzeroImpl : finrankSubring k (E ⊔ B₀) = 0 := by
    unfold finrankSubring
    have htop := Submodule.comap_subtype_eq_top.mpr (hvan (E ⊔ B₀) le_sup_right)
    have : Subsingleton (subringInProof_12 k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := regularOnAlgebraMap_2 (E ⊔ B₀) le_sup_right
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hzeroImpl] at hidx
  push_cast at hidx
  omega

end Arithmetic.FunctionFieldCurves
