import P.ArithmeticMiyaokaYau.BranchFrames.Pull

noncomputable section

namespace Arithmetic.EffectiveFormImpl.DefsLeOfLtSuccTheory

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem lamConstGt {P : Type} [CardNatAbsCondition P] (n₀ n₁ : P → ℕ) : FormsNcardCondition fun π => toNNRealIdentity (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (lamInProof.const 5).lamInProof_2 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : roleInProof)
include H

theorem evalIdentity_3 {r N : Γ.P → ℕ} {f} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hr : lamInProof r) (hN : lamInProof N)
    (hf : ComapDistinctCondition_2 Γ C (fun π => Fin (r π)) f) : submoduleInProof_43 Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, schemeSetting (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine submoduleInProof_43.congr ?_ fun π x => rangeIff_15 _ _ _ _ _
  refine H.defs.encodeInProof (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.powDvdIdeal
  refine H.defs.encodeInProof_5 (.inlMemInr (addGt_62 N₁) (.inlMemInr (addGt_62 N₁) (addGt_62 N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.powDvdIdeal
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := lamGt_12 N₂ fun π => (t π).1
  have t₂ := lamGt_12 N₂ fun π => (t π).2.1
  have t₃ := lamGt_12 N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (submoduleGtRange H P₂ (H.matrixGtCoeff.nat t₁)))
    (H.defs.encodeInProof (.fin ((hr.comp ρ₁.powDvdIdeal).comp ρ₂.powDvdIdeal)) fun pullInProof_22 hKind i => ?_)
  exact H.matrixGtCoeff.eq (schemeSettingGt H (pull P₂ hKind) (t₁.comp hKind.powDvdIdeal) (t₂.comp hKind.powDvdIdeal) (t₃.comp hKind.powDvdIdeal)
    (((hf.pull ρ₁).pull ρ₂).denumerableIdentity hKind i)) (H.matrixGtCoeff.nat ((lamInProof.const 1).lamInProof_2 fun π => by split_ifs <;> simp))

theorem cNePolynomial {N : Γ.P → ℕ} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hN : lamInProof N) : submoduleInProof_43 Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine submoduleInProof_43.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.encodeInProof_5 (.inlMemInr (.const _) (.inlMemInr (addGt_62 hN) (addGt_62 hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.powDvdIdeal
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (lamGt_12 N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (lamGt_12 N' fun π => (t π).2.1)))))

theorem isLocalRingIdentity {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b)
    (hg : lamInProof g) (h₀ : lamInProof n₀) (h₁ : lamInProof n₁) (hN : lamInProof N)
    (he : ComapDistinctCondition_2 Γ C (fun π => IntermediateFieldAlgebraicClosure (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    submoduleInProof_43 Γ fun π x => DistCondition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : submoduleInProof_43 Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.encodeInProof (.fin P.card) fun _ ρ i => H.matrixGtCoeff.ne (P.pts.denumerableIdentity ρ i) H.matrixGtCoeff.zero
  have bs : submoduleInProof_43 Γ fun π x => ∀ w : toNNRealIdentity (n₀ π) (n₁ π), BijectiveOfRealCondition (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, schemeSetting (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.encodeInProof (lamConstGt n₀ n₁) fun Γ' ρ w => ?_
    have hw : lamInProof fun π => ((w π).1 : ℕ) := (((((lamInProof.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.powDvdIdeal).lamInProof_2
      fun π => finsuppBound (w π).2
    have hr : lamInProof fun π => dim (g (ρ.par π)) (w π) := ((lamInProof.const 2).mul hw).intermediateFieldGt.mul (hg.comp ρ.powDvdIdeal).intermediateFieldGt
    have hf : ComapDistinctCondition_2 Γ' (ρ.expMemC C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      ComapDistinctCondition_2.intro fun Γ'' ρ' i => (he.pull ρ).denumerableIdentity ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (valuationEqOne_4 H (pull P ρ) hw hr hf) (evalIdentity_3 H (pull P ρ) hr (hN.comp ρ.powDvdIdeal) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.genusImpl P.cur hg)
    (H.defs.and (cNePolynomial H P hN) (H.defs.and (existsDifferentiableOnEval H P) (H.defs.and ne (H.defs.and
      (valuationBound_2 H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.genusImpl, h.x, h.branch, h.ne, h.valuationBound_2.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem submoduleGtDistCondition {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (IntermediateFieldAlgebraicClosure (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : submonoidEnd Γ C) (hs : lamInProof s)
    (hb : ComapDistinctCondition Γ (fun π => Fin (s π)) b) (hg : lamInProof g) (h₀ : lamInProof n₀) (h₁ : lamInProof n₁) (hN : lamInProof N)
    (hR : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.expMemC C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.expMemC C π x).K),
      (LamToNatCondition Γ' (ρ.expMemC C) fun π x => (X π x).x) → (ComapDistinctCondition_2 Γ' (ρ.expMemC C)
        (fun π => IntermediateFieldAlgebraicClosure (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, DistCondition (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.expMemC C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → submoduleInProof_43 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    submoduleInProof_43 Γ fun π x => ∃ X e, DistCondition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine submoduleInProof_43.congr (R := fun π x => ∃ X, ∃ f : IntermediateFieldAlgebraicClosure (g π) (n₀ π) (n₁ π) → (C π x).K,
    DistCondition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (inlMemCone f) ∧ R π x X fun j => inlMemCone f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, distConditionGt h, by simpa only [diteEqLeftEq_6] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.submonoidEndLam N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [finsuppIdentity_4 H.toNatInProof]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ₁ (ρ₁.expMemC C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.powDvdIdeal, hb.pull ρ₁⟩
  have valuationLePow : lamInProof fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (valuationLePow.comp ρ₁.powDvdIdeal) (fun π x f h => ⟨f, toNatLeAdd H.toNatInProof H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.powDvdIdeal.comp ρ₂.powDvdIdeal
  have hf' : ComapDistinctCondition_2 Γ₂ (ρ₂.expMemC (ρ₁.expMemC C)) (fun π => IntermediateFieldAlgebraicClosure (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => inlMemCone (f π x) j.1 j.2 := by simpa only [diteEqLeftEq_6] using hf
  refine H.defs.encodeInProof_6 (isLocalRingIdentity H (e := fun π x => inlMemCone (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun pullInProof_22 hKind h => ?_
  exact hR pullInProof_22 ((hKind.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (hKind.pt x))) (fun π x => inlMemCone (f _ (hKind.pt x)))
    (P₂.x.pull hKind) (hf'.pull hKind) h

end Arithmetic.EffectiveFormImpl.DefsLeOfLtSuccTheory

namespace Arithmetic.EffectiveFormImpl

open DefsLeOfLtSuccTheory

theorem modelCardIdentity : SubConditionLiftCondition_3 := fun O H =>
  { model := cardIdentity H
    branch := existsDifferentiableOnEval H
    exact := submoduleGt_103 H
    normLePow := submoduleIdentity_141 H
    valuationBound_2 := valuationBound_2 H
    basis := valuationEqOne_4 H
    pair := graphSubmoduleGt H O.val
    fixed := isLocalRingIdentity H
    submoduleGtDistCondition := submoduleGtDistCondition H
    fderivEqZero_3 := fderivEqZero_3 H }

end Arithmetic.EffectiveFormImpl
