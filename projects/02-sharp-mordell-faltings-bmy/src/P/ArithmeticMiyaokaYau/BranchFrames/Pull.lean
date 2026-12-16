import P.ArithmeticMiyaokaYau.BranchFrames.InlMemCone

noncomputable section

namespace Arithmetic.EffectiveFormImpl.DefsLeOfLtSuccTheory

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

variable {Γ Γ' : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (ρ : Hom Γ' Γ) : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ' (ρ.expMemC C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.powDvdIdeal, P.pts.pull ρ⟩

theorem lamGt_12 {P : Type} [CardNatAbsCondition P] {n : P → ℕ} (h : lamInProof n) (j : ∀ π, Fin (n π + 1)) : lamInProof fun π => (j π : ℕ) :=
  h.lamInProof_2 fun π => Nat.le_of_lt_succ (j π).2

theorem addGt_62 {P : Type} [CardNatAbsCondition P] {n : P → ℕ} (h : lamInProof n) : FormsNcardCondition fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem lamGtUniv {P : Type} [CardNatAbsCondition P] {n : P → ℕ} (h : lamInProof n) :
    lamInProof fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : roleInProof)
include H

theorem cardIdentity {n : Γ.P → ℕ} {a} (hC : submonoidEnd Γ C) (hn : lamInProof n)
    (ha : ComapDistinctCondition Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : submoduleInProof_43 Γ fun π x => ModelInProof (a π x) (C π x).z := by
  have mvPolynomialLeFinrank := (addGt_62 hn).inlMemInr (addGt_62 hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC mvPolynomialLeFinrank (ComapDistinctCondition_2.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine submoduleInProof_43.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.encodeInProof_5 mvPolynomialLeFinrank fun Γ' ρ t => H.matrixGtCoeff.ne (ha.denumerableIdentity ρ t) H.matrixGtCoeff.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.powDvdIdeal
    exact H.fn.smul c (ha.denumerableIdentity ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (lamGt_12 hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (lamGt_12 hn' fun π => (t π).2)))

theorem submoduleGtRange (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) {a} (ha : SubmoduleAckBoundCondition Γ a) : submoduleInProof_43 Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.encodeInProof_5 (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.matrixGtCoeff.eq (P.pts.denumerableIdentity ρ i) (ha.pull ρ)

theorem existsDifferentiableOnEval (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) : submoduleInProof_43 Γ fun π x => AnalyticOnNhdSubfieldCondition (X π x) (b π x) := by
  refine submoduleInProof_43.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : PlaceImpl ℂ (C π x).K, (y.oneLeFinrank 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.oneLeFinrank (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.hasDerivAtEqEta y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.encodeInProof (.inlMemInr (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.complexInProof P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.matrixGtCoeff.eq (P.pts.denumerableIdentity ρ fun π => (t π).1) (P.pts.denumerableIdentity ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.valuationIdentity_20 P'.cur P'.x hQ)) (submoduleGtRange H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem submoduleGt_103 {N : Γ.P → ℕ} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hN : lamInProof N) :
    submoduleInProof_43 Γ fun π x => PlaceCondition_7 (N π) (X π x) (b π x) := by
  unfold PlaceCondition_7
  refine H.defs.encodeInProof (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.pts.denumerableIdentity ρ i
  refine H.defs.or (H.defs.encodeInProof_7 (hN.comp ρ.powDvdIdeal) fun Γ'' ρ' n hn => H.matrixGtCoeff.eq (hb.pull ρ') (H.matrixGtCoeff.nat hn))
    (H.pl.complexInProof_2 P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.valuationIdentity_20 P''.cur P''.x hQ))
    (H.matrixGtCoeff.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem submoduleIdentity_141 {L M : Γ.P → ℕ} {Q} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hL : lamInProof L) (hM : lamInProof M)
    (hQ : ComapDistinctCondition_3 Γ C (fun π => Fin (M π)) Q) : submoduleInProof_43 Γ fun π x => Set.range (Q π x) = normLePow (X π x) (b π x) (L π) := by
  refine submoduleInProof_43.congr (R := fun π x => ∀ y : PlaceImpl ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.oneLeFinrank 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.complexInProof P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have hvImpl := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.powDvdIdeal
    refine H.defs.iff (H.defs.encodeInProof_5 (.fin (hM.comp ρ.powDvdIdeal)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (submoduleGtRange H P' hvImpl))
        (H.defs.encodeInProof_5 (.inlMemInr (.fin P'.card) (.inlMemInr (.fin P'.card) (addGt_62 hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).denumerableIdentity ρ' j) (hy.pull ρ')
    · have h1 := P'.pts.denumerableIdentity ρ' fun π => (t π).1
      exact H.matrixGtCoeff.eq (hvImpl.pull ρ') (H.matrixGtCoeff.add h1 (H.matrixGtCoeff.mul (H.matrixGtCoeff.nat (lamGt_12 (hL'.comp ρ'.powDvdIdeal)
        fun π => (t π).2.2)) (H.matrixGtCoeff.sub (P'.pts.denumerableIdentity ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem valuationBound_2 {w L : Γ.P → ℕ} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hL : lamInProof L) :
    submoduleInProof_43 Γ fun π x => AtTopMeasureCondition (X π x) (s π) (w π) (L π) := by
  refine submoduleInProof_43.congr (R := fun π x => ∃ d ≤ L π, toNatInProof ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [valuationBoundIff, finsuppIdentity_4 H.toNatInProof]
  exact H.defs.encodeInProof_7 hL fun Γ' ρ d hd => H.defs.and (H.pl.hSubmoduleGtToNat (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem valuationEqOne_4 {w r : Γ.P → ℕ} {f} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hw : lamInProof w) (hr : lamInProof r)
    (hf : ComapDistinctCondition_2 Γ C (fun π => Fin (r π)) f) : submoduleInProof_43 Γ fun π x => BijectiveOfRealCondition (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.formsImpl P.cur P.x hw (.fin hr) hf)

theorem sumIdentityGt_2 (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) {c} (hc : SubmoduleAckBoundCondition Γ c) {ψ : ∀ π x, PlaceImpl ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q, SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q → SubmoduleAckBoundCondition Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    SubmoduleAckBoundCondition Γ fun π x => sumIdentity_5 (X π x) (c π x) (ψ π x) :=
  H.pl.sumIdentity_5 P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (yNotMemAlgebraMap _ _)) h

theorem schemeSettingGt (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) {l m n : Γ.P → ℕ} (hl : lamInProof l) (hm : lamInProof m) (hn : lamInProof n) {φ}
    (hφ : LamToNatCondition Γ C φ) : SubmoduleAckBoundCondition Γ fun π x => schemeSetting (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine sumIdentityGt_2 H P (H.matrixGtCoeff.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.matrixGtCoeff.mul (H.matrixGtCoeff.mul (H.pl.val c hQ (hφ.pull ρ)) (H.matrixGtCoeff.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.powDvdIdeal))) (H.matrixGtCoeff.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.powDvdIdeal))

theorem graphSubmoduleGt (hvImpl : Val.ModelCondition) {u φ} (P : EffectiveFormImpl.EtaleCoordinatesFrameCurParData Γ C X s b) (hu : ComapDistinctCondition Γ (fun π => Fin (s π)) u)
    (hφ : LamToNatCondition Γ C φ) (h : ∀ π x, AnalyticOnNhdSubfieldCondition (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    SubmoduleAckBoundCondition Γ fun π x => evalEqZero (X π x) (b π x) (u π x) (φ π x) := by
  refine H.matrixGtCoeff.graph fun Γ₁ ρ₁ a ha => submoduleInProof_43.congr ?_ fun π x => sumIdentityEqSum_2 hvImpl (h _ _).1 (h _ _).2 _ _
  refine H.defs.encodeInProof_4 fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have lamSubmodule := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.complexInProof fun pullInProof_22 hKind c hc => ?_) (H.matrixGtCoeff.eq (ha.pull ρ₂)
    (H.matrixGtCoeff.sum (lamGtUniv P₂.card) fun pullInProof_22 hKind i _ => H.matrixGtCoeff.mul (lamSubmodule.denumerableIdentity hKind i) (hr.denumerableIdentity hKind i)))
  have P₃ := pull P₂ hKind
  refine H.defs.imp (H.defs.not (submoduleGtRange H P₃ hc)) (H.matrixGtCoeff.eq (sumIdentityGt_2 H P₃ hc fun hGt_16 defsImp Q hQ => ?_)
    (H.matrixGtCoeff.sum (lamGtUniv P₃.card) fun hGt_16 defsImp i _ => ?_))
  · exact H.pl.val (P₃.cur.pull defsImp) hQ ((φ₂.pull hKind).pull defsImp)
  · exact H.matrixGtCoeff.div ((hr.pull hKind).denumerableIdentity defsImp i) (H.matrixGtCoeff.sub (hc.pull defsImp) (P₃.pts.denumerableIdentity defsImp i))

theorem fderivEqZero_3 {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : lamInProof s) (hr : lamInProof r) (hn : lamInProof n') (ha : lamInProof a)
    (hp : ∀ π j, primrecInProof_2 (p π j) ≤ a π) (hb : ComapDistinctCondition Γ (fun π => Fin (s π)) b)
    (hu : ComapDistinctCondition Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    submoduleInProof_43 Γ fun π x => LinearIndependentAevalCondition (p π) (b π x) (u π x) := by
  have d : ComapDistinctCondition Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := ComapDistinctCondition.intro fun Γ' ρ j =>
    H.matrixGtCoeff.aeval _ (((ha.add (ha.mul ha)).comp ρ.powDvdIdeal).lamInProof_2 fun π => primrecLeAdd _ _ (hp _ _)) (hb.pull ρ)
  unfold LinearIndependentAevalCondition
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.matrixGtCoeff.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.matrixGtCoeff.indep (.fin hn) (.fin hs) d) (H.defs.encodeInProof (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.matrixGtCoeff.eq (H.matrixGtCoeff.aeval _ ((ha.comp ρ₁.powDvdIdeal).lamInProof_2 fun π => hp _ _) (hb.pull ρ₁)) H.matrixGtCoeff.zero)
    (H.defs.encodeInProof (.fin (hr.comp ρ₁.powDvdIdeal)) fun Γ₂ ρ₂ l => ?_)
  refine H.matrixGtCoeff.eq (H.matrixGtCoeff.sum (lamGtUniv ((hs.comp ρ₁.powDvdIdeal).comp ρ₂.powDvdIdeal)) fun pullInProof_22 hKind i _ => ?_) H.matrixGtCoeff.zero
  exact H.matrixGtCoeff.mul (((hu.pull ρ₁).pull ρ₂).denumerableIdentity hKind fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).denumerableIdentity hKind fun π => (j _, i π))

end Arithmetic.EffectiveFormImpl.DefsLeOfLtSuccTheory
