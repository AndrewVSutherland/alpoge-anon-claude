import P.CurvesOverFunctionFields.CurveUltraproducts.Frames
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition.IUnionCongrImageIUnionTheory

open FunctionFieldCurves Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

omit [IrreducibleSubmoduleCondition k K] in
theorem algebraMapNeZero_26 (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def detLogIff (X : Frame k K) (c : k) : Set (PlaceImpl k K) := {y | y.oneLeFinrank 1 (X.x - algebraMap k K c)}

theorem sMembership (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (c : k) : (detLogIff X c).Finite :=
  (hL.ratFunc_4 k K _ (algebraMapNeZero_26 X c)).subset fun P hP => by
    have h1 := (P.valuationIdentityIff (algebraMapNeZero_26 X c)).mp hP
    show P.valuationIdentity (X.x - algebraMap k K c) ≠ 0
    omega

omit [IrreducibleSubmoduleCondition k K] in
theorem sumIdentityEqSum_3 (X : Frame k K) (c : k) (ψ : PlaceImpl k K → k) : sumIdentity_5 X c ψ = ∑ᶠ y ∈ detLogIff X c, ψ y := rfl

theorem iffLeTransAlgebraMap (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (c : k) (P : PlaceImpl k K) :
    P ∈ detLogIff X c ↔ P.oneLeFinrank 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 h⟩
    have h1 := hL.addValuationWithTop k K P 0 _ _ (P.leTransInProof (by norm_num) h) (P.algebraMapInProof_4 hL.ratFunc c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, hvImpl⟩
    have h1 := P.algebraMapInProof_8 hL.ratFunc_2 h0
    rwa [hvImpl] at h1

variable {s : ℕ}

def valuationIdentity_4 (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def oneLeValuation (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (PlaceImpl k K) :=
  if valuationIdentity_4 b p ∈ Set.range b then ∅ else detLogIff X (valuationIdentity_4 b p)

theorem addIdentity_1205 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    normLePow X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), oneLeValuation X b p := by
  ext P
  simp only [normLePow, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, hvImpl⟩
    have hp : valuationIdentity_4 b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [valuationIdentity_4, hvImpl]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [oneLeValuation, hp ▸ hnr, ↓reduceIte]
    exact (iffLeTransAlgebraMap hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [oneLeValuation] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, hvImpl⟩ := (iffLeTransAlgebraMap hL X _ P).mp hp
      exact ⟨h0, hvImpl ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [hvImpl]; rfl⟩

theorem addIdentityFiniteIUnion (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (normLePow X b L).Finite := by
  rw [addIdentity_1205 hL]
  refine Set.finite_iUnion fun p => ?_
  rw [oneLeValuation]
  split_ifs
  · exact Set.finite_empty
  · exact sMembership hL X _

end One

section IsClosedIsOpenCondition

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IrreducibleSubmoduleCondition k₀ F₀]
  [∀ i, IrreducibleSubmoduleCondition k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)}

theorem algebraMapHfdefEq (hL : CardInjectiveSupportMonomialPrimes) (subfieldInProof_129 : subfieldInProof_3 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hspImpl : SubringIsHomogeneousOneData U φ Φ sp) (c : k₀) : ∀ᶠ i in U, detLogIff (X i) (φ i c) = sp i '' detLogIff X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with hfdefImpl
  have rEqZero : f ≠ 0 := algebraMapNeZero_26 X₀ c
  have hZImpl := hL.ratFunc_4 k₀ F₀ f rEqZero
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [subfieldInProof_129.hom.intermediateFieldGt X₀.x (algebraMap k₀ F₀ c), hx, subfieldInProof_129.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : PlaceImpl k₀ F₀ | P.valuationIdentity f ≠ 0}, ((sp i P).oneLeFinrank 1 (Φ i f) ↔ P.oneLeFinrank 1 f) :=
    (eventually_all_finite hZImpl).mpr fun P _ => hspImpl.ge P 1 f
  filter_upwards [hf, h1, hspImpl.gEqInl f, subfieldInProof_129.hom.lamNeZero rEqZero] with i hfi hValueNeZero_36 carrierInProof_18 hNeInProof
  ext Q
  simp only [detLogIff, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← hfdefImpl]
  constructor
  · intro hQ
    have hQ1Impl := (Q.valuationIdentityIff hNeInProof).mp hQ
    obtain ⟨P, hP, rfl⟩ := carrierInProof_18 Q (by omega)
    exact ⟨P, (hValueNeZero_36 P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.valuationIdentityIff rEqZero).mp hP
    exact (hValueNeZero_36 P (show P.valuationIdentity f ≠ 0 by omega)).mpr hP

omit [IrreducibleSubmoduleCondition k₀ F₀] [∀ i, IrreducibleSubmoduleCondition k (F i)] in
theorem injOnInProof_6 (hspImpl : SubringIsHomogeneousOneData U φ Φ sp) {S : Set (PlaceImpl k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (hspImpl.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra hNeInProof
  exact hi P hP P' hP' hNeInProof he

theorem sumIdentityIdentity_5 (hL : CardInjectiveSupportMonomialPrimes) (subfieldInProof_129 : subfieldInProof_3 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hspImpl : SubringIsHomogeneousOneData U φ Φ sp) (c : k₀) (matrixInProof_953 : PlaceImpl k₀ F₀ → k₀) (ψ : ∀ i, PlaceImpl k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (matrixInProof_953 P)) :
    ∀ᶠ i in U, sumIdentity_5 (X i) (φ i c) (ψ i) = φ i (sumIdentity_5 X₀ c matrixInProof_953) := by
  have hS := sMembership hL X₀ c
  filter_upwards [algebraMapHfdefEq hL subfieldInProof_129 hx hspImpl c, injOnInProof_6 hspImpl hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, subfieldInProof_129.const.mprInProof hS.toFinset matrixInProof_953] with i h1 h2 h3 h4
  rw [sumIdentityEqSum_3, sumIdentityEqSum_3, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem schemeSettingIdentity (hL : CardInjectiveSupportMonomialPrimes) (subfieldInProof_129 : subfieldInProof_3 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hspImpl : SubringIsHomogeneousOneData U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, schemeSetting (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (schemeSetting X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [hspImpl.val P f, hspImpl.val P (z 0), hspImpl.val P (z 1),
      subfieldInProof_129.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      subfieldInProof_129.const.mul (P.val f) (P.val (z 0) ^ J.2.1), subfieldInProof_129.const.pow (P.val (z 0)) J.2.1,
      subfieldInProof_129.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 h6Impl h7
    rw [h4, h5, h6Impl, h7, h1, h2, h3]
  filter_upwards [sumIdentityIdentity_5 hL subfieldInProof_129 hx hspImpl (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, subfieldInProof_129.const.natCast J.1] with i h1 h2
  simp only [schemeSetting]
  rw [← h2]
  exact h1

theorem valuationIdentityFilterUpwardsGt (hL : CardInjectiveSupportMonomialPrimes) (subfieldInProof_129 : subfieldInProof_3 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hspImpl : SubringIsHomogeneousOneData U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, oneLeValuation (X i) (fun j => φ i (b j)) p = sp i '' oneLeValuation X₀ b p := by
  have ht : ∀ᶠ i in U, valuationIdentity_4 (fun j => φ i (b j)) p = φ i (valuationIdentity_4 b p) := by
    filter_upwards [subfieldInProof_129.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      subfieldInProof_129.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), subfieldInProof_129.const.intermediateFieldGt (b p.2.1) (b p.1),
      subfieldInProof_129.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [valuationIdentity_4, valuationIdentity_4, h1, h2, h3, h4]
  by_cases hr : valuationIdentity_4 b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : valuationIdentity_4 (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : valuationIdentity_4 b p ∈ Set.range b := ⟨m, hm⟩
    simp only [oneLeValuation, h1, h2, ↓reduceIte, Set.image_empty]
  · have hNeInProof : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (valuationIdentity_4 b p) :=
      eventually_all.mpr fun m => subfieldInProof_129.const.evalIffFilter fun h => hr ⟨m, h⟩
    filter_upwards [ht, hNeInProof, algebraMapHfdefEq hL subfieldInProof_129 hx hspImpl (valuationIdentity_4 b p)] with i h1 h2 h3
    have h4 : valuationIdentity_4 (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [oneLeValuation, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem filterUpwardsEventuallyAllGt_2 (hL : CardInjectiveSupportMonomialPrimes) (subfieldInProof_129 : subfieldInProof_3 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hspImpl : SubringIsHomogeneousOneData U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, normLePow (X i) (fun j => φ i (b j)) L = sp i '' normLePow X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => valuationIdentityFilterUpwardsGt hL subfieldInProof_129 hx hspImpl b (L := L) p] with i hi
  rw [addIdentity_1205 hL, addIdentity_1205 hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end IsClosedIsOpenCondition

end Arithmetic.Parshin.UnivFilterCondition.IUnionCongrImageIUnionTheory

namespace Arithmetic.Parshin.UnivFilterCondition

open FunctionFieldCurves IUnionCongrImageIUnionTheory

theorem arithmeticInProof_116 : ValIsCMConditionCondition := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ subfieldInProof_129 X₀ X sp hx hspImpl
  exact ⟨fun c matrixInProof_953 ψ hψ => sumIdentityIdentity_5 hL subfieldInProof_129 hx hspImpl c matrixInProof_953 ψ hψ, fun z J f => schemeSettingIdentity hL subfieldInProof_129 hx hspImpl z J f,
    fun s b L => ⟨addIdentityFiniteIUnion hL X₀ b L, filterUpwardsEventuallyAllGt_2 hL subfieldInProof_129 hx hspImpl b L⟩⟩

end Arithmetic.Parshin.UnivFilterCondition
