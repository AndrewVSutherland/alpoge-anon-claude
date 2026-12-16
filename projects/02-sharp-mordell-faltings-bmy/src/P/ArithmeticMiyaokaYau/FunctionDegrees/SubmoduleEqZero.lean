import P.ArithmeticMiyaokaYau.FunctionDegrees.TNeAlgebraMap
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory
open FunctionFieldCurves
set_option linter.unusedSectionVars false

theorem lamGtAdd_5 {P : Type} [CardNatAbsCondition P] {g : P → ℕ} (tg : lamInProof g) : lamInProof fun π => 2 * g π + 1 :=
  ((lamInProof.const 2).mul tg).add (.const 1)

theorem submoduleGt_95 (pb : SubmonoidEndSubmoduleEtaleData) {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
    {R : ∀ π x, PlaceImpl ℂ (C π x).K → Prop} (hc : submonoidEnd Γ C)
    (hR : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q, SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : submoduleInProof_43 Γ fun π x => ∃ Q, R π x Q := by
  refine submoduleInProof_43.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (FormsNcardCondition.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.denumerableIdentity (Hom.reflImpl Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem submoduleGt_20 (dl : PureEtaleCoordinatesSubmoduleData) (pb : SubmonoidEndSubmoduleEtaleData) {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
    {R : ∀ π x, PlaceImpl ℂ (C π x).K → Prop} (hc : submonoidEnd Γ C)
    (hR : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q, SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : submoduleInProof_43 Γ fun π x => ∀ Q, R π x Q :=
  submoduleInProof_43.congr (dl.not (submoduleGt_95 pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem submoduleIdentity_61 (fd : ArithmeticEffectiveFormCondition_4) (dl : PureEtaleCoordinatesSubmoduleData) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) {Γ : EtaleCoordinates}
    {C : ∀ π, Γ.X π → FieldAlgTopParData} {Q Q' : ∀ π x, PlaceImpl ℂ (C π x).K} (hc : submonoidEnd Γ C) (hQ : SubmoduleAckBoundCondition_2 Γ C Q)
    (hQ' : SubmoduleAckBoundCondition_2 Γ C Q') : submoduleInProof_43 Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr (kl.complexInProof (R := fun π x f => (Q π x).oneLeFinrank 1 f → (Q' π x).oneLeFinrank 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨pairIdentity, hPairIdentitySingle, rEqZero⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (rEqZero _).1 (h pairIdentity (hPairIdentitySingle.trans (Nat.add_le_add_right (hg π x) 1)) ((rEqZero _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨pairIdentity, -, rEqZero⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((rEqZero _).1 (h pairIdentity ((rEqZero _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K]

theorem algebraMapIff_59 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) (f : K) :
    P.oneLeFinrank 0 f ↔ ∃ c : ℂ, P.oneLeFinrank 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.ratFunc_2 ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.oneLeFinrank 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (algebraMapEqZero L P c0).ge
    have := mapLeAdd L P (leTransInProof P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem valuationIff_34 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.oneLeFinrank 1 (f - algebraMap ℂ K a) ∨ (¬P.oneLeFinrank 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.oneLeFinrank 0 f
    · exact Or.inl (L.ratFunc_2 ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold PlaceImpl.val
      rw [dif_neg]
      exact fun hc => h ((algebraMapIff_59 L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.oneLeFinrank 0 f := (algebraMapIff_59 L P f).2 ⟨a, h⟩
      have hvImpl := L.ratFunc_2 ℂ K P f h0
      have := subEqAddNeg L P hvImpl h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra hNeInProof
      exact notAlgebraMap L P (sub_ne_zero.2 hNeInProof) this
    · unfold PlaceImpl.val
      rw [dif_neg]
      exact fun hc => h ((algebraMapIff_59 L P f).2 hc)

theorem valuationIdentityLeOne_3 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.valuationIdentity t = 1)
    (h : P.oneLeFinrank 1 t → P.oneLeFinrank 0 (t / u)) : P.valuationIdentity u ≤ 1 := by
  have ht0Impl := tNeZero_2 P ht
  have h1 := h (Or.inr ht.ge)
  rw [valuationIff_3 P (div_ne_zero ht0Impl hu), valuationIdentityIdentity_2 L P ht0Impl hu, ht] at h1
  omega

theorem pairIdentityValuationIff (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {u : K} (hu : u ≠ 0) (h : P.valuationIdentity u ≤ 1) (f : K)
    (hf : P.oneLeFinrank 1 f) : P.oneLeFinrank 0 (f / u) := by
  by_cases pairIdentity : f = 0
  · left
    simp [pairIdentity]
  · rw [valuationIff_3 P pairIdentity] at hf
    rw [valuationIff_3 P (div_ne_zero pairIdentity hu), valuationIdentityIdentity_2 L P pairIdentity hu]
    omega

theorem iffValuationIdentity (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) (u : K) :
    P.valuationIdentity u = 1 ↔ u ≠ 0 ∧ P.oneLeFinrank 1 u ∧ ∀ f, P.oneLeFinrank 1 f → P.oneLeFinrank 0 (f / u) := by
  constructor
  · intro h
    have hu := tNeZero_2 P h
    exact ⟨hu, Or.inr h.ge, pairIdentityValuationIff L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.ratFunc_3 ℂ K P
    have := valuationIdentityLeOne_3 L P hu ht (h2 t)
    rw [valuationIff_3 P hu] at h1
    omega

theorem powIff_64 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {t : K} (ht : P.valuationIdentity t = 1) (n : ℤ) (f : K) :
    P.oneLeFinrank n f ↔ P.oneLeFinrank 0 (f / t ^ n) := by
  have ht0Impl := tNeZero_2 P ht
  by_cases pairIdentity : f = 0
  · simp [pairIdentity, PlaceImpl.oneLeFinrank]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ ht0Impl
    rw [valuationIff_3 P pairIdentity, valuationIff_3 P (div_ne_zero pairIdentity hp), valuationIdentityIdentity_2 L P pairIdentity hp, valuationIdentityIdentity L P ht0Impl, ht]
    omega

theorem valuationIdentityIff_4 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) (n : ℤ) (f : K) :
    P.oneLeFinrank n f ↔ ∃ t, P.valuationIdentity t = 1 ∧ P.oneLeFinrank 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.ratFunc_3 ℂ K P
    exact ⟨t, ht, (powIff_64 L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (powIff_64 L P ht n f).2 h

theorem valuationIdentityIff_20 (P : PlaceImpl ℂ K) (f : K) : P.valuationIdentity f = 0 ↔ f = 0 ∨ (P.oneLeFinrank 0 f ∧ ¬P.oneLeFinrank 1 f) := by
  by_cases pairIdentity : f = 0
  · simp [pairIdentity, valuationEqWithZero]
  · rw [valuationIff_3 P pairIdentity, valuationIff_3 P pairIdentity]
    simp only [pairIdentity, false_or]
    constructor <;> intro h <;> omega

theorem discrIff (L : CardInjectiveSupportMonomialPrimes) (X : Frame ℂ K) (P : PlaceImpl ℂ K) :
    X.K P = 0 ↔ ∃ u, P.valuationIdentity u = 1 ∧ P.valuationIdentity (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.ratFunc_3 ℂ K P
    have := L.ratFunc_9 ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.ratFunc_9 ℂ K X P u hu, h, neg_zero]

end

variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData} {Q : ∀ π x, PlaceImpl ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem submoduleGt_79 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) (hc : submonoidEnd Γ C) (hQ : SubmoduleAckBoundCondition_2 Γ C Q) (hφ : LamToNatCondition Γ C φ) :
    submoduleInProof_43 Γ fun π x => (Q π x).oneLeFinrank 0 (φ π x) := by
  refine submoduleInProof_43.congr ?_ fun π x => algebraMapIff_59 L (Q π x) (φ π x)
  exact dl.complexInProof_2 fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem graphHcGt (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) (hc : submonoidEnd Γ C) (hQ : SubmoduleAckBoundCondition_2 Γ C Q) (hφ : LamToNatCondition Γ C φ) :
    SubmoduleAckBoundCondition Γ fun π x => (Q π x).val (φ π x) := by
  refine tendstoGtCoeff.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine submoduleInProof_43.congr ?_ fun π x => valuationIff_34 L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (submoduleGt_79 L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (tendstoGtCoeff.eq ha tendstoGtCoeff.zero))

theorem submoduleEqOne_3 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) (hc : submonoidEnd Γ C) (hQ : SubmoduleAckBoundCondition_2 Γ C Q) (hφ : LamToNatCondition Γ C φ) :
    submoduleInProof_43 Γ fun π x => (Q π x).valuationIdentity (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr ?_ fun π x => iffValuationIdentity L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.complexInProof (fun π => 2 * g π + 1) hc (lamGtAdd_5 tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (submoduleGt_79 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact genInProof_2 _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact pairIdentityValuationIff L _ hu (valuationIdentityLeOne_3 L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem submoduleGt_44 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) {n : Γ.P → ℤ} (hc : submonoidEnd Γ C) (matrixInProof_26 : lamInProof n) (hQ : SubmoduleAckBoundCondition_2 Γ C Q) (hφ : LamToNatCondition Γ C φ) :
    submoduleInProof_43 Γ fun π x => (Q π x).oneLeFinrank (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr ?_ fun π x => valuationIdentityIff_4 L (Q π x) (n π) (φ π x)
  refine kl.complexInProof_2 (fun π => 2 * g π + 1) hc (lamGtAdd_5 tg) ?_ fun Γ' ρ t ht =>
    dl.and (submoduleEqOne_3 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (submoduleGt_79 L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (matrixInProof_26.comp ρ.powDvdIdeal))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (powIff_64 L _ ht' _ _).1 ((powIff_64 L _ ht _ _).2 h)⟩

theorem submoduleEqZero_21 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) (hc : submonoidEnd Γ C) (hQ : SubmoduleAckBoundCondition_2 Γ C Q) (hφ : LamToNatCondition Γ C φ) :
    submoduleInProof_43 Γ fun π x => (Q π x).valuationIdentity (φ π x) = 0 := by
  refine submoduleInProof_43.congr ?_ fun π x => valuationIdentityIff_20 (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (submoduleGt_79 L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem submoduleEqZero_14 (L : CardInjectiveSupportMonomialPrimes) (dl : PureEtaleCoordinatesSubmoduleData) (fd : ArithmeticEffectiveFormCondition_4) (kl : ModelConditionSubmonoidEndLamParData) (pb : SubmonoidEndSubmoduleEtaleData) {X : ∀ π x, Frame ℂ (C π x).K} (hc : submonoidEnd Γ C) (hX : LamToNatCondition Γ C fun π x => (X π x).x)
    (hQ : SubmoduleAckBoundCondition_2 Γ C Q) : submoduleInProof_43 Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.modelCondition hc
  refine submoduleInProof_43.congr ?_ fun π x => discrIff L (X π x) (Q π x)
  refine kl.complexInProof_2 (fun π => 2 * g π + 1) hc (lamGtAdd_5 tg) ?_ fun Γ' ρ u hu =>
    dl.and (submoduleEqOne_3 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (submoduleEqZero_21 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.aevalEqPolynomial (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.ratFunc_9 ℂ _ (X π x) (Q π x) u hu
  have e2 := L.ratFunc_9 ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory
