import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace submoduleMembershipAlgebraMap

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem existsValuationSubring_7 (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (haddImpl : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => haddImpl _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem valueNeZero_167 (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : ValuationRedRedData F S}
    (hV : ValuationAlgebraMapInjRedData b M) {β : S.endInProof} {a : F} (ha0 : a ≠ 0) (hvImpl : M.v β.1 a ≤ 1)
    (hr : β.2.oneLeFinrank 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.oneLeFinrank 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm hvImpl ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.redIff hvImpl).mp e1
  rw [hV.redIdentity_2 e1] at hr'
  have h1 := (β.2.valuationIdentityIff hr0).mp hr
  have h2 := (β.2.valuationIdentityIff (inv_ne_zero hr0)).mp hr'
  rw [β.2.orderIdentity hC.unfoldVAdd hr0] at h2
  unfold ValuationRedRedData.ev
  exact (β.2.valuationIdentityIff_2 hC hr0 hr).mpr (by omega)

theorem valuationSubringIffRed (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    (hV : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (β : S.endInProof) :
    ∀ f, f ∈ valuationSubringInProof_17 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.oneLeFinrank 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.oneLeFinrank 0 (M.red i f) := by
    refine existsValuationSubring_7 {f | M.v i f ≤ 1 ∧ P.oneLeFinrank 0 (M.red i f)}
      ⟨by simp, by rw [hV.redEqZero]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.redEqOne]; simpa using P.algebraMapInProof_4 hC.ratFunc (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
      exact ⟨hV.addLeOne h1 h1Impl, by
        rw [hV.polynomialIdentityIdentity_2 i a a' h1 h1Impl]; exact hC.addValuationWithTop L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
      exact ⟨hV.mulLeOne h1 h1Impl, by
        rw [hV.polynomialIdentityIdentity i a a' h1 h1Impl]; simpa using P.algebraMapInProof_3 hC.unfoldVAdd h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.redIdentity_7 h1]; exact P.unfoldMapNeg hC.unfoldVAdd h2⟩
    · intro f
      by_cases rEqZero : f = 0
      · left
        rw [rEqZero]
        exact ⟨by simp, by rw [hV.redEqZero]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.polynomialIdentityEqZero i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.redIff heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.valuationIdentity (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.redIdentity_2 heq, P.orderIdentity hC.unfoldVAdd hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.polynomialIdentityEqZero i _ hl.le).mpr hl)⟩
  unfold valuationSubringInProof_17
  exact Classical.epsilon_spec hex

variable [IrreducibleSubmoduleCondition Ω F]

theorem padicValRatDistinct (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ valuationSubringInProof_38 x b ↔ x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.unfoldVAdd
  have hA := hC.addValuationWithTop
  have hK := hC.ratFunc
  have hS := hC.ratFunc_2
  have h0 : x.val (0 : F) = 0 := (x.iffAlgebraMap hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1 := by
    refine existsValuationSubring_7 {f | x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.algebraMapInProof_4 hK (1 : Ω), by simp [x.valuationEqOne hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 h1Impl, ?_⟩
      rw [x.addNePadicValRat hM hA hK hS h1 h1Impl]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨h1Impl, h2'⟩
      refine ⟨by simpa using x.algebraMapInProof_3 hM h1 h1Impl, ?_⟩
      rw [x.algebraMapInProof_2 hM hA hK hS h1 h1Impl, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.unfoldMapNeg hM h1, by rwa [x.mapNegNegMemEq hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases rEqZero : f = 0
      · left
        rw [rEqZero]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.valuationIdentity g → x.oneLeFinrank 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.iffAlgebraMap hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.valuationIdentity f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.orderIdentity hM rEqZero]
        omega
      · have hv0Impl : x.val f ≠ 0 := (x.valuationIdentityIff_2 hC rEqZero (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.inrOrderIdentity hC rEqZero hz, ?_⟩
          rw [x.eqOrNeInvZeroEq hC rEqZero hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold valuationSubringInProof_38
  exact Classical.epsilon_spec hex

theorem aDistinct_9 (hC : CardInjectiveSupportMonomialPrimes) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (h : IdealMvPolynomialCutMoveData X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.endInProof} {a : F} (ha : a ∈ M.idealMvPowerSeries β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.idealMvPowerSeries β := by
  have hV := h.toValuationAlgebraMapInjRedData
  have hv1 : ∀ γ : S.endInProof, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ heImpl
    refine (hV.redIff hγ).mpr fun h0 => heImpl ?_
    unfold ValuationRedRedData.ev
    rw [h0]
    exact (γ.2.iffAlgebraMap hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have hMulEqZero_10 : M.ev (S.topInProof β) a ≠ 0 := by
    have := h.redEqTop_3 hb ha
    unfold ValuationRedRedData.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.topInProof β) ha.2.2 hMulEqZero_10
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have hvalImpl := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact hvalImpl)
    have hxneImpl : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.inrOrderIdentity hC ha0 ((x.valuationIdentityIff_2 hC ha0 hx0).mp hxneImpl)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end submoduleMembershipAlgebraMap

theorem submoduleMembershipAlgebraMap : IdealConditionCondition_5 := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : CardInjectiveSupportMonomialPrimes := k.aevalEqAlgebraMap
  have h := k.submoduleMembership_2 hB X hM
  have hV := h.toValuationAlgebraMapInjRedData
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨submoduleMembershipAlgebraMap.padicValRatDistinct hC x b.1, ?_, fun c _ => x.hAlgebraMapMemR c, ?_⟩,
    fun β => ⟨submoduleMembershipAlgebraMap.valuationSubringIffRed hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [submoduleMembershipAlgebraMap.padicValRatDistinct hC x b.1]
    exact ⟨x.algebraMapInProof_4 hC.ratFunc c,
      by rwa [x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(submoduleMembershipAlgebraMap.padicValRatDistinct hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.placeCondition_2 Ω F x a).mpr hx0⟩
    have hvalImpl := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.algebraMapLeOne_2 _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hvalImpl.le hcst
  · intro c hc
    rw [submoduleMembershipAlgebraMap.valuationSubringIffRed hC hV β]
    have hO := M.algebraMapMembership_3 hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro hallImpl
      refine ⟨fun x hx => (hC.placeCondition_2 Ω F x a).mp (hallImpl x.R (fun c _ => x.hAlgebraMapMemR c)
        fun a' ha' => (hC.placeCondition_2 Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := hallImpl (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := hallImpl (M.v (S.topInProof β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have hbrImpl : ∀ a' ∈ M.idealMvPowerSeries β, a' ∈ valuationSubringInProof_17 M β := fun a' ha' =>
      (submoduleMembershipAlgebraMap.valuationSubringIffRed hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨hbrImpl a ha, ?_, ?_, ?_⟩
    · unfold ValuationRedRedData.ev
      exact (h.redEqTop_3 hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, hi2Impl⟩ := (submoduleMembershipAlgebraMap.valuationSubringIffRed hC hV β _).mp hinv
        exact (submoduleMembershipAlgebraMap.aDistinct_9 hC h hb ha
          (submoduleMembershipAlgebraMap.valueNeZero_167 hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 hi2Impl)).2
    · constructor
      · exact submoduleMembershipAlgebraMap.aDistinct_9 hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact submoduleMembershipAlgebraMap.valueNeZero_167 hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end Arithmetic.Parshin.NodalReduction
