import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem FieldPointAbsoluteValueStrictData.continuousLeReal (hB : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.oneStrictBound_7
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < logLeNatAbs (b.1 c0) := (iffUnfoldNegPos hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have hs1' : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : logLeNatAbs s' < logLeNatAbs (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((iffUnfoldNegLeNegIff hs1.ne' hs'.ne').mp hh) (not_le.mpr hs1')
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at hq1Impl
  rw [lt_div_iff₀ hlr] at hq2Impl
  obtain ⟨ξ, hξ⟩ := hB.sIdentity_4 (c0 ^ q.num) q.den_pos
  have hValueNeZero_17 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have hv0Impl : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr hValueNeZero_17
  have key : logLeNatAbs (b.1 ξ) = q * logLeNatAbs (b.1 c0) := by
    have e := congrArg (fun y => logLeNatAbs (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, subEqCard_2, powEqMul_6] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, hValueNeZero_17, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (iffUnfoldNegLeNegIff hs1.ne' hv0Impl).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (iffUnfoldNegLeNegIff hv0Impl hs'.ne').mpr hh
    linarith

end Dense

theorem cardIdentity_7 {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (hNeInProof : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have hfaImpl := hs a ha
    have h1 : a ≠ f a := (hNeInProof a ha).symm
    have triImpl := lt_trichotomy a (f a)
    have hTendstoInMeasureGtAtTop : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, hfaImpl, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have htsImpl : t ⊆ s := Finset.filter_subset _ _
  have hsdImpl : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (htsImpl hat), (key a (htsImpl hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (htsImpl ha), ← hf a' (htsImpl ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card htsImpl
  rw [hsdImpl, Finset.card_image_of_injOn hinj] at hc
  omega

namespace ContinuousOnPtsCondition
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem oneIdentity_21 (h : ContinuousOnPtsCondition b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem algebraMapIdentity_27 (h : ContinuousOnPtsCondition b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem mulIdentity_192 (h : ContinuousOnPtsCondition b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.algebraMapIdentity_27]

theorem lamNeZero (h : ContinuousOnPtsCondition b w z) : z ≠ 0 := by
  intro hz
  have := h.oneIdentity_21
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem fderivIdentity (h : ContinuousOnPtsCondition b w z) : ContinuousOnPtsCondition b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.lamNeZero
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.oneIdentity_21, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.oneIdentity_21, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem overSpecCommutesEq (h : ContinuousOnPtsCondition b w z) {e : Ω} (he : b e = 1) : ContinuousOnPtsCondition b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.mulIdentity_192, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem rootFilter (h : ContinuousOnPtsCondition b w z) {z' : F} (hz : w (z' - z) < 1) : ContinuousOnPtsCondition b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem algebraMapEqMax {x : F} {c : Ω} (hc : c ≠ 0) (h : ContinuousOnPtsCondition b w (x / algebraMap Ω F c)) (ξ : Ω) :
    w (x - algebraMap Ω F ξ) = max (b c) (b ξ) := by
  have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : x - algebraMap Ω F ξ =
      algebraMap Ω F c * (x / algebraMap Ω F c - algebraMap Ω F (ξ / c)) := by
    rw [map_div₀]
    field_simp
  rw [e, map_mul, (h c).1, (h _).2, mul_max_of_nonneg _ _ zero_le, mul_one, map_div₀]
  congr 1
  field_simp

end ContinuousOnPtsCondition

namespace FintFieldAlgRedData
variable {L : Type} [Field L] (S : FintFieldAlgRedData L)

theorem sumEqSup : ∑ i, S.val i = S.rangeBound.card := by
  unfold FintFieldAlgRedData.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem rangeBoundIdentity_2 {N : Type} [AddCommMonoid N] (g : S.endInProof → N) :
    ∑ β ∈ S.rangeBound, g (S.topInProof β) = ∑ β ∈ S.rangeBound, g β :=
  Finset.sum_nbij' S.topInProof S.topInProof (fun _ h => S.topMemRangeBound.mpr h) (fun _ h => S.topMemRangeBound.mpr h)
    (fun β _ => S.hTopIdentity β) (fun β _ => S.hTopIdentity β) (fun _ _ => rfl)

theorem sumIdentity_119 (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) (T : Finset S.endInProof)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.endInProof) ∈ T) :
    ∑ i, (E i).asIdealEqP = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).asIdealEqP = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end FintFieldAlgRedData

namespace EtaleCoordinates
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

def ringHomBound (β : S.endInProof) (D : EqnLocallyOpensToBaseData Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem valueEqZero_441 {β : S.endInProof} {D : EqnLocallyOpensToBaseData Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.ringHomBound β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem sumIdentity_129 (D : EqnLocallyOpensToBaseData Ω F) (T : Finset S.endInProof) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.asIdealEqP = ∑ β ∈ T, M.ringHomBound β D := by
  unfold ringHomBound EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem overEqRangeBound (D : EqnLocallyOpensToBaseData Ω F) (β : S.endInProof) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.ringHomBound β D + if β ∈ S.rangeBound then M.ringHomBound (S.topInProof β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold ringHomBound Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hNeInProof : S.topInProof β ≠ β := S.rangeBoundIffOnePoint.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm hNeInProof]
    · by_cases h2 : M.sp x = S.topInProof β <;> simp [h1, h2, hNeInProof]
  · have ho : S.topInProof β = β := S.rangeBoundIffTop.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem pushEqSMembership (E : EqnLocallyOpensToBaseData Ω F) (i : S.ι) (P : PlaceImpl L (S.K i)) : M.push E i P = M.ringHomBound ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : PlaceImpl L (S.K i) =>
      E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0).Finite := by
    apply Set.Finite.subset (Set.Finite.preimage sigma_mk_injective.injOn (E.support.image M.sp).finite_toSet)
    intro P hP
    rw [Function.mem_support] at hP
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ E.support, M.sp x = ⟨i, P⟩ := by
      by_contra hno
      push_neg at hno
      exact hP (Finset.sum_eq_zero fun x hx => if_neg (hno x hx))
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, hxe⟩
  unfold push
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hfin P]
  rfl

theorem pushEqZero (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.pushEqSMembership]
  simp [ringHomBound]

theorem pushIdentity_28 (E : EqnLocallyOpensToBaseData Ω F) : ∑ i, (M.push E i).asIdealEqP = E.asIdealEqP := by
  rw [S.sumIdentity_119 (M.push E) (E.support.image M.sp) ?_,
    M.sumIdentity_129 E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.pushEqSMembership E β.1 β.2
  · intro i P hP
    rw [M.pushEqSMembership] at hP
    by_contra hno
    exact hP (M.valueEqZero_441 fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [IrreducibleSubmoduleCondition Ω F]

theorem valueEqZero_1083 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) : M.logLeFinrank β 1 = 0 := by
  have := M.algebraMapEqZero_10 hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem prodEqSum_42 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.logLeFinrank β (∏ i ∈ s, g i) = ∑ i ∈ s, M.logLeFinrank β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.valueEqZero_1083 hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.fractionalIdealIdentity hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem prodEqSum_44 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.logLeFinrank β (f.prod g) = f.sum fun a m => M.logLeFinrank β (g a m) :=
  M.prodEqSum_42 hC β _ _ hg

end EtaleCoordinates

theorem hOneIdentity_29.oneIdentity_44 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem hOneIdentity_29.subLtOne_6 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := hOneIdentity_29.oneIdentity_44 v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem hOneIdentity_29.mulLtOne_22 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, hOneIdentity_29.oneIdentity_44 v h', mul_one]
  exact h

section oneInProof_8
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)

theorem PlaceImpl.valuationIdentityEqZero_2 (hC : CardInjectiveSupportMonomialPrimes) {a : F} (h : P.oneLeFinrank 1 (a - 1)) : P.valuationIdentity a = 0 := by
  by_cases ha1Impl : a - 1 = 0
  · rw [sub_eq_zero.mp ha1Impl]
    exact P.valuationIdentityIffExp hC.unfoldVAdd
  · have h1 : 1 ≤ P.valuationIdentity (a - 1) := (P.valuationIdentityIff ha1Impl).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.valuationIdentityIdentity_9 hC one_ne_zero (by rw [P.valuationIdentityIffExp hC.unfoldVAdd]; omega), P.valuationIdentityIffExp hC.unfoldVAdd]

theorem PlaceImpl.aNeZero_3 (hC : CardInjectiveSupportMonomialPrimes) {a : F} (h : P.oneLeFinrank 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.valuationIdentityIdentity_6 hC.unfoldVAdd, P.valuationIdentityIffExp hC.unfoldVAdd] at h
    omega

theorem PlaceImpl.fieldSimpAlgebraMap (hC : CardInjectiveSupportMonomialPrimes) {a : F} (h : P.oneLeFinrank 1 (a - 1)) : P.oneLeFinrank 1 (a⁻¹ - 1) := by
  have h0 := P.valuationIdentityEqZero_2 hC h
  have ha := P.aNeZero_3 hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.algebraMapInProof_3 hC.unfoldVAdd (P.unfoldMapNeg hC.unfoldVAdd h) (P.inrOrderIdentity hC ha h0)

theorem PlaceImpl.inrAlgebraMap (hC : CardInjectiveSupportMonomialPrimes) {a a' : F} (h : P.oneLeFinrank 1 (a - 1)) (h' : P.oneLeFinrank 1 (a' - 1)) :
    P.oneLeFinrank 1 (a * a' - 1) := by
  have h0 : P.oneLeFinrank 0 a' := Or.inr (P.valuationIdentityEqZero_2 hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.addValuationWithTop k F P 1 _ _ (by simpa using P.algebraMapInProof_3 hC.unfoldVAdd h h0) h'

end oneInProof_8

namespace EtaleCoordinates
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
variable {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {b : Valuation Ω ℝ≥0} {β : S.endInProof} {u u' : F}

theorem One.lamNeZero (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.topEqOne_3 (h : M.One b β u) : M.v (S.topInProof β).1 u = 1 :=
  (h.2 (S.topInProof β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.genMembership_2 (h : M.One b β u) : u ∈ M.idealMvPowerSeries β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.topEqOne_3.le⟩

theorem One.inrOrderIdentityMem (hC : CardInjectiveSupportMonomialPrimes) (h : M.One b β u) : u⁻¹ ∈ M.idealMvPowerSeries β := by
  have hu := h.lamNeZero
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.orderIdentity hC.unfoldVAdd hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.topEqOne_3, inv_one]

theorem oneInProof_3 (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (β : S.endInProof) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.valuationIdentityIffExp hC.unfoldVAdd, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.valuationEqOne hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.redEqOne, sub_self]
    exact Or.inl rfl

theorem One.fderivIdentity (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.lamNeZero
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.orderIdentity hC.unfoldVAdd hu, h0, neg_zero], ?_⟩
    rw [x.eqOrNeInvZeroEq hC hu h0]
    exact hOneIdentity_29.subLtOne_6 b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.redIdentity_2 h0]
    exact β'.2.fieldSimpAlgebraMap hC h1

theorem One.mul (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.lamNeZero
  have hu' := h'.lamNeZero
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨h0Impl, h1Impl⟩ := h'.1 x hx
    refine ⟨by rw [hC.unfoldVAdd Ω F x u u' hu hu', h0, h0Impl, add_zero], ?_⟩
    rw [x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr h0.symm.le) (Or.inr h0Impl.symm.le)]
    exact hOneIdentity_29.mulLtOne_22 b h1 h1Impl
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨h0Impl, h1Impl⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, h0Impl, mul_one], ?_⟩
    rw [hV.polynomialIdentityIdentity β'.1 u u' h0.le h0Impl.le]
    exact β'.2.inrAlgebraMap hC h1 h1Impl

theorem oneIff : M.One b (S.topInProof β) u ↔ M.One b β u := by
  unfold One
  simp only [M.overIff, S.hTopIdentity]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.oneIdentity_45 (hC : CardInjectiveSupportMonomialPrimes) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.idealMvPowerSeries β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.genMembership_2
  have h2 := hw _ (h.inrOrderIdentityMem hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.lamNeZero, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end EtaleCoordinates

section ForAllDataFrameCondition_3
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
variable {S : FintFieldAlgRedData L} {X : Frame Ω F}

theorem IdealMvPolynomialCutMoveData.redEqTop_3 {b : Valuation Ω ℝ≥0} {M : EtaleCoordinates Ω F S} (h : IdealMvPolynomialCutMoveData X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.endInProof} {a : F} (ha : a ∈ M.idealMvPowerSeries β) :
    β.2.val (M.red β.1 a) = (S.topInProof β).2.val (M.red (S.topInProof β).1 a) := by
  obtain ⟨x, hx⟩ := h.hitImpl β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.topInProof β) a (by rw [M.topIdentity_4]; exact ha)).2 x (M.overIff.mpr hx)
  by_contra hNeInProof
  have hb1 := hb _ (sub_ne_zero.mpr hNeInProof)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.topInProof β).2.val (M.red (S.topInProof β).1 a)) =
      (x.val a - algebraMap L Ω ((S.topInProof β).2.val (M.red (S.topInProof β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem IdealMvPolynomialCutMoveData.cDistinct_4 {b : Valuation Ω ℝ≥0} {M : EtaleCoordinates Ω F S} (h : IdealMvPolynomialCutMoveData X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.toValuationAlgebraMapInjRedData.mulIdentity_27, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IdealMvPolynomialCutMoveData.cNeUniv {b : Valuation Ω ℝ≥0} {M : EtaleCoordinates Ω F S} (h : IdealMvPolynomialCutMoveData X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [hi0Impl] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.toValuationAlgebraMapInjRedData.mulIdentity_27]
  rw [e, ← NNReal.mul_finset_sup, hi0Impl]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IdealMvPolynomialCutMoveData.valuationIdentityIdentity_127 {t : Ω} (hC : CardInjectiveSupportMonomialPrimes) (hR : BothOffVData L t) {b : FieldPointAbsoluteValueStrictData L t} {M : EtaleCoordinates Ω F S}
    (h : IdealMvPolynomialCutMoveData X b.1 M) (i : S.ι) (P : PlaceImpl L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.valuationIdentity (M.red i (c • a)) = P.valuationIdentity (M.red i (c' • a)) := by
  have hV := h.toValuationAlgebraMapInjRedData
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have k1Impl := hc
  have k2Impl := hc'
  rw [hV.mulIdentity_27] at k1Impl k2Impl
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at k1Impl
    exact zero_ne_one k1Impl
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at k1Impl
    exact zero_ne_one k1Impl
  have hbbImpl : b.1 c = b.1 c' := mul_right_cancel₀ hva (k1Impl.trans k2Impl.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← hbbImpl, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have hE0Distinct : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have hsmImpl : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [hsmImpl, Algebra.smul_def (c' / c), hV.polynomialIdentityIdentity i _ _ (by rw [hV.ext, hbe]) hf,
    hV.redEqAlgebraMap (b.algebraMapLeOne_2 e0) he0, P.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc hE0Distinct]

end ForAllDataFrameCondition_3

end Arithmetic.FunctionFieldCurves
