import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open Arithmetic.V.EffectiveForm

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, hzeroImpl⟩ := hx
  exact ⟨H, hH, ⟨hdegImpl.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hzeroImpl⟩

private lemma mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma powBoundInProof_1471 {G : ℕ → ℕ} (hG : ValuationCondition G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have hidImpl : id ≤ G := mulLePow_3 hG
  exact Function.monotone_iterate_of_id_le hidImpl (show 2 ≤ 99 by norm_num) s

private lemma aNeZero_12 {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma valuationBound_114 {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : submoduleInProof_4 n)

private lemma mNeAlgOfSize {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.metricStrictBound, 0 < Q.wt p) (hNeInProof : ∃ p ∈ Q.metricStrictBound, z.2 p ≠ 0)
    (oneLeExpExp : ∀ p ∈ Q.metricStrictBound, ∃ a, AlgOfSize s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ AlgOfSize s X.τ m ∧ (∃ p ∈ Q.metricStrictBound, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.metricStrictBound, z.2 p = 0 ∨ ∃ a', AlgOfSize s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! rtImpl hrtImpl using oneLeExpExp
  set S := Q.metricStrictBound.filter fun p => z.2 p ≠ 0
  have hSneImpl : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := hNeInProof
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (rtImpl p)) hSneImpl
  obtain ⟨hMemFilter_5, hMemFilter_11⟩ := Finset.mem_filter.1 hp₁
  refine ⟨rtImpl p₁, aNeZero_12 (hw p₁ hMemFilter_5) (hrtImpl p₁ hMemFilter_5).2 hMemFilter_11, (hrtImpl p₁ hMemFilter_5).1,
    ⟨p₁, hMemFilter_5, (hrtImpl p₁ hMemFilter_5).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨rtImpl p, (hrtImpl p hp).1, (hrtImpl p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem liftCondition_114 : LiftCondition_187 := by
  classical
  intro G G' liftInProof_39 logHeightInProof_12 s n Q X x Γ _ v hQ hR
  obtain ⟨_, hCoeIInf_2, ⟨hEvalGtElim, -, hcard, -, -⟩, idealSpan_48⟩ := hR
  have hw : ∀ p ∈ Q.metricStrictBound, 0 < Q.wt p := hQ.weights.2.2
  have hnInProof := hQ.point X.K x hEvalGtElim
  have hM : ∀ z ∈ Q.formsImpl x, ∃ m : X.K, m ≠ 0 ∧ AlgOfSize s X.τ m ∧ (∃ p ∈ Q.metricStrictBound, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.metricStrictBound, z.2 p = 0 ∨ ∃ a', AlgOfSize s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.mNeAlgOfSize X v s z hw (hnInProof.2.2.1 z hz) (idealSpan_48 z hz).2
  choose! M hNeIdentity hAlgOfSizeEqBy_7 hTcardInProof hIdealComap using hM
  have hfin : (Q.formsImpl x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have hTne : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 hnInProof.1⟩
  obtain ⟨z₀, hExistsMinImage_3, hminImpl⟩ := T.exists_min_image (fun z => v (M z)) hTne
  have hz₀ : z₀ ∈ Q.formsImpl x := hfin.mem_toFinset.1 hExistsMinImage_3
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have hcmem : ∀ i, (T.equivFin.symm i).1 ∈ Q.formsImpl x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin n, y := X.τ, indep := hCoeIInf_2.1 }
  have liftInProof_38 : G (G s) ≤ G' s := (powBoundInProof_1471 liftInProof_39.1 s).trans (liftInProof_39.2 s)
  have hsG : s ≤ G' s := (mulLePow_3 liftInProof_39.1 s).trans ((mulLePow_3 liftInProof_39.1 (G s)).trans liftInProof_38)
  refine ⟨M z₀, T.card, c, hNeIdentity z₀ hz₀, hAlgOfSizeEqBy_7 z₀ hz₀, ⟨hTcard, fun i => hAlgOfSizeEqBy_7 _ (hcmem i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨hNeIdentity _ (hcmem i), hminImpl _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, hIdealComap z₀ hz₀⟩
  ·
    have haddImpl := logHeightInProof_12.1 E
    have hinv : AlgOfSize (G s) X.τ (c i)⁻¹ := (haddImpl s (c i) (c i) (hAlgOfSizeEqBy_7 _ (hcmem i)) (hAlgOfSizeEqBy_7 _ (hcmem i))).2.2.2.1
    have ha : AlgOfSize (G s) X.τ (M z₀) := algOfSize (mulLePow_3 liftInProof_39.1 s) (hAlgOfSizeEqBy_7 z₀ hz₀)
    have hmul := (haddImpl (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show AlgOfSize (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact algOfSize liftInProof_38 hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := hTcardInProof z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have cardInProof_128 : O.valuation (M z) ≠ 0 := by simpa using hNeIdentity z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 cardInProof_128)] at hq
    rw [← hpz]
    exact valuationBound_114 O (hw p hp).le hq

end Arithmetic.MilnorWood.Cone
