import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

namespace GenConditionCondition_5

theorem genNeValuationIdentity (T : BallEtaleSizedIteratesData) {L : Type} [Field L] (S : FintFieldAlgRedData L) (n : ℤ) (β : S.endInProof) :
    S.gen β ^ n ≠ 0 ∧ β.2.valuationIdentity (S.gen β ^ n) = (n • (S.X β.1).K + n • S.wittVectorRangeBound β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.valuationIdentityIdentity T.evalEqPow.aevalEqAlgebraMap.unfoldVAdd (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem isHomogeneousIffClosure (T : BallEtaleSizedIteratesData) {L : Type} [Field L] (S : FintFieldAlgRedData L) (n : ℤ) (i : S.ι)
    (Z : Finset (PlaceImpl L (S.K i))) (c : PlaceImpl L (S.K i) → L)
    (h : 2 * (genusImpl L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.wittVectorRangeBound i + (0 : ∀ j, EqnLocallyOpensToBaseData L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have hdegImpl : (n • (S.X i).K + n • S.wittVectorRangeBound i).asIdealEqP = n * S.d i := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, FintFieldAlgRedData.d, EqnLocallyOpensToBaseData.mLeAdd]
    ring
  obtain ⟨q, hq, hvImpl⟩ := T.evalEqPow.form.eval L (S.K i) (n • (S.X i).K + n • S.wittVectorRangeBound i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => genNeValuationIdentity T S n ⟨i, P⟩) (by rw [hdegImpl]; exact h)
  refine ⟨q, ?_, hvImpl⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem onePointIdentity {L : Type} [Field L] (S : FintFieldAlgRedData L) (i : S.ι) :
    (S.rangeBound.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold FintFieldAlgRedData.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end GenConditionCondition_5

open GenConditionCondition_5 in
theorem locSkel_3 : GenConditionCondition_5 := by
  intro T L _ S E n l hB hE hfarImpl hn
  obtain ⟨hd, -, -, hLocSkel, shrinkInProof, hmem, -⟩ := T.loc.skel L S
  have hAddBound_21 : ∀ β ∈ E, β ∈ S.rangeBound ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [FintFieldAlgRedData.topIdentity, Finset.mem_filter] at this
    exact this
  have hbrImpl : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.wittVectorRangeBound i + (0 : ∀ j, EqnLocallyOpensToBaseData L (S.K j)) i),
      ∀ P ∈ (E.image S.topInProof).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.topInProof ⟨i, P⟩) := by
    intro i hi
    apply isHomogeneousIffClosure T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.topInProof).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, hNotMemEraseIdentity, hβ⟩ := hP
      obtain ⟨β', hHP_22, hβ'⟩ := hP'
      have hPowBound_87 := (hAddBound_21 β hNotMemEraseIdentity).1
      have hSigmaMkInjective := (hAddBound_21 β' hHP_22).1
      obtain ⟨hv2Impl, -⟩ := (shrinkInProof hB β hPowBound_87).2 (hE hNotMemEraseIdentity)
      obtain ⟨-, -, -, hiff⟩ := hLocSkel β hPowBound_87 hv2Impl
      have hc := (hiff (S.topInProof β') (S.topMemRangeBound.mpr hSigmaMkInjective)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact hfarImpl β hNotMemEraseIdentity (S.injectiveTop h ▸ hHP_22)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb hValuationDistinct_12 using hbrImpl
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.wittVectorRangeBound i + (0 : ∀ j, EqnLocallyOpensToBaseData L (S.K j)) i),
      ∀ P ∈ S.rangeBound.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.topInProof ⟨i, P⟩).2.val (y₁ (S.topInProof ⟨i, P⟩).1 * S.gen (S.topInProof ⟨i, P⟩) ^ n) := by
    intro i hi
    apply isHomogeneousIffClosure T S n i
    rw [onePointIdentity]
    have := hd i
    nlinarith
  choose spanUniv_3 hysImpl spanUniv_37 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else spanUniv_3 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = spanUniv_3 i h := fun i h => by simp [y, h.ne']
  have hTopIdentity_58 : ∀ β ∈ S.rangeBound, 0 < S.d β.1 → S.d (S.topInProof β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.topInProof β) (S.topMemRangeBound.mpr hβ)).mpr (by rw [S.hTopIdentity]; exact h)
    exact this
  have hUBound_5 : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact hysImpl i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.topMemRangeBound.mpr hβ
      generalize hγ : S.topInProof ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.topInProof ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.hTopIdentity]
      have hvImpl := spanUniv_37 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at hvImpl
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, hvImpl, hUBound_5]
    ·
      have hvImpl := spanUniv_37 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (hTopIdentity_58 _ hβ h)]
      exact hvImpl
  · obtain ⟨hPowBound_87, hSqrtBound_3⟩ := hAddBound_21 β hβ
    obtain ⟨i, P⟩ := β
    have hj := hTopIdentity_58 _ hPowBound_87 hSqrtBound_3
    have hvImpl := spanUniv_37 i hSqrtBound_3 P (Finset.mem_preimage.mpr hPowBound_87)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i hSqrtBound_3, hvImpl]
    generalize hγ : S.topInProof ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.topInProof ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.hTopIdentity]
    have hb := hValuationDistinct_12 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, hUBound_5]

end Arithmetic.Parshin.Loc
