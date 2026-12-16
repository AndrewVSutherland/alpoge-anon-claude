import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

private theorem valuationIdentityIdentity_53 (cl : CardInjectiveSupportMonomialPrimes) (hD : PlaceValuationIdentityCondition_8) {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (Y : Frame k F) (R : PlaceImpl k F) {t : F} (ht : Y.D t = 1) (h : R.valuationIdentity t ≠ 0) : Y.K R = R.valuationIdentity t - 1 := by
  have hz := R.evalIdentity_6 cl.ratFunc_3
  obtain ⟨h0, hK⟩ := Y.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 R hz
  have := (((hD k F Y R _ hz).1 0 _ (derivationRestrictScalars ((Y.D R.aevalIff_4)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.valuationIdentityIffExp cl.unfoldVAdd]) t h).2
  rw [hK, ← R.orderIdentity cl.unfoldVAdd h0, ← this]
  simp [ht]

open IntermediateField in
theorem finsuppSingle_25 : ArithmeticValuationCondition_3 := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.charZeroInProof
  obtain ⟨E, hE⟩ : ∃ E : EqnLocallyOpensToBaseData k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.asIdealEqP = 2 := by rw [hE, mLeAdd, finsuppEqMul, finsuppEqMul]; rfl
  have ePImpl : E P = 1 := by simp [hE, hPQ]
  have eQImpl : E Q = 1 := by simp [hE, hPQ]
  have eRImpl : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, rEqZero, mvPolynomialPowerSeries⟩ := hex (by rw [hg, deg]; norm_num) P
  replace mvPolynomialPowerSeries : P.valuationIdentity f = -1 := by omega
  have low : ∀ R, -E R ≤ R.valuationIdentity f := fun R => (R.valuationIdentityIff rEqZero).1 ((cl.placeCondition k F E f).1 hf R)
  have notBallCountable : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.ratFunc k F P c (by rintro rfl; exact rEqZero (by simpa using h))
    rw [← h] at this
    omega
  have mvPolynomialEval_2 : Q.valuationIdentity f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ pImpl k (Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) := (cl.placeCondition k F _ _).2 fun R => Or.inr (by
      rw [R.valuationIdentityIffExp cl.unfoldVAdd, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ pImpl k (Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) := (cl.placeCondition k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, mvPolynomialPowerSeries]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [eRImpl R hR hR'] at this)
    have h3 := cl.ratFunc_10 k F (Finsupp.single P 1) (by rw [hg, finsuppEqMul]; norm_num)
    rw [hg, finsuppEqMul] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : pImpl k (Finsupp.single P 1 : EqnLocallyOpensToBaseData k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact notBallCountable c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, hdegImpl⟩ := cl.sumMax k F f notBallCountable
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.valuationIdentity f = -1 → R ∈ (evalLePow k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 cl.ratFunc_4 rEqZero]
      omega
    rw [EqnLocallyOpensToBaseData.sumMax, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P mvPolynomialPowerSeries) (mem Q mvPolynomialEval_2) hPQ fun R _ h => by
      have := low R
      rw [eRImpl R h.1 h.2] at this
      rw [valuationIdentityIdentity_4 cl.ratFunc_4 rEqZero]
      omega, valuationIdentityIdentity_4 cl.ratFunc_4 rEqZero, valuationIdentityIdentity_4 cl.ratFunc_4 rEqZero, mvPolynomialPowerSeries, mvPolynomialEval_2] at hdegImpl
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.ratFunc_19 k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact notBallCountable c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have hAlgebraMapIdentity_44 : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : PlaceImpl k F) g, (R.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ)).valuationIdentity (σ g) = R.valuationIdentity g := fun R g =>
    (cl.ratFunc_12 k F F (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) R g).1
  have hQ : Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = P := by
    by_contra h
    by_cases h' : Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.orderIdentity cl.unfoldVAdd rEqZero, mvPolynomialEval_2]; rfl)).2 σ 1 h'
        (pEqQ_2 (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ))
      have h2 := tr Q f
      rw [eRImpl _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.frameCondition k F f notBallCountable
  let Y : Frame k F := ⟨f, D, hD1⟩
  have primeWittVector_2 := valuationIdentityIdentity_53 cl hD Y P hD1 (by omega)
  have hExistsSingleMembership := valuationIdentityIdentity_53 cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ pImpl k E := fun c => Submodule.sub_mem _ hf
    ((cl.placeCondition k F _ _).2 fun R => R.leTransInProof (by have := e0 R; omega) (R.algebraMapInProof_4 cl.ratFunc c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.valuationIdentity (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [eRImpl R hR.2.1 hR.1] at h0
    have h1 := (R.valuationIdentityIff (sub_ne_zero.2 (notBallCountable _))).1 (R.algebraMapInProof_11 cl (Or.inr h0))
    have h2 := valuationIdentityIdentity_53 cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (notBallCountable _)) {R}
    rw [Finset.sum_singleton, eRImpl R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.ratFunc_7 k F Y
    rw [hg, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (notBallCountable _)) {R.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ), R}
      rw [map_sub, σf, hAlgebraMapIdentity_44] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ))
      omega
    have h := tr R g
    rwa [this] at h

end Arithmetic.FunctionFieldCurves.SlopeInequality
