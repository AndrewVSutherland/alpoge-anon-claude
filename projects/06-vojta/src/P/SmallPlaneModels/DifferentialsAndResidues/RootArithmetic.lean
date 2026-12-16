import P.NumberFieldHouses.IntegralPointsAllDegrees.FlatIrreducible
import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus
import P.SmallPlaneModels.DifferentialsAndResidues.RangeNatDegree
import P.SmallPlaneModels.DifferentialsAndResidues.FinrankBoundIff
import P.SmallPlaneModels.DifferentialsAndResidues.ValuationIdentityDistinct

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial IntermediateField Module WithZero D
open PlaneModel (AlgebraicNumbers Place Genus MvPolynomialPolynomialConstBallData)
open AlgebraicFunctionFields.V FunctionFieldDifferentials

private theorem pushEqSMembership {K Ω : Type} [Field K] [Algebra AlgebraicNumbers K] [submoduleInProof_4 AlgebraicNumbers K] [Field Ω] [Algebra AlgebraicNumbers Ω]
    [submoduleInProof_4 AlgebraicNumbers Ω] (m : EncPrimrecCondition AlgebraicNumbers K AlgebraicNumbers Ω) (D : Dv AlgebraicNumbers Ω) (P : valuationSubringInProof AlgebraicNumbers K) :
    m.push D P = ∑ Q ∈ (m.sMembership P).toFinset, D Q := by
  classical
  rw [EncPrimrecCondition.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem sumLeNatDegree (S : Finset AlgebraicNumbers) (k : AlgebraicNumbers → ℕ) {p : AlgebraicNumbers[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ hNeInProof =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id hNeInProof).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem rootArithmetic_5 : AlgebraicNumbersGenusCondition := by
  intro Ω _ _ isUnitComap g n s S hgen valuationWithZero_4 hg zeroLocusInProof hS
  classical
  have : submoduleInProof_4 AlgebraicNumbers Ω := ⟨⟨isUnitComap.t, isUnitComap.transcendental, isUnitComap.finite⟩⟩
  have := isUnitComap.finite
  set t := isUnitComap.t with adicAbvAddLeMax_2
  have hsep : CoeffSubfieldCondition AlgebraicNumbers t := ⟨isUnitComap.transcendental, inferInstance⟩
  have htne : ∀ b : AlgebraicNumbers, t - algebraMap AlgebraicNumbers Ω b ≠ 0 := fun b h => isUnitComap.transcendental (by
    rw [show isUnitComap.t = algebraMap AlgebraicNumbers Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = genusImpl AlgebraicNumbers Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine AlgebraicFunctionFields.V.GenusImpl.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule AlgebraicNumbers Ω => finrank AlgebraicNumbers M) (Submodule.span_eq (AlgebraicFunctionFields.V.pImpl D)).symm
  have hmem : ∀ Q : valuationSubringInProof AlgebraicNumbers Ω, Q ∈ (natDegreeBound AlgebraicNumbers t)⁻.support ↔ Q.valuationIdentity t < 0 := fun Q => by
    rw [Finsupp.mem_support_iff, show (natDegreeBound AlgebraicNumbers t)⁻ Q = (natDegreeBound AlgebraicNumbers t Q)⁻ from rfl, valuationIdentityIdentity_3, Ne, negPart_eq_zero, not_le]
  have hcard : (natDegreeBound AlgebraicNumbers t)⁻.support.card = n := by
    have h : {v : valuationSubringInProof AlgebraicNumbers Ω | 1 < v.1 t} = ((natDegreeBound AlgebraicNumbers t)⁻.support : Set (valuationSubringInProof AlgebraicNumbers Ω)) := Set.ext fun Q => by
      rw [Finset.mem_coe, hmem, ← not_le, Q.vAddIffValuation, not_le]; rfl
    have h' : {v : valuationSubringInProof AlgebraicNumbers Ω | 1 < v.1 t}.encard = n := valuationWithZero_4
    rw [h, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hnN : (n : ℤ) ≤ isUnitComap.transcendentalEqFinrank := by
    have hdegImpl := degreeEqFinrank isUnitComap.transcendental
    rw [Finsupp.degree_apply] at hdegImpl
    have h1 : (natDegreeBound AlgebraicNumbers t)⁻.support.card • (1 : ℤ) ≤ ∑ Q ∈ (natDegreeBound AlgebraicNumbers t)⁻.support, (natDegreeBound AlgebraicNumbers t)⁻ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (natDegreeBound AlgebraicNumbers t)⁻ Q := negPart_nonneg (natDegreeBound AlgebraicNumbers _ Q)
        omega
    rw [hcard, nsmul_eq_mul, mul_one] at h1
    exact h1.trans hdegImpl.le
  set I : Dv AlgebraicNumbers Ω := ∑ Q ∈ (natDegreeBound AlgebraicNumbers t)⁻.support, Finsupp.single Q 1 with hI
  have polynomialInProof_118 : ∀ Q : valuationSubringInProof AlgebraicNumbers Ω, I Q = if Q.valuationIdentity t < 0 then 1 else 0 := fun Q => by
    rw [hI, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hmem]
  have hId : I.degree = n := by
    rw [hI, map_sum]
    simp [hcard]
  have hn2 : 2 ≤ isUnitComap.transcendentalEqFinrank := by
    have hpos : 0 < isUnitComap.transcendentalEqFinrank := Module.finrank_pos
    by_contra hlt
    have htop : AlgebraicNumbers⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField AlgebraicNumbers⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change isUnitComap.transcendentalEqFinrank = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField AlgebraicNumbers⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := genusEqZero htop
    omega
  set R : Dv AlgebraicNumbers Ω := supportValuationSubring AlgebraicNumbers t + (natDegreeBound AlgebraicNumbers t)⁻ + I with hR
  have hValuationSubringAlgebraic : ∀ Q : valuationSubringInProof AlgebraicNumbers Ω, Q.valuationIdentity t < 0 → R Q = 0 := by
    intro Q hQ
    have ht0Impl : t ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at hQ
    obtain ⟨-, h3⟩ := valuationIdentityDistinct_2 Q ht0Impl (Int.cast_ne_zero.2 hQ.ne)
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, supportValuationSubringEq hsep, valuationIdentity_12, h3,
      show (natDegreeBound AlgebraicNumbers t)⁻ Q = (natDegreeBound AlgebraicNumbers t Q)⁻ from rfl, valuationIdentityIdentity_3, negPart_eq_neg.2 hQ.le, polynomialInProof_118, if_pos hQ]
    ring
  have hValuationIdentityPos : ∀ (Q : valuationSubringInProof AlgebraicNumbers Ω) (b : AlgebraicNumbers), 0 < Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) →
      R Q = Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) - 1 := by
    intro Q b hQ
    have ht1Impl : 0 ≤ Q.valuationIdentity t := by
      rw [valuationSubringInProof.vAddIffValuation]
      have := ((Q.valuationIdentityPos (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap AlgebraicNumbers Ω b)]
      exact Q.1.map_add_le this (algebraMapLeOne Q b)
    obtain ⟨-, h3⟩ := valuationIdentityDistinct_2 Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : derivationRatFunc AlgebraicNumbers Q.u (t - algebraMap AlgebraicNumbers Ω b) = derivationRatFunc AlgebraicNumbers Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, supportValuationSubringEq hsep, valuationIdentity_12, ← hd, h3,
      show (natDegreeBound AlgebraicNumbers t)⁻ Q = (natDegreeBound AlgebraicNumbers t Q)⁻ from rfl, valuationIdentityIdentity_3, negPart_eq_zero.2 ht1Impl, polynomialInProof_118, if_neg (not_lt.2 ht1Impl)]
    ring
  have hDegreeLeMul : R.degree = 2 * (g : ℤ) - 2 + isUnitComap.transcendentalEqFinrank + n := by
    rw [hR, map_add, map_add, (degreeEqGenus hsep).1, degreeEqFinrank isUnitComap.transcendental, hgg, hId]
    rfl
  have hfin : ∀ Q : valuationSubringInProof AlgebraicNumbers Ω, 0 ≤ Q.valuationIdentity t → 0 < Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω (Q.ev t)) := fun Q hQ =>
    (Q.valuationIdentityPos (htne _)).2 (Q.specMapIdentity ((Q.vAddIffValuation t).1 hQ))
  have isDedekindDomainHeightOneSpectrum_8 : ∀ (Q : valuationSubringInProof AlgebraicNumbers Ω) (b : AlgebraicNumbers), 2 ≤ Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) →
      b ∈ S ∧ Q.1 (isUnitComap.d s) = exp (Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) - 1) := by
    intro Q b hQ
    have hoverImpl : isUnitComap.Over Q b (Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.subtypeIdentity (htne b)]
    have h2 : 2 ≤ (Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b)).toNat := by omega
    refine ⟨hS Q b _ hoverImpl h2, ?_⟩
    have hvImpl := zeroLocusInProof.2.2 Q b _ hoverImpl h2
    rwa [Int.toNat_of_nonneg (by omega)] at hvImpl
  let T : AlgebraicNumbers → Finset (valuationSubringInProof AlgebraicNumbers Ω) := fun b => (natDegreeBound AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : Dv AlgebraicNumbers Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, valuationIdentityIdentity_3]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ isUnitComap.transcendentalEqFinrank := by
    intro b
    have htbImpl : Transcendental AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b) := fun h =>
      isUnitComap.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := AlgebraicNumbers) (A := Ω) b))
    have hadj : AlgebraicNumbers⟮t - algebraMap AlgebraicNumbers Ω b⟯ = AlgebraicNumbers⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))
          (IntermediateField.algebraMap_mem AlgebraicNumbers⟮t - algebraMap AlgebraicNumbers Ω b⟯ b)))
    have hdegImpl := degreeEqFinrank_2 htbImpl
    rw [hadj, Finsupp.degree_apply] at hdegImpl
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (natDegreeBound AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (natDegreeBound AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺ Q := posPart_nonneg (natDegreeBound AlgebraicNumbers _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank AlgebraicNumbers⟮t⟯ Ω := by
      simpa using h1.trans hdegImpl.le
    exact_mod_cast h2
  let supportLeLog : Finset AlgebraicNumbers := S.biUnion fun b => (T b).image fun Q => -Q.ev (isUnitComap.d s)
  have hUnivGtGood : supportLeLog.card ≤ S.card * isUnitComap.transcendentalEqFinrank := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ isUnitComap.transcendentalEqFinrank fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', hExistsMemNotMemOfCardLtCard, hExistsMemNotMemOfCardLtCard_2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := supportLeLog) (t := (Finset.range (S.card * isUnitComap.transcendentalEqFinrank + 1)).image (Nat.cast : ℕ → AlgebraicNumbers)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hExistsMemNotMemOfCardLtCard
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + isUnitComap.d s with hx
  have hgood : ∀ b ∈ S, ∀ Q : valuationSubringInProof AlgebraicNumbers Ω, 0 < Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply hExistsMemNotMemOfCardLtCard_2
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (isUnitComap.d s) = -(l : AlgebraicNumbers) := valuationSubringInProof.optionEquivLeftEqAeval Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have hValuationIdentityBound : ∀ (Q : valuationSubringInProof AlgebraicNumbers Ω) (b : AlgebraicNumbers), 2 ≤ Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.valuationIdentity x = -(Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, hvImpl⟩ := isDedekindDomainHeightOneSpectrum_8 Q b hQ
    have hv1 : 1 < Q.1 (isUnitComap.d s) := by
      rw [hvImpl, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using algebraMapLeOne Q (l : AlgebraicNumbers)
    have hxv : Q.1 x = Q.1 (isUnitComap.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [valuationSubringInProof.valuationIdentity, hxv, hvImpl, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := submoduleRestrictScalars hsep
  set m := intermediateFieldInProof_15 (k := AlgebraicNumbers) t with hm
  set y := AdjoinSimple.gen AlgebraicNumbers t with hy
  have hex : ∀ b : AlgebraicNumbers, ∃ P : valuationSubringInProof AlgebraicNumbers AlgebraicNumbers⟮t⟯, P.valuationIdentity (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := valuationSubringValuationIdentity hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have hyneImpl : ∀ b, y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [valuationSubringInProof.valuationIdentity] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).subtypeIdentity (hyneImpl b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) < 1 := fun b =>
    ((P' b).valuationIdentityPos (hyneImpl b)).1 (by rw [hP' b]; norm_num)
  have hSLeUniv : ∀ b (Q : valuationSubringInProof AlgebraicNumbers Ω), Q ∈ (m.sMembership (P' b)).toFinset ↔
      0 < Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (finrankBoundIff_2 hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have hk0Impl : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [pushEqSMembership]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (hSLeUniv b Q).1 hQ
    rw [hValuationIdentityPos Q b this]
    omega
  have hordN : ∀ b ∈ S, (P' b).valuationIdentity (m.dNotMemAdjoin x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [valuationIdentityEqSMembership, pushEqSMembership, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (hSLeUniv b Q).1 hQ
    rw [hValuationIdentityPos Q b hQ']
    rcases lt_or_ge 1 (Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω b)) with h | h
    · exact ((hValuationIdentityBound Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => hgood b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.valuationIdentity x := fun hpos => hgood b hb Q hQ' ((Q.valuationIdentityPos hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [hDegreeLeMul]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have ht0Impl : 0 ≤ Q.valuationIdentity t := by
      by_contra h
      rw [hValuationSubringAlgebraic Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := hValuationIdentityPos Q (Q.ev t) (hfin Q ht0Impl)
    exact (hValuationIdentityBound Q (Q.ev t) (by omega)).2.1
  have hAB' : m.dNotMemAdjoin x * aeval y B = aeval y A := by
    apply (algebraMap AlgebraicNumbers⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have inlInr : m.dNotMemAdjoin x ≠ 0 := valueNeZero_74 m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (intermediateFieldAdjoinSimple hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine powDvdP (hyv b) hB ?_
    have hMaxBound_3 : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (algebraMapLeOne _ b)
    have hA : 0 ≤ (P' b).valuationIdentity (aeval y A) := ((P' b).vAddIffValuation _).2 (aevalLeOne _ hMaxBound_3 A)
    have hA0Impl : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero inlInr hB0
    have hmul := (P' b).orderIdentity_2 inlInr hB0
    rw [hAB'] at hmul
    have := hordN b hb
    rw [(P' b).subtypeIdentity hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (hk0Impl b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := valuationSubringInProof.optionEquivLeftEqAeval _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := valuationSubringInProof.optionEquivLeftEqAeval _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, pushEqSMembership] at hP
    obtain ⟨Q, hQ, extInProof_16⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have ht0Impl : 0 ≤ Q.valuationIdentity t := by
      by_contra h
      exact extInProof_16 (hValuationSubringAlgebraic Q (not_le.1 h))
    have h1 := hfin Q ht0Impl
    have h2 := hValuationIdentityPos Q _ h1
    have h3 : 2 ≤ Q.valuationIdentity (t - algebraMap AlgebraicNumbers Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (hValuationIdentityBound Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((finrankBoundIff_2 hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := sumLeNatDegree S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (hk0Impl b), ← hsum, EncPrimrecCondition.pushEqDegree,
    hDegreeLeMul] at hcast
  omega

end Arithmetic.IntegralPoints
