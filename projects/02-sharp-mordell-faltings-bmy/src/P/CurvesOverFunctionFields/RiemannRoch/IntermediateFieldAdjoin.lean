import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace HqnFinrankEqOneIffEqTopTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem finsuppEqMul (Q : PlaceImpl k F) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single Q 1 : EqnLocallyOpensToBaseData k F) = 1 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

private theorem finsuppLeE (E : EqnLocallyOpensToBaseData k F) (Q : PlaceImpl k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem finsuppEqSub_2 (E : EqnLocallyOpensToBaseData k F) (Q : PlaceImpl k F) :
    (E - Finsupp.single Q 1 : EqnLocallyOpensToBaseData k F) Q = E Q - 1 := by
  simp

private theorem finsuppIdentity_133 (E : EqnLocallyOpensToBaseData k F) {P Q : PlaceImpl k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : EqnLocallyOpensToBaseData k F) P = E P := by
  simp [Ne.symm h]

variable [IrreducibleSubmoduleCondition k F]

private theorem fNotMemFinsupp (hN : PlaceGenusCondition_6) (hI : PlaceCondition_2) (E : EqnLocallyOpensToBaseData k F) (Q : PlaceImpl k F)
    (h : 2 * (genusImpl k F : ℤ) ≤ E.asIdealEqP) : ∃ f ∈ pImpl k E, f ∉ pImpl k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have hEqImpl : pImpl k E = pImpl k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (withZeroExpLeExpLe hI (finsuppLeE E Q))
  have := hN k F E Q h
  rw [← hEqImpl] at this
  omega

private theorem fNeValuationIdentity_2 (hI : PlaceCondition_2) {E : EqnLocallyOpensToBaseData k F} {Q : PlaceImpl k F} {f : F}
    (hf : f ∈ pImpl k E) (hn : f ∉ pImpl k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.valuationIdentity f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra hNeInProof
    apply hP
    rw [finsuppIdentity_133 E hNeInProof]
    exact hf P
  subst hPQ
  have rEqZero : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨rEqZero, ?_⟩
  have h1 := (P.valuationIdentityIff rEqZero).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) P) ≤ P.valuationIdentity f) := fun h => hP (Or.inr h)
  rw [finsuppEqSub_2] at h2
  omega

private theorem isIntegralDistinct_3 (hN : PlaceGenusCondition_6) (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (E : EqnLocallyOpensToBaseData k F)
    (hE : 2 * (genusImpl k F : ℤ) + 1 ≤ E.asIdealEqP) {Q₁ Q₂ : PlaceImpl k F} (hNeInProof : Q₁ ≠ Q₂) :
    ∃ q ∈ pImpl k E, ∃ q' ∈ pImpl k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.valuationIdentity (q / q') ∧ Q₂.valuationIdentity (q / q') ≤ -1 := by
  have hd : ∀ Q : PlaceImpl k F, 2 * (genusImpl k F : ℤ) ≤ (E - Finsupp.single Q 1).asIdealEqP := by
    intro Q
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, finsuppEqMul]
    omega
  obtain ⟨q, hq, hqnImpl⟩ := fNotMemFinsupp hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := fNotMemFinsupp hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨hq0Impl, hq2Impl⟩ := fNeValuationIdentity_2 hI hq hqnImpl
  obtain ⟨hConstantCoeffEqZero_2, hResDistinct⟩ := fNeValuationIdentity_2 hI hq' hqn'
  rw [finsuppIdentity_133 E (Ne.symm hNeInProof)] at hq2Impl
  rw [finsuppIdentity_133 E hNeInProof] at hResDistinct
  have hq1Impl := (Q₁.valuationIdentityIff hq0Impl).mp (((hI k F _ q).mp hq) Q₁)
  have hExpEqBy_2 := (Q₂.valuationIdentityIff hConstantCoeffEqZero_2).mp (((hI k F _ q').mp hq') Q₂)
  rw [finsuppEqSub_2] at hq1Impl hExpEqBy_2
  refine ⟨q, withZeroExpLeExpLe hI (finsuppLeE E Q₁) hq, q', withZeroExpLeExpLe hI (finsuppLeE E Q₂) hq',
    hq0Impl, hConstantCoeffEqZero_2, ?_, ?_⟩
  · rw [Q₁.valuationIdentityIdentity_2 hM hq0Impl hConstantCoeffEqZero_2]
    omega
  · rw [Q₂.valuationIdentityIdentity_2 hM hq0Impl hConstantCoeffEqZero_2]
    omega

private theorem infinitePlaceInProof_37 (hdInProof : AlgebraMapFiniteDimensionalCondition) (hZImpl : PlaceValuationIdentityCondition_6) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) : Infinite (PlaceImpl k F) := by
  obtain ⟨x, hx, -⟩ := (IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (F := F)
  have hzeroImpl : ∀ c : k, ∃ P : PlaceImpl k F, P.oneLeFinrank 1 (x - algebraMap k F c) := by
    intro c
    have hNeInProof : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero hNeInProof
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, hdegImpl⟩ := hdInProof k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (evalLePow k (x - algebraMap k F c)⁻¹).sumMax := by
      rw [hdegImpl]
      exact_mod_cast hpos
    by_contra hallImpl
    push Not at hallImpl
    have hz : (evalLePow k (x - algebraMap k F c)⁻¹).sumMax = 0 := by
      unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := hallImpl P
      rw [valuationIdentityIdentity_4 hZImpl hy0 P, P.orderIdentity hM hNeInProof]
      rw [P.valuationIdentityIff hNeInProof, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using hzeroImpl
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').subEqAddNeg hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').cEqZero_2 hC h3)).symm

end HqnFinrankEqOneIffEqTopTheory

open HqnFinrankEqOneIffEqTopTheory in
theorem intermediateFieldAdjoin_27 : PlaceConditionCondition_12 := by
  intro _ algebraMapInProof_152 _ hN hSub hSR hAintInProof hH hdInProof hI hZImpl hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have hdegImpl : 2 * (genusImpl k F : ℤ) + 1 ≤ (n • Φ.K + 0).asIdealEqP := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, algebraMapInProof_152 k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (PlaceImpl k F) := infinitePlaceInProof_37 hdInProof hZImpl hM hA hC
  have hsep : ∀ Q₁ Q₂ : PlaceImpl k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.valuationIdentity f ∧ Q₂.valuationIdentity f ≤ -1 := by
    intro Q₁ Q₂ hNeInProof
    obtain ⟨q, hq, q', hq', hq0Impl, hConstantCoeffEqZero_2, h1, h2⟩ := isIntegralDistinct_3 hN hI hM _ hdegImpl hNeInProof
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', hConstantCoeffEqZero_2, rfl⟩,
      div_ne_zero hq0Impl hConstantCoeffEqZero_2, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (PlaceImpl k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (PlaceImpl k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, hFLNePolynomial, rEqZero, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at hFLNePolynomial
    obtain ⟨c, rfl⟩ := hFLNePolynomial
    have hc : c ≠ 0 := by
      rintro rfl
      exact rEqZero (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨hAlgebraMapLeT, hfin⟩ := hSub k F L hbot
  have := hAlgebraMapLeT
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.finitePlaceEqFinrank L)
  have hLogLePow_11 : Q ∈ T := (hT Q).1 rfl
  have isDedekindDomainHeightOneSpectrum_8 : Q.hasDerivAtEqEta L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, hLogLePow_18, hNeInProof⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have coefficientNormInProof : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hLogLePow_11, h⟩
    rw [coefficientNormInProof, Finset.sum_singleton, isDedekindDomainHeightOneSpectrum_8] at hsum
    omega
  obtain ⟨f, hFLNePolynomial, rEqZero, h1, h2⟩ := hsep Q Q₂ hNeInProof.symm
  have hValueEqZero_26 : (⟨f, hFLNePolynomial⟩ : L) ≠ 0 := fun h => rEqZero (congrArg Subtype.val h)
  have r1 := hAintInProof k L F Q ⟨f, hFLNePolynomial⟩ hValueEqZero_26
  have r2 := hAintInProof k L F Q₂ ⟨f, hFLNePolynomial⟩ hValueEqZero_26
  rw [(hT Q₂).2 hLogLePow_18] at r2
  have hmapImpl : algebraMap L F ⟨f, hFLNePolynomial⟩ = f := rfl
  rw [hmapImpl] at r1 r2
  rw [isDedekindDomainHeightOneSpectrum_8] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.hasDerivAtEqEta L : ℤ) := Int.natCast_nonneg _
  nlinarith

end Arithmetic.FunctionFieldCurves
