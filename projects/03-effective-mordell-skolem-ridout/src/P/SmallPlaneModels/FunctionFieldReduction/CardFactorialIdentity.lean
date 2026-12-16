module
public import P.SmallPlaneModels.FunctionFieldReduction.TranscendentalTranscendental
public import P.SmallPlaneModels.FunctionFieldReduction.PowIff
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

variable {sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition} {z : L}

theorem MapDomainCondition.cardFactorialEqMapDomain (hspImpl : R.MapDomainCondition sp) (h : R.IsSmoothIsSaturatedCondition) (hz : R.DependentCondition z) :
    supportValuationSubring cardFactorial (R.existsPresheafStalk z) = (supportValuationSubring k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.cardFactorial_10
  refine dEqE (fun Q => ?_) ?_
  swap
  · rw [mapDomainEqDegree_2, (degreeEqGenus hzs).1, (degreeEqGenus hzb).1, h.genusIdentity]
  obtain ⟨x, hx⟩ := h.algebraMapInProof_15
  obtain ⟨t, ht, elimInProof_170⟩ : ∃ t, R.MemTranscendentalTranscendentalData t ∧ Q.1 (R.existsPresheafStalk t) ≤ 1 := by
    rcases le_total (Q.1 (R.existsPresheafStalk x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.fderivIdentity, ?_⟩
      rw [eqInvOfMulEqOneRightMulInvCancelEq, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := valuationIdentityIdentity_16 ht.transcendental elimInProof_170
  obtain ⟨m₁, hm₁⟩ := ht.cardFactorialEqB h.genusIdentity
  obtain ⟨b, hbL, hb0Impl, hBMemRoots, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, hALeL, haW, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : Dv k L) ≤ m • (natDegreeBound k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := hspImpl _ _ (addMembership_20 hzs hE hALeL)
  rw [hz.hCardFactorialIdentity a haW, hab] at hd
  obtain ⟨hd0Impl, hMvPolynomialIdentity_8⟩ := valuationIdentityDistinct_6 hzb hBMemRoots
  have hQ := (valuationIdentityIff_3 hd0Impl).1 hd Q
  rw [hMvPolynomialIdentity_8] at hQ
  have valuationWithZero_4 : ((2 • m • (natDegreeBound k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← hspImpl.cardFactorialEqMapDomain_3 ht]
    simp [(iffMaxIdentityMaxEqRightIff).2 elimInProof_170]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, valuationWithZero_4, add_zero] at hQ
  linarith

theorem MapDomainCondition.cardFactorialEqMapDomain_2 (hspImpl : R.MapDomainCondition sp) (h : R.IsSmoothIsSaturatedCondition) (hz : R.DependentCondition z)
    (n : ℕ) : submoduleInProof_62 cardFactorial (R.existsPresheafStalk z) n = pImpl (((n : ℤ) • supportValuationSubring k z).mapDomain sp) := by
  rw [submoduleInProof_62, hspImpl.cardFactorialEqMapDomain h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
theorem genusLeDegree (hz : CoeffSubfieldCondition k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genusImpl k L) :
    2 * (genusImpl k L : ℤ) ≤ ((n : ℤ) • supportValuationSubring k z).degree := by
  rw [map_zsmul, (degreeEqGenus hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ genusImpl k L := by exact_mod_cast hg
  nlinarith

theorem MapDomainCondition.cardFactorialIdentity_4 (hspImpl : R.MapDomainCondition sp) (h : R.IsSmoothIsSaturatedCondition) (hz : R.DependentCondition z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genusImpl k L) :
    R.submoduleCardFactorial (submoduleInProof_62 k z n) = submoduleInProof_62 cardFactorial (R.existsPresheafStalk z) n := by
  rw [submoduleInProof_62, hspImpl.mapDomainIdentity_5 h ((genusLeDegree hz.isSeparating hn hg).trans' (by omega)),
    ← hspImpl.cardFactorialEqMapDomain_2 h hz n, submoduleInProof_62]

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
