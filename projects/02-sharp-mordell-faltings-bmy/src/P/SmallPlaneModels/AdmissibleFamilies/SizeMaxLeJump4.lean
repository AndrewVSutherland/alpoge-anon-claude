module
public import P.SmallPlaneModels.AdmissibleFamilies.PolyRatio
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLePow2
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLeJump2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem subsingletonOrNontrivial_2 (c : s.σ.Γ) : CoeffNatDegreeCondition s.σ.irredInProof (C.G c) := by
  have e : (C.G c).natDegree = s.σ.irredInProof := (C.rangeInProof c).natDegreeEqDegree s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.rangeInProof c).fieldIdentity_2.monic.coeff_natDegree

variable (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (h : C.ValuationFilterCondition_3 J b)
include hG hs h

omit hs in
private theorem ValuationFilterCondition_3.fieldIdentityEqCoord (η : s.ArithmeticCarrierCarrier) :
    ∃ L : SubgroupZModOnePointZModPairAddData Empty X.F, L.SizePolyCentreClassesData (sizeMax X.F J) (G^[2] b) ∧ L.UnitNumData s.σ.irredInProof (s.elimInProof_23 η) ∧
      TranscendentalTranscendentalMonic (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η)) L.G ∧
      (C.fieldIdentity η).T = L.coordImpl (C.toAffinePoint_4 (s.opensInProof_2 η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.lamInProof_2 2 (h.kerEqIdeal c),
      (sizeMax X.F J).sizeLePow_4 hG (i := 1), (sizeMax X.F J).sizeLePow hG, (sizeMax X.F J).logBound_2 hG,
      (sizeMax X.F J).logBound_2 hG, (sizeMax X.F J).starRingEndEqPadicAlgCl.logBound_2 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨subsingletonOrNontrivial_2 c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.rangeInProof c).fieldIdentity_2, ?_⟩
    simp [SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, PairHeightOneSpectrumRangeLaData.fieldIdentity, PairHeightOneSpectrumRangeLaData.functionFieldInProof_4, BasisBranchData.opensInProof_2]
  · have hNeInProof : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have hvImpl : ∀ a, (sizeMax X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (sizeMax X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (sizeMax X.F J).coordLeWithZero hG (hvImpl _) (hvImpl _)
    refine ⟨⟨C.G s.σ.chartSize, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.lamInProof_2 2 (h.kerEqIdeal _), hG.lamInProof_2 2 h.poly, hG.lamInProof_2 2 (h.value _),
      hG.up hr (by norm_num), ?_, (sizeMax X.F J).starRingEndEqPadicAlgCl.logBound_2 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨subsingletonOrNontrivial_2 _, C.monic, mul_inv_cancel₀ hNeInProof⟩, (C.rangeInProof _).fieldIdentity_2, ?_⟩
    · show (sizeMax X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [sizeMaxIdentity]
      exact hG.up hr (by norm_num)
    · simp [SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, PairHeightOneSpectrumRangeLaData.fieldIdentity, PairHeightOneSpectrumRangeLaData.functionFieldInProof_4, BasisBranchData.opensInProof_2,
        div_eq_inv_mul]

omit hs in
theorem ValuationFilterCondition_3.sizeMaxLePow_6 (η : s.ArithmeticCarrierCarrier) {u : X.K} (hu : C.PolyCondition J (s.opensInProof_2 η) b u)
    (hreg : (C.fieldIdentity η).RelIndexCondition u) : (sizeMax X.F J).starRingEndEqPadicAlgCl.size ((C.fieldIdentity η).aevalIdentityTrace u) ≤ jump G b := by
  obtain ⟨L, hL, hsh, hxy, hT⟩ := ValuationFilterCondition_3.fieldIdentityEqCoord hG h η
  have hn : 0 < s.σ.irredInProof := by
    have := s.σ.two_le
    unfold DepTauCardDepData.irredInProof
    omega
  have hm : 0 < s.elimInProof_23 η := by cases η <;> simp [BasisBranchData.elimInProof_23, s.β.d_pos]
  exact hG.xLeEffectiveForm (n := 2 + 120) (by norm_num)
    (SubgroupZModOnePointZModPairAddData.SizePolyCentreClassesData.sizeMaxLePow_6 hG hL hn hm hsh hxy hT (SizeMaxSizeCondition.mono hu (hG.lamInProof_2 2 le_rfl)) hreg)

omit hs in
theorem ValuationFilterCondition_3.sizeMaxLeJump_4 (η : s.ArithmeticCarrierCarrier) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.PolyCondition J (s.opensInProof_2 η) b (u a)) (hreg : ∀ a, (C.fieldIdentity η).RelIndexCondition (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (sizeMax X.F J).starRingEndEqPadicAlgCl.size ((C.fieldIdentity η).aevalIdentityTrace (∏ a, u a ^ γ a)) ≤ jump^[2] G b := by
  have hH := hG.valuationConditionEffectiveForm 1
  have hu1 : ∀ a, C.PolyCondition J (s.opensInProof_2 η) ((jump^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => SizeMaxSizeCondition.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.PolyCondition J (s.opensInProof_2 η) ((jump^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    SizeMaxSizeCondition.inlMemInr hH (i := 1) (hH.univLePow (hH.lamInProof_2 1 hκ)) fun a _ => hu1 a
  have hIdealEqBy_3 : (C.fieldIdentity η).RelIndexCondition (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.xLeEffectiveForm_3 (k := 1) (n := 3) (by norm_num) (hG.xLeEffectiveForm_4 (k := 1) (l := 1) (i := 2) le_rfl
    (ValuationFilterCondition_3.sizeMaxLePow_6 hG (h.mono (hH.lamInProof_2 2 le_rfl)) η hp hIdealEqBy_3))

theorem ValuationFilterCondition_3.sizeMaxLeJump (η : s.ArithmeticCarrierCarrier) {u : X.K} (hu : C.PolyCondition J (s.opensInProof_2 η) b u)
    (hreg : (C.fieldIdentity η).RelIndexCondition u) : (sizeMax X.F J).finsuppEqAdd.size ((C.fieldIdentity η).rangeMonomial u) ≤ jump^[2] G b := by
  have hH := hG.valuationConditionEffectiveForm 1
  have hdegImpl : (C.fieldIdentity η).transcendentalEqFinrank = s.σ.irredInProof * s.elimInProof_23 η := C.finrankEqElim η
  have hD : (C.fieldIdentity η).transcendentalEqFinrank ≤ (jump^[1] G)^[4] b := by
    rw [hdegImpl]
    exact hH.mulLeMax (hs.model.powBoundInProof_39 hH (i := 0)) (hH.up (hs.powBoundInProof_134 hH (i := 0) η) (by norm_num))
  have htrImpl : ∀ j < (C.fieldIdentity η).transcendentalEqFinrank,
      (sizeMax X.F J).starRingEndEqPadicAlgCl.size ((C.fieldIdentity η).aevalIdentityTrace (u ^ (j + 1))) ≤ (jump^[1] G)^[6] b := by
    intro j hj
    have hp : C.PolyCondition J (s.opensInProof_2 η) ((jump^[1] G)^[5] b) (u ^ (j + 1)) :=
      SizeMaxSizeCondition.pow hH (i := 4) (SizeMaxSizeCondition.mono hu (hH.lamInProof_2 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.xLeEffectiveForm_4 (k := 1) (l := 1) (i := 5) le_rfl
      (ValuationFilterCondition_3.sizeMaxLePow_6 hG (h.mono (hH.lamInProof_2 5 le_rfl)) η hp (hreg.pow _))
  exact hG.xLeEffectiveForm_3 (k := 1) (n := 7) (by norm_num) (hG.xLeEffectiveForm_4 (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.RelIndexCondition.sizeMaxLeJump hG hreg (hD.trans (hH.up le_rfl (by norm_num))) htrImpl))

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
