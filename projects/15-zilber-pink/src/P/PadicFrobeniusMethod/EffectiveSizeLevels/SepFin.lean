import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Subalgebra2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixGtSubmoduleMatrix
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimeSubalgebraCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv subringInProof natDegreeBound)
open Top.TopAdjoinIUnionTheory
open Top (dualNumber)
open PadicFrobenius (DetTopCondition_2 DetTopCondition)
theorem sepFin_2 : SubgroupZModModelCondition_8 := by
  classical
  intro _ univPiFinset mulIdentityOneIdentity sep subalgebraInProof_271 fin good sepFin_3 S ord D selImpl
  obtain ⟨k, hStarMul, hordImpl⟩ := ord D selImpl
  haveI := hStarMul
  obtain ⟨submoduleInProof_18, hSubmodule_21, integerInProof_15⟩ := matrixGtSubmoduleMatrix k
  refine ⟨submoduleInProof_18 * D.n.factorial, (S.C D).ζ 3, mul_pos hSubmodule_21 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf valuationBound hmkImpl => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨cardBound_4, hIn, hkx⟩ := (good D (S.C D)).2 x (subDepSInfLe_2 D valuationBound)
  haveI : FiniteDimensional ℚ cardBound_4 := hIn.2.1
  have hOrd_2 := (S.C D).wf _ x x u hmkImpl
  rcases Nat.eq_zero_or_pos f with rfl | pairIdentity
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x valuationBound.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [arithmeticAction], fun N _ i j => by simp⟩
    have hmk' : (S.C D).SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at hmkImpl; exact hmkImpl
    obtain ⟨hf1, -⟩ := fin D (S.C D) cardBound_4 x hIn M hM.1
    have cg := hf1 _ _ _ m1 hmk'
    obtain ⟨j, A, e⟩ := eqvInProof_35 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show isAlgebraicIff (1 : FlipCondition D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, aevalEqEvalEval, idealInProof_3, hPc⟩ := sep D 𝔱 x valuationBound
  obtain ⟨N, inlInr_2, hN⟩ := hordImpl 𝔱 x δ₀ valuationBound hsep
  obtain ⟨-, -, hIdealIdentity_5, -⟩ := subalgebraInProof_271 D x valuationBound.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (matrixEqX_4 D valuationBound.1.2.2 hsep.1.2.2)
  haveI : Finite (rtImpl δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (rtImpl δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : dualNumber := k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀) ⊔ cardBound_4
  have tmInProof_2 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer valuationSubringArithmeticAction ((S.C D).ζ 3)) hζ f
  have hSubmoduleMatrixEqBy_5 : submoduleMatrix_2 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : submoduleInProof_18 ∣ submoduleInProof_18 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ submoduleInProof_18 * D.n.factorial).trans cf
    have h1 : submoduleMatrix_2 k τ := by
      show submoduleMatrix_2 k (v.σ ^ f); rw [hs, pow_mul]; exact (rangeIdentity_2 k).pow_mem (integerInProof_15 v.σ) s
    have h2 : submoduleMatrix_2 (IntermediateField.adjoin ℚ (rtImpl δ₀)) τ := by
      show submoduleMatrix_2 _ (v.σ ^ f); rw [hs', pow_mul]; exact (rangeIdentity_2 _).pow_mem (submoduleMatrixIntermediateField_2 δ₀ v.σ) s'
    exact submoduleMatrixIffIntermediate.2 (sup_le (sup_le (submoduleMatrixIffIntermediate.1 h1) (submoduleMatrixIffIntermediate.1 h2)) (submoduleMatrixIffIntermediate.1 (hkx τ u tmInProof_2 hmkImpl)))
  let mk : valuationSubringArithmeticAction → ℕ → FlipCondition D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).SrcTgtCoreConditionToRData σ x x w then h.choose else 1
  have hmk1 : ∀ σ, submoduleMatrix_2 k' σ → (S.C D).SrcTgtCoreConditionToRData σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact hmkImpl
    · have ex := (univPiFinset D (S.C D) cardBound_4 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have hmk2 : ∀ σ, (S.C D).SrcTgtCoreConditionToRData σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact hmkImpl
    · by_cases ex : ∃ w, (S.C D).SrcTgtCoreConditionToRData σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have hIfPosIdentity_2 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => subalgebraInProof_136 (Complex.I * eval b idealInProof_3)
  obtain ⟨P, hPb, hPe⟩ := sepFin_3 D.n N δ₀ wt k' mk inlInr_2 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (rtImpl δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀))
        (IntermediateField.subset_adjoin ℚ (rtImpl δ₀) hb)), hIdealIdentity_5 b hb, oneBound_140 _, by
      obtain ⟨z, hz, hzb⟩ := zNeMatrix δ₀ hb
      show subalgebraInProof_136 (Complex.I * eval b⁻¹ idealInProof_3) = -subalgebraInProof_136 (Complex.I * eval b idealInProof_3)
      rw [starRingEndIdentity_13 (hIdealIdentity_5 b hb)]; exact (comapIdentityEqEval D valuationBound.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, hFinCardBound, hE⟩ := fin D (S.C D) cardBound_4 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (hmk1 _ ((rangeIdentity_2 k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (hmk1 σ' hσ') (hmk1 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (hmk1 σ hσ)).2.2.2.1 M' M hM hd, E, hFinCardBound, fun σ hσ => ?_⟩
      rcases hmk2 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : submoduleMatrix_2 k' w.σ := hw.aevalEqU
      obtain ⟨ψ, hψ, hLamMembership_2, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (hmk1 _ hfw)
      obtain ⟨P', hP'⟩ := aevalEqEvalEval ψ hψ
      obtain ⟨-, -, hValuationBound_10, -⟩ := subalgebraInProof_271 D x valuationBound.1.1 ψ hψ.1.1 hψ.2.1 (matrixEqX_4 D valuationBound.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ hLamMembership_2 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := zNeMatrix δ₀ hb
      obtain ⟨e1, e2⟩ := matrixEqAeval_8 hP' hz hzb
      exact ⟨hValuationBound_10 _ e2, hψs z _ _ hz (comapIdentityEqEval D valuationBound.1.1 hPc hz hzb).1 e1⟩)
    p f v τ hSubmoduleMatrixEqBy_5 (pairIdentityPowIdentity v pairIdentity)
  rw [hIfPosIdentity_2] at hPe
  have hom := mulIdentity_516 hp D.L hPe fun M M0 a => (hOrd_2.2.2.2.2 M M0 a).1
  have det := aevalNeZero_26 δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', hRBound_3, a', ha'⟩ := existsDenProdPos a
    have mt : zeroLocusGt a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := subEqZeroMatrixEq hp hPe a' fun M i M0 => mulIdentityOneIdentity D (S.C D) τ x u hmkImpl a' (valueEqZero_771 D valuationBound mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hRBound_3.ne') this
  obtain ⟨iso, -⟩ := subalgebraInProof_271 D x valuationBound.1.1 _ hom det (matrixEqX_4 D valuationBound.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine isIntegralAeval_2 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end PureShimura.SpecialPointFrobenius
