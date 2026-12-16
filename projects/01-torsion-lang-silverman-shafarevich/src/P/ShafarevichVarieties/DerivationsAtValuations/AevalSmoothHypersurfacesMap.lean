import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.Mono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open MvPolynomial NumberField Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)
open SmoothHypersurfaces.MatrixNatCastNatAbsTheory (HFCondition)

theorem aevalSmoothHypersurfacesMap : CramerGeneratesSolutionsGlobalData → NumberFieldValuationSubringCondition_6 := by
  intro o s N n d a b c₀ ha
  have submoduleInProof_8 := o.aevalInProof
  have sh := o.smoothHypersurfaces_3
  obtain ⟨c₁, h1⟩ := o.smoothHypersurfaces_9 c₀
  obtain ⟨c₆, h6Impl⟩ := o.hGGIndep.2 s N d
  obtain ⟨c₂, c₃, c₄, diagonalInProof_6, h3⟩ := NsmulGeneralLinearGroupTheory.sMemEval submoduleInProof_8 sh o.algebraicIndependentGtIdeal o.globalInProof o.globalInProof_2 o.globalInProof_7 o.globalInProof_13 o.powDvdIdeal o.hGGIndep ha b s N n d c₁
  have powerSeriesCoeff_14 : HFCondition fun X => (c₆ : ℝ) * X ^ c₆ := (HFCondition.const c₆).mul (HFCondition.idImpl.pow c₆)
  have p3Impl := (HFCondition.const c₃).mul (powerSeriesCoeff_14.pow c₃)
  obtain ⟨c, hc⟩ := (HFCondition.const c₂).mul ((powerSeriesCoeff_14.add (((((HFCondition.const diagonalInProof_6).mul (((HFCondition.const 1).add p3Impl).pow (c₁ * (N * N)))).mul
    ((HFCondition.const c₄).mul (powerSeriesCoeff_14.pow c₄))).mul HFCondition.idImpl).mul p3Impl)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ M F H hM H1 hF hG ⟨L, _, _, _, g, hL, hCardIdentity_4⟩
  obtain ⟨L', _, _, _, schemeInProof_20, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hX
  have l2Impl : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hX) H1
  have hS : ∀ α, CardNatAbsCondition ((M : ℝ) * |(discr K : ℝ)| * H) ((aevalInProof g.val (map (algebraMap K L) F)).coeff α) := fun α =>
    ⟨(hCardIdentity_4 α).1.imp fun _ k => ⟨k.1, k.2.1.trans l1, k.2.2⟩, fun ι => ((hCardIdentity_4 α).2 ι).trans l1⟩
  have hF' : SupportElimInrCondition d (map (algebraMap K L') F) := ((submoduleInProof_8 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.valueEqZero_17
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : aevalInProof g'.val (map (algebraMap K L') F) = map (algebraMap L L') (aevalInProof g.val (map (algebraMap K L) F)) := by
    rw [((submoduleInProof_8 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, hBB, hT⟩ := (h6Impl L' (aevalInProof g'.val (map (algebraMap K L') F)) _ (((submoduleInProof_8 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((submoduleInProof_8 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) hBB) hF hG hT
  refine ⟨γ, fun α => NsmulGeneralLinearGroupTheory.mono (hγ α) (le_trans ?_ (hc _ hH).2)⟩
  have xNeZeroIsHomogeneousXNotMem := zero_le_one.trans hH
  have ContainsSpecialLinearPtsCondition := zero_le_one.trans hX
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at l2Impl xNeZeroIsHomogeneousXNotMem ⊢
  generalize (M : ℝ) * |(discr K : ℝ)| = Y at l2Impl ContainsSpecialLinearPtsCondition ⊢
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l2Impl (by positivity)) (by positivity))) _) c₂.cast_nonneg

end ProjectiveVarieties
