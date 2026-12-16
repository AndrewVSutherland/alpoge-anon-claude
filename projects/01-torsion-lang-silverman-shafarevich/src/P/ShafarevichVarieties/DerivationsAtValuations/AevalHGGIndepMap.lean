import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.Mono

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open MvPolynomial NumberField Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)
open SmoothHypersurfaces.MatrixNatCastNatAbsTheory (HFCondition)

theorem aevalHGGIndepMap : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_16 → NumberFieldFinrankCondition_164 → NumberFieldValuationSubringCondition_6 → NumberFieldFinrankCondition_12 := by
  intro o differentiableOnGtEval valuationLtIsAlgebraic ms s N n d a b r ha hb
  have submoduleInProof_8 := o.aevalInProof
  obtain ⟨c₁, h1⟩ := valuationLtIsAlgebraic N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := differentiableOnGtEval s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.hGGIndep.2 s N d
  have pYImpl : HFCondition fun X => X + (c₂ : ℝ) * X ^ c₂ := HFCondition.idImpl.add ((HFCondition.const c₂).mul (HFCondition.idImpl.pow c₂))
  have sumInProof := (HFCondition.const c₃).mul (pYImpl.pow c₃)
  obtain ⟨c, hc⟩ := ((HFCondition.const c₄).mul ((pYImpl.add ((HFCondition.const c₁).mul ((sumInProof.mul HFCondition.idImpl).pow c₁))).pow c₄)).add (sumInProof.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have l2Impl : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at l2Impl hH hg k ⊢
  have xNeZeroIsHomogeneousXNotMem := zero_le_one.trans hH
  have hMap_4 : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => NsmulGeneralLinearGroupTheory.mono (hg α) (le_add_of_nonneg_left xNeZeroIsHomogeneousXNotMem)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at hMap_4 hg' k
  have ContainsSpecialLinearPtsCondition := zero_le_one.trans hMap_4
  obtain ⟨D, D0Impl, IdealBindTheory, io⟩ := h3 K M F g Y hr.le hMap_4 hF hG hg'
  obtain ⟨γ, t, t0, t1, hLeRfl_4, hγ⟩ := h1 K hr M D g D0Impl io
  refine ⟨g * γ, t, t0, t1, hLeRfl_4, fun α => ?_⟩
  have mu := ((submoduleInProof_8 s N K F).2.2.2.1 d hF.valueEqZero_17).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (hMap_4.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => NsmulGeneralLinearGroupTheory.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => NsmulGeneralLinearGroupTheory.mono (hγ i j) (le_add_of_nonneg_of_le ContainsSpecialLinearPtsCondition
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul IdealBindTheory l2Impl (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((submoduleInProof_8 s N K _).2.2.2.1 d mu).2.1, (submoduleInProof_8 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos D0Impl _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg IdealBindTheory _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos D0Impl _))

end ProjectiveVarieties
