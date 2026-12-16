module
public import P.SzpiroConjecture.FixedLocusForms.PowIdentity
public import P.SzpiroConjecture.FixedLocusForms.VolumeEqZero
public import P.SzpiroConjecture.FixedLocusForms.EncardBound
public import P.SzpiroConjecture.FixedLocusForms.SumLeIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma continuousGt_23 (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma measurableSetGt (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (continuousGt_23 δ⁻¹).measurable isClosed_fd.measurableSet

private lemma measurableSetInProof_25 (h Y : ℝ) : MeasurableSet (toExtLeMatrix h Y) := by
  have hreImpl : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have himImpl : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const hreImpl).inter
    ((measurableSet_lt hreImpl measurable_const).inter (measurableSet_le measurable_const himImpl))

private instance instCountableInProof : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma lintegralMonoSetImageMonoLe (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : ofComplexInProof_3 g s ≤ ofComplexInProof_3 g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma sumBound_189 (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    ofComplexInProof_3 g (⋃ n, A n) ≤ ∑' n, ofComplexInProof_3 g (A n) := by
  unfold ofComplexInProof_3
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma powInclusion_3 (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ toExtLeMatrix 1 Y := by
  rintro _ ⟨_, ⟨⟨⟨w, hw, rfl⟩, hY⟩, hn⟩, rfl⟩
  replace hY : Y ≤ (γ • w).im := hY
  replace hn : ⌊(γ • w).re⌋ = n := hn
  refine ⟨⟨w, hw, by simp [mul_smul]⟩, ?_, ?_, ?_⟩
  · rw [re_T_zpow_smul]
    have := Int.floor_le (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [re_T_zpow_smul]
    have := Int.lt_floor_add_one (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [im_T_zpow_smul]
    exact hY

theorem hCdefHterm : CorollariesCondition_203 := by
  intro submoduleFrame_2 g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ toExtLeMatrix 1 Y with hCdef
  have htermImpl : ∀ γ : s, ofComplexInProof_3 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, ofComplexInProof_3 g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (continuousGt_23 _)))
    rw [submoduleFrame_2 g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (lintegralMonoSetImageMonoLe g hcover).trans ((sumBound_189 g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← powIdentity_273 g hT (-n)]
    exact lintegralMonoSetImageMonoLe g (powInclusion_3 _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have hCm : ∀ p, MeasurableSet (C p) := fun p =>
    (measurableSetGt _).inter (measurableSetInProof_25 1 Y)
  have hCS : ∀ p, C p ⊆ toExtLeMatrix 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := volumeEqZero_8
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast encardBound_11 s hs τ hτ
  have hoverImpl := sumLeIntegral hf (measurableSetInProof_25 1 Y) hCm hCS 2 hae
  calc ∑' γ : s, ofComplexInProof_3 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, ofComplexInProof_3 g (C (γ, n)) := ENNReal.tsum_le_tsum htermImpl
    _ = ∑' p : s × ℤ, ofComplexInProof_3 g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * ofComplexInProof_3 g (toExtLeMatrix 1 Y) := by
      simp only [volumeIdentity_4]
      exact_mod_cast hoverImpl

end Corollaries
