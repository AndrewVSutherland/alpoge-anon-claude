module
public import P.GaussianGeometryMethod.UltralimitSequences.EventuallyLeConstBound
import P.GaussianGeometryMethod.UltralimitSequences.InfIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

open ConeActMulActionDepthData

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
theorem updateIdentity_12 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z) {α γ : σ} (hNeInProof : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCondition fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AsymptoticsUpdateTheory.isCMConditionGt hZImpl hNeInProof h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AsymptoticsUpdateTheory.finIdentity_4 W hn h hZImpl hNeInProof hP hw
  | inf u => exact AsymptoticsUpdateTheory.infIdentity_3 W hn h hZImpl hNeInProof hP hw

private theorem logLeExp_2 {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.FilterLogCondition w) (hy : R.FilterLogCondition y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.FilterLogCondition (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.FilterLogCondition (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨AsymptoticsUpdateTheory.filterUpwardsHw hw hy ?_, AsymptoticsUpdateTheory.filterUpwardsHw hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨hJ0Impl, hl, _, hl', h⟩
    rw [← Real.exp_log hJ0Impl, ← Real.exp_add, Real.exp_log hJ0Impl]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨hJ0Impl, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hJ0Impl, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem eventuallyOfForall_2 : R.FilterExpCondition_2 (1 : uniformOnInProof) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem finIdentity_6 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R)
    (hd : 0 < (valuationSubringInProof.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → submoduleProjectiveVarieties}
    {v : ι → ℕ → ℝ} (hV : R.LocMeasureCondition_2 V v) {α γ ξ : ι} (hαγ : α ≠ γ) (hNeInProof_20 : α ≠ ξ) (hNeInProof_19 : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : SubMembershipCondition (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + coeffEqSupport u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, hMvPolynomialEqCoeff, hUpdateOfNe_2⟩ := logLeExp_2 (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have inrInProof_41 : R.FilterLogCondition fun i => v ξ i + Real.log (u i) :=
    AsymptoticsUpdateTheory.filterUpwardsHw (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1, h.1] with i injectiveInProof_272 h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have pairInProof_27 : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((valuationSubringInProof.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have hUpdateOfNe : SubMembershipCondition (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have hlev : ∀ l, subMembership (fun j => y (α, j)) l ≤ subMembership (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have hNeInProof : ∀ᶠ i in (R.U : Filter ℕ), (1 : uniformOnInProof) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + coeffEqSupport u • V γ) with updateInProof_26
  set V₁ := Function.update V α (V α + (-1 : uniformOnInProof) • V ξ) with updateUniformOn
  have hV₂ : R.LocMeasureCondition_2 V₂ v :=
    AsymptoticsUpdateTheory.updateInProof hV hαγ (by filter_upwards [hUpdateOfNe_2] with i hi; simpa [coeffEqSupport] using hi)
  have hV₁ : R.LocMeasureCondition_2 V₁ v :=
    AsymptoticsUpdateTheory.updateInProof hV hNeInProof_20 (by filter_upwards [hMvPolynomialEqCoeff, hξ] with i hi injectiveInProof_272; simpa [injectiveInProof_272] using hi)
  have hUpdateOfNeIdentity_5 : V₂ ξ = V ξ := Function.update_of_ne hNeInProof_20.symm _ _
  have hUpdateOfNeIdentity_4 : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have hUpdateOfNeIdentity_6 : V₁ ξ = V ξ := Function.update_of_ne hNeInProof_20.symm _ _
  have hUpdateOfNeIdentity_3 : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have E1Impl := updateIdentity_12 W hn h hd hV₂ hNeInProof_19 pairInProof_27 inrInProof_41 y hUpdateOfNe
  have E3 := updateIdentity_12 W hn h hd hV₁ hNeInProof_19 pairInProof_27 inrInProof_41 y hUpdateOfNe
  set V₃ := Function.update V₁ ξ ((valuationSubringInProof.fin u).natDegreeIdentity (V₁ ξ) (V₁ γ)) with updateValuationSubring
  have arithmeticCondition_168 : FamImpl R V₃ := by
    have hs : R.MeasureUniformOnCondition (V₁ ξ + coeffEqSupport u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      UltrafilterFilterAtTopUniformOnData.IsCMCondition.addGtLog_3 (AsymptoticsUpdateTheory.isCMConditionGt hV₁ hNeInProof_19 h.1 hd pairInProof_27 inrInProof_41) ()
    have := FamImpl.mvPolynomialDvdAeval (FamImpl.famInProof_2 hV₁) hNeInProof_19 eventuallyOfForall_2 hNeInProof ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : uniformOnInProof) • V ξ) + (V ξ + coeffEqSupport u • V γ) = V α + coeffEqSupport u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have hAddIdentity_211 : V₃ α + V₃ ξ = V₂ α := by
    rw [updateValuationSubring, Function.update_self, Function.update_of_ne hNeInProof_20, hUpdateOfNeIdentity_6, hUpdateOfNeIdentity_3, updateUniformOn, Function.update_self,
      updateInProof_26, Function.update_self]
    exact hsum
  have E2 := W.toConeActMulActionDepthData.updateIdentity_2 V₃ α ξ 1 1 y hNeInProof_20 arithmeticCondition_168.1 arithmeticCondition_168.2 eventuallyOfForall_2 eventuallyOfForall_2 hNeInProof
    ⟨v α, by rw [one_smul, one_smul, hAddIdentity_211]; exact hV₂.addGtLog α⟩ hlev
  have key : Function.update V₃ α ((1 : uniformOnInProof) • V₃ α + (1 : uniformOnInProof) • V₃ ξ) =
      Function.update V₂ ξ ((valuationSubringInProof.fin u).natDegreeIdentity (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, hAddIdentity_211, hUpdateOfNeIdentity_5, hUpdateOfNeIdentity_4]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne hNeInProof_20]
    · by_cases hCase_6 : β = ξ
      · subst hCase_6; simp [V₃, hUpdateOfNeIdentity_6, hUpdateOfNeIdentity_3, Function.update_of_ne hNeInProof_20.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne hCase_6, Function.update_of_ne hβα]
  have SubPairwiseCondition : W.K V₁ y = W.K V y := by
    have := W.toConeActMulActionDepthData.updateIdentity_2 V α ξ 1 (-1) y hNeInProof_20 (FamImpl.famInProof_2 hV).1 (FamImpl.famInProof_2 hV).2
      eventuallyOfForall_2 ⟨0, Eventually.of_forall fun i => by simp⟩ hNeInProof
      ⟨v α, by have := hV₁.addGtLog α; rwa [updateUniformOn, Function.update_self, ← one_smul uniformOnInProof (V α)] at this⟩ hlev
    rwa [one_smul] at this
  rw [← E1Impl, ← key, E2, E3, SubPairwiseCondition]

theorem finUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulActionDepthData.MatrixTranslateIsSymmPhaseCases (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, hUpdateOfNe_2⟩ := logLeExp_2 (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y hNeInProof hZImpl hPowEqAeval_2 hAlgebraMapDistinct_8 _ hI
  subst hPowEqAeval_2 hAlgebraMapDistinct_8
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + coeffEqSupport u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (ConeActMulActionDepthData.distLeE_2 W.toConeActMulActionDepthData h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, fIdentity⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 (τ := Fin m) hZImpl.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := fIdentity (fun β _ v => v β) z hZImpl
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => hNeInProof (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + coeffEqSupport u • Sum.elim Z X (Sum.inl γ)) with valuationSubringComap_3
  have hV' : R.LocMeasureCondition_2 V' _ :=
    AsymptoticsUpdateTheory.updateInProof hV hαγ (by filter_upwards [hUpdateOfNe_2] with i hi; simpa [coeffEqSupport] using hi)
  have hF := FamImpl.famInProof_2 hV
  have hF' := FamImpl.famInProof_2 hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with hBdefImpl
  have hA : ∀ {Y : σ ⊕ Fin m → submoduleProjectiveVarieties}, FamImpl R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.toConeActMulActionDepthData.locLamGt _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have hInlEqUpdate : V' ∘ Sum.inl = Function.update Z α (Z α + coeffEqSupport u • Z γ) := by
    funext β
    rw [valuationSubringComap_3, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', matrixInProof (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [ConeActMulActionDepthData.matrixEqMin W.toConeActMulActionDepthData hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    univInProof_4 W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    univInProof_4 W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', hInlEqUpdate], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine ConeActMulActionDepthData.embeddingSubtypeEq W.toConeActMulActionDepthData hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, valuationSubringComap_3, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← MetricSpaceZeroMulActionCombClass.powEqFinrank] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change matrixInProof _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [valuationSubringComap_3, finIdentity_6 W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end DistGtValuationSubringFilterDepth

end ArithmeticProofFramework.Ultralimits
