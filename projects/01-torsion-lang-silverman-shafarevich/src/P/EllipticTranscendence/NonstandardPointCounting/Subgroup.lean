import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.ZetaEmb

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.ModelPointCounting.HBoundVarsBindTheory

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.ModelPointCounting

theorem sumIdentity_397 {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem logLePow_48 {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have ht0Impl : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div ht0Impl (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0Impl]
        congr 1
        push_cast
        ring

theorem mvPolynomialIdentity_148 {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem mvPolynomialLeTotalDegree_5 {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem mvPolynomialInclusion_2 {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v hvImpl
  have h1 := MvPolynomial.vars_mul _ _ hvImpl
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem mvPolynomialLeOne_17 {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

theorem analyticAtGt_37 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAtGt_32 {PrimrecPredEncCondition ℓ : ℕ} (j : Fin PrimrecPredEncCondition) {u : ℂ → X PrimrecPredEncCondition ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAtGt_37 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin PrimrecPredEncCondition → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

section frame

variable {M : ModelInProof} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 M.K 0} {g : ZetaCarrier_2 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {frameInProof : ModelEmbZetaZetaData M}

theorem frameIff_4 {S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ} {m : ℕ} {x : X M.K 0} :
    x ∈ frameInProof.pull S S' m ↔ x ∈ S m ∧ frameInProof.emb m x ∈ S' m := by
  unfold ModelEmbZetaZetaData.pull
  exact Finset.mem_filter

theorem frameIff_2 {m : ℕ} {y : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ} : y ∈ frameInProof.toRingHomInProof S m ↔ ∃ x ∈ S m, frameInProof.emb m x = y := by
  unfold ModelEmbZetaZetaData.toRingHomInProof
  exact Finset.mem_image

theorem frameEqCard (hF : frameInProof.Spec T S g Λ Pm) (m : ℕ) : (frameInProof.toRingHomInProof S m).card = (S m).card := by
  classical
  unfold ModelEmbZetaZetaData.toRingHomInProof
  convert Finset.card_image_of_injOn (hF.inj m)

theorem cardLeFrame {S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ} (hS' : ArgCondition_2 S' (frameInProof.toRingHomInProof S)) (m : ℕ) :
    (S' m).card ≤ (frameInProof.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((frameInProof.pull S S' m).image (frameInProof.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := frameIff_2.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (frameIff_4.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem matrixEqFrame (hF : frameInProof.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    matrixInProof_81 (g m x) e = (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (frameInProof.emb m x).1 (frameInProof.eg e) := by
  rw [← hF.hFrameEqToC m x hx]
  exact hF.hFrameIdentity m _ e

theorem frameIdentity_8 (hF : frameInProof.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin frameInProof.ℓ) :
    (frameInProof.emb m x).2 i = ∑ j, ((frameInProof.submoduleInProof_31 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.derivativeEqCoeff m (frameInProof.emb m x), hF.hFrameIdentity_2 m x hx]

theorem filterMembership_6 {n : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 n 0} {μ : Fin n → ℚ} :
    μ ∈ UnlikelyIntersections.GL.Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem frameHS_2 : UnlikelyIntersections.ModelPointCounting.ModelSequenceOfBlowupsCondition_6 := by
  intro M T S g Λ Pm frameInProof hT hF
  refine ⟨fun hB => ?_, fun k finiteIndexInProof_26 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (frameIff_4.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [frameEqCard hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := frameIff_2.mp hy
    intro i
    refine ⟨g m x (finiteIndexInProof_26 i) - frameInProof.g0Impl m (finiteIndexInProof_26 i), ?_⟩
    have h1 := matrixEqFrame hF hx (finiteIndexInProof_26 i)
    have h2 : matrixInProof_81 (g m x) (finiteIndexInProof_26 i) = ((g m x (finiteIndexInProof_26 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast cardLeFrame hS' m

theorem frameHS_5 : UnlikelyIntersections.ModelPointCounting.ModelSequenceOfBlowupsCondition_5 := by
  intro M T S g Λ Pm frameInProof hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • frameInProof.submoduleInProof_31 i, hF.hFrameNotMem κ hκ, ?_⟩
  rw [filterMembership_6]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hAevalIdentity_35⟩ := frameIff_4.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (frameInProof.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • frameInProof.submoduleInProof_31 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [frameIdentity_8 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hAevalIdentity_35
  rw [e1, sumIdentity_397] at h3
  exact h3.trans (logLePow_48 (hT.2 m) hη)

theorem frameHS_6 : UnlikelyIntersections.ModelPointCounting.ModelSequenceOfBlowupsCondition_7 := by
  intro M T S g Λ Pm frameInProof hT hF hl1Impl hl S' hS' frameHS_7
  set i0 : Fin frameInProof.ℓ := ⟨0, hl⟩ with hi0Impl
  have hNeInProof : (Pi.single i0 (1 : ℚ) : Fin frameInProof.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin frameInProof.ℓ → ℚ) i • frameInProof.submoduleInProof_31 i) = frameInProof.submoduleInProof_31 i0 := by
    simp [Pi.single_apply]
  have hvImpl := hF.hFrameNotMem _ hNeInProof
  rw [hs] at hvImpl
  refine ⟨frameInProof.submoduleInProof_31 i0, hvImpl, ?_⟩
  obtain ⟨C0, hC0Impl⟩ := hF.h_bound hl1Impl
  rw [filterMembership_6]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [hC0Impl, hF.hFrameIdentity_3, frameHS_7 C0] with m hb hc hclImpl
  obtain ⟨t0, ht0Impl⟩ := hclImpl
  rcases (S' m).eq_empty_or_nonempty with he | ⟨hTranscendentalIdentity, hValueNonneg_37⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [frameIff_4, he] at hx
  refine ⟨(hTranscendentalIdentity.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := frameIff_4.mp hx
  have e0 : ∑ j, ((frameInProof.submoduleInProof_31 i0 j : ℚ) : ℝ) * (x.1 j).im = ((frameInProof.emb m x).2 i0).im := by
    rw [frameIdentity_8 hF hxS, sumIdentity_397]
  rw [e0]
  have hh : frameInProof.h m (frameInProof.emb m x) = frameInProof.h m hTranscendentalIdentity := hc _ (hS' m hy) _ (hS' m hValueNonneg_37)
  have hb' := hb (frameInProof.emb m x) hTranscendentalIdentity
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have ht1Impl := ht0Impl _ hy
  have ht2Impl := ht0Impl _ hValueNonneg_37
  have coefficientNormInProof : 1 ≤ T m := hT.2 m
  have hLtOfLtOfLeIdentity : 0 < T m := by linarith
  have hd : ‖(frameInProof.emb m x).1 - hTranscendentalIdentity.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(frameInProof.emb m x).1 - hTranscendentalIdentity.1‖ = ‖((frameInProof.emb m x).1 - t0) - (hTranscendentalIdentity.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(frameInProof.emb m x).1 - t0‖ + ‖hTranscendentalIdentity.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have hprodImpl : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add hLtOfLtOfLeIdentity, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(frameInProof.emb m x).2 - hTranscendentalIdentity.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos hLtOfLtOfLeIdentity C0).le).trans hprodImpl.le)
  have hi : |((frameInProof.emb m x).2 i0).im - (hTranscendentalIdentity.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((frameInProof.emb m x).2 - hTranscendentalIdentity.2) i0).trans hE)
  have h1 := Real.one_le_rpow coefficientNormInProof hη.le
  linarith

theorem frameHS : UnlikelyIntersections.ModelPointCounting.ModelSequenceOfBlowupsCondition_3 := by
  intro M T S g Λ Pm frameInProof hT hF k finiteIndexInProof_26 hJImpl S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hG0Impl, differentiableAtInProof_33, mvPolynomialEval_42⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (finiteIndexInProof_26 i) - MvPolynomial.C ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (finiteIndexInProof_26 i) - ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hG0Impl
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend finiteIndexInProof_26
      (fun i => ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [mvPolynomialIdentity_148, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hJImpl.extend_apply, hcan]
  · intro v hvImpl
    have h1 := MvPolynomial.vars_bind₁ σ G hvImpl
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvPolynomialInclusion_2 (finiteIndexInProof_26 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvPolynomialLeTotalDegree_5 σ (fun i => mvPolynomialLeOne_17 _ _ _) G).trans differentiableAtInProof_33
  · intro x hx
    obtain ⟨hxS, hAevalIdentity_35⟩ := frameIff_4.mp hx
    rw [mvPolynomialIdentity_148, ← mvPolynomialEval_42 _ hAevalIdentity_35]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, matrixEqFrame hF hxS, hcan]

theorem subgroupInProof_38 : UnlikelyIntersections.ModelPointCounting.subgroupInProof_6 := by
  intro M T S g Λ Pm frameInProof hF
  obtain ⟨C, hz⟩ := hF.filterFrame
  filter_upwards [hF.encode, hz] with m xEmb hzmImpl
  obtain ⟨naturalInProof_46, laurentSeries, hζ, -⟩ := hzmImpl
  intro x hx y hy hy0 logHeightLeFinrank hnc hH
  have hx' : frameInProof.emb m x ∈ frameInProof.toRingHomInProof S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (frameInProof.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨fun s => frameInProof.galInProof_2 m (y s), fun s => frameInProof.zeta m (y s), ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => frameInProof.galInProof_2 m (y s) e) = fun s =>
        (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (frameInProof.eg e) :=
      funext fun s => hF.hFrameIdentity m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analyticAtGt_32 _ hy))
  · have e1 : (fun s => frameInProof.zeta m (y s)) = fun s => naturalInProof_46 + laurentSeries (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analyticAtGt_37 laurentSeries hy)
  · show frameInProof.zeta m (y 0) = x.1
    rw [hy0, hF.hFrameIdentity_2 m x hx]
  · filter_upwards [ht.eventually (xEmb _ hx'), logHeightLeFinrank] with s h1 h2
    exact h1 h2.1 h2.2

end

end UnlikelyIntersections.ModelPointCounting.HBoundVarsBindTheory
