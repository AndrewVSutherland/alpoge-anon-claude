import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.EmbZeta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.GL.HBoundVarsBindTheory_2

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

theorem sumIdentity_715 {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem logLePow {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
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

theorem mvPolynomialIdentity_621 {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem mvPolynomialLeTotalDegree_7 {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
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

theorem mvPolynomialInclusion_3 {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v hvImpl
  have h1 := MvPolynomial.vars_mul _ _ hvImpl
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem mvPolynomialLeOne_64 {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

section frame

variable {D : CardSubMembershipCondition} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : SequenceOfBlowups_2 D.n 0} {g : ZetaCarrier_2 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ} {frameInProof : ModelEmbZetaZetaData D}

theorem frameIff {S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ} {m : ℕ} {x : X D.n 0} :
    x ∈ frameInProof.pull S S' m ↔ x ∈ S m ∧ frameInProof.emb m x ∈ S' m := by
  unfold ModelEmbZetaZetaData.pull
  exact Finset.mem_filter

theorem frameIff_3 {m : ℕ} {y : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ} : y ∈ frameInProof.toRingHomInProof S m ↔ ∃ x ∈ S m, frameInProof.emb m x = y := by
  unfold ModelEmbZetaZetaData.toRingHomInProof
  exact Finset.mem_image

theorem frameEqCard_3 (hF : frameInProof.Spec T N S g Λ Pm) (m : ℕ) : (frameInProof.toRingHomInProof S m).card = (S m).card := by
  classical
  unfold ModelEmbZetaZetaData.toRingHomInProof
  convert Finset.card_image_of_injOn (hF.inj m)

theorem cardLeFrame_2 {S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ} (hS' : ArgCondition_2 S' (frameInProof.toRingHomInProof S)) (m : ℕ) :
    (S' m).card ≤ (frameInProof.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((frameInProof.pull S S' m).image (frameInProof.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := frameIff_3.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (frameIff.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem toCEqFrame (hF : frameInProof.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (e : ContinuousDifferentiableCondition D.n) :
    toCInProof (g m x) e = (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (frameInProof.emb m x).1 (frameInProof.eg e) := by
  unfold toCInProof
  rw [← hF.hFrameEqToC m x hx]
  exact hF.hFrameIdentity m _ e

theorem frameIdentity_16 (hF : frameInProof.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (i : Fin frameInProof.ℓ) :
    (frameInProof.emb m x).2 i = ∑ j, ((frameInProof.submoduleInProof_31 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.derivativeEqCoeff m (frameInProof.emb m x), hF.hFrameIdentity_2 m x hx]

theorem filterMembership_8 {n : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 n 0} {μ : Fin n → ℚ} :
    μ ∈ Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem frameHS_2 : UnlikelyIntersections.GL.ModelSequenceOfBlowupsCondition_6 := by
  intro D T N S g Λ Pm frameInProof hT hF
  refine ⟨fun hB => ?_, fun k finiteIndexInProof_26 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (frameIff.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [frameEqCard_3 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := frameIff_3.mp hy
    intro i
    refine ⟨g m x (finiteIndexInProof_26 i).1 (finiteIndexInProof_26 i).2.1 (finiteIndexInProof_26 i).2.2 - frameInProof.g0Impl m (finiteIndexInProof_26 i), ?_⟩
    have h1 := toCEqFrame hF hx (finiteIndexInProof_26 i)
    have h2 : toCInProof (g m x) (finiteIndexInProof_26 i) = ((g m x (finiteIndexInProof_26 i).1 (finiteIndexInProof_26 i).2.1 (finiteIndexInProof_26 i).2.2 : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast cardLeFrame_2 hS' m

theorem frameHS_5 : UnlikelyIntersections.GL.ModelSequenceOfBlowupsCondition_5 := by
  intro D T N S g Λ Pm frameInProof hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • frameInProof.submoduleInProof_31 i, hF.hFrameNotMem κ hκ, ?_⟩
  rw [filterMembership_8]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hAevalIdentity_35⟩ := frameIff.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (frameInProof.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • frameInProof.submoduleInProof_31 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [frameIdentity_16 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hAevalIdentity_35
  rw [e1, sumIdentity_715] at h3
  exact h3.trans (logLePow (hT.2 m) hη)

theorem frameHS_6 : UnlikelyIntersections.GL.ModelSequenceOfBlowupsCondition_7 := by
  intro D T N S g Λ Pm frameInProof hT hF hl1Impl hl S' hS' frameHS_7
  set i0 : Fin frameInProof.ℓ := ⟨0, hl⟩ with hi0Impl
  have hNeInProof : (Pi.single i0 (1 : ℚ) : Fin frameInProof.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin frameInProof.ℓ → ℚ) i • frameInProof.submoduleInProof_31 i) = frameInProof.submoduleInProof_31 i0 := by
    simp [Pi.single_apply]
  have hvImpl := hF.hFrameNotMem _ hNeInProof
  rw [hs] at hvImpl
  refine ⟨frameInProof.submoduleInProof_31 i0, hvImpl, ?_⟩
  obtain ⟨C0, hC0Impl⟩ := hF.h_bound hl1Impl
  rw [filterMembership_8]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [hC0Impl, hF.hFrameIdentity_3, frameHS_7 C0] with m hb hc hclImpl
  obtain ⟨t0, ht0Impl⟩ := hclImpl
  rcases (S' m).eq_empty_or_nonempty with he | ⟨hTranscendentalIdentity, hValueNonneg_37⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [frameIff, he] at hx
  refine ⟨(hTranscendentalIdentity.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := frameIff.mp hx
  have e0 : ∑ j, ((frameInProof.submoduleInProof_31 i0 j : ℚ) : ℝ) * (x.1 j).im = ((frameInProof.emb m x).2 i0).im := by
    rw [frameIdentity_16 hF hxS, sumIdentity_715]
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

theorem frameHS : UnlikelyIntersections.GL.ModelSequenceOfBlowupsCondition_3 := by
  intro D T N S g Λ Pm frameInProof hT hF k finiteIndexInProof_26 hJImpl S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hG0Impl, differentiableAtInProof_33, mvPolynomialEval_42⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ := fun i =>
    (MvPolynomial.X (finiteIndexInProof_26 i) - MvPolynomial.C ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : ContinuousDifferentiableCondition D.n → ℂ) (i : Fin k),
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
    rw [mvPolynomialIdentity_621, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hJImpl.extend_apply, hcan]
  · intro v hvImpl
    have h1 := MvPolynomial.vars_bind₁ σ G hvImpl
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvPolynomialInclusion_3 (finiteIndexInProof_26 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvPolynomialLeTotalDegree_7 σ (fun i => mvPolynomialLeOne_64 _ _ _) G).trans differentiableAtInProof_33
  · intro x hx
    obtain ⟨hxS, hAevalIdentity_35⟩ := frameIff.mp hx
    rw [mvPolynomialIdentity_621, ← mvPolynomialEval_42 _ hAevalIdentity_35]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, toCEqFrame hF hxS, hcan]

end

end UnlikelyIntersections.GL.HBoundVarsBindTheory_2
