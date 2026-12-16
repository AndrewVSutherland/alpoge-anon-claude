import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition

namespace FromRowsApplyInlFromRowsApplyInrTheory
variable {g : ℕ}

lemma isUnitDetEq_4 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def symplecticGroupMemIff (γ : submoduleAddSubmonoid g) : submoduleAddSubmonoid g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma castInProof_51 (A : matrixSymplecticGroup g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma denIdentity_2 (A : matrixSymplecticGroup g ℤ) (τ : Pt g) : den (-A) τ = -den A τ := by
  unfold den; rw [castInProof_51]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma arithmeticActionIdentity_11 (A : matrixSymplecticGroup g ℤ) (τ : Pt g) : arithmeticActionImpl (-A) τ = arithmeticActionImpl A τ := by
  unfold arithmeticActionImpl; rw [denIdentity_2, isUnitDetEq_4, castInProof_51]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma coreCondition {N d : ℕ} {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) (hd : d ∣ N) : CoreCondition d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : matrixSymplecticGroup g ℤ) (hA : CoreCondition (2 * M ^ 2) A 1) (c : toLexInProof g M) :
    ∃ k : nonUnitalSubalgebra g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have hM0Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : matrixSymplecticGroup g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : matrixSymplecticGroup g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : matrixSymplecticGroup g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end FromRowsApplyInlFromRowsApplyInrTheory

open FromRowsApplyInlFromRowsApplyInrTheory in
theorem intermediateFieldDistinct (extInProof_44 : IntermediateFieldAnalyticAtCondition) (extInProof_34 : IntermediateFieldInrSubmodule) (extInProof_48 : CoreConditionIntermediateField) {g M : ℕ} (hM : 0 < M) (hMBound_9 : 2 ∣ M)
    (γ : submoduleAddSubmonoid g) (hγ : CoreCondition (2 * M ^ 2) γ.1 1) (v : submoduleInProof_9 g) (hvImpl : v ∈ submoduleInProof_11 g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : toLexInProof g M,
      intermediateFieldInProof_2 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * intermediateFieldInProof_2 (sym (submoduleInProof_13 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ inrSubmodule (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • inrSubmodule (sym (submoduleInProof_13 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := hMBound_9; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := extInProof_48 g γ (coreCondition hγ h4) v hvImpl
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := extInProof_34 g M (sym (submoduleInProof_13 γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : castMatrix ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace FromRowsApplyInlFromRowsApplyInrTheory
variable {g : ℕ}

lemma detNeZero_39 {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, hspImpl, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at hspImpl
  let b := Module.Basis.mk hli hspImpl.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 linearIndependentInProof_54
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma submoduleSpanInProof_42 {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, rEqZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply rEqZero
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma subIdentity_330 (τ : Pt g) (hτ : τ ∈ pNeEval g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have ecInProof_3 : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have hreImpl : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have himImpl : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, hreImpl, ofReal_re]; ring
  · rw [sub_im, himImpl, ecInProof_3, ofReal_im]; simp

lemma matrixEqElim_2 {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma intermediateFieldIdentity_9 (τ : Pt g) (z : idealMvPowerSeries_2 g → ℝ) : intermediateFieldInProof_9 τ z = intermediateFieldInProof_2 τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold intermediateFieldInProof_9 intermediateFieldInProof_2 endInProof_6
  dsimp only
  congr 1; funext n
  congr 1
  have hu : (fun j => ((n j : ℤ) : ℂ) + -((z (.inr j) : ℝ) : ℂ)) = fun j => ((n j : ℤ) : ℂ) - ((z (.inr j) : ℝ) : ℂ) := by
    funext j; ring
  rw [hu]
  have h2 : (fun j => -((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ)) =
      -((fun j => ((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ))) := by
    simp [dotProduct]
  rw [h2]; ring

end FromRowsApplyInlFromRowsApplyInrTheory

namespace FromRowsApplyInlFromRowsApplyInrTheory
variable {g : ℕ}

lemma hasDerivAtGtSym_2 (extInProof_44 : IntermediateFieldAnalyticAtCondition) (M : ℕ) (v : submoduleInProof_9 g) (hvImpl : v ∈ submoduleInProof_11 g) (c : toLexInProof g M) (η : idealMvPowerSeries_2 g → ℝ) :
    HasDerivAt (fun t : ℝ => ringHomBound M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : Pt g) *ᵥ inrSubmodule (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set ofRealMulVec : idealMvPowerSeries_2 g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set pointSubmodule : nonUnitalSubalgebra g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set castAddEqZero : nonUnitalSubalgebra g → ℂ := fun i => ((η i : ℝ) : ℂ) with hPowerSeriesIdentity_3
  set a : ℝ := ofRealMulVec ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := extInProof_44 g
  obtain ⟨hA, -, hD, -⟩ := hv' v hvImpl pointSubmodule
  have hd : DifferentiableAt ℂ (intermediateFieldInProof_2 τ) pointSubmodule :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => intermediateFieldInProof_2 τ y) pointSubmodule).differentiableAt
  have hInjBound : HasDerivAt (fun t : ℝ => pointSubmodule + t • castAddEqZero) castAddEqZero 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const castAddEqZero).const_add pointSubmodule
  have intermediateFieldAdjoin_53 : HasDerivAt (fun t : ℝ => intermediateFieldInProof_2 τ (pointSubmodule + t • castAddEqZero)) (fderiv ℂ (intermediateFieldInProof_2 τ) pointSubmodule castAddEqZero) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hInjBound (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul intermediateFieldAdjoin_53
  have hfunImpl : (fun t : ℝ => ringHomBound M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * intermediateFieldInProof_2 τ (pointSubmodule + t • castAddEqZero) := by
    funext t
    simp only [ringHomBound, valuationStrictBound_2, intermediateFieldIdentity_9]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, hPowerSeriesIdentity_3]
  rw [hfunImpl]
  convert H using 1
  rw [hD]
  have hB : castAddEqZero ⬝ᵥ J (Fin g) ℂ *ᵥ pointSubmodule = -(a : ℂ) := by
    rw [ha, matrixEqElim_2, matrixEqElim_2]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hPowerSeriesIdentity_3, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma centerInvariant (τ : Pt g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : Pt g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : Pt g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, matrixEqElim_2]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma symNeZero_2 (extInProof_26 : IdealMvPolynomialCondition_3) (extInProof_44 : IntermediateFieldAnalyticAtCondition) {M : ℕ} (hM : 0 < M) (hMBound_9 : 2 ∣ M) (v : submoduleInProof_9 g) (hvImpl : v ∈ submoduleInProof_11 g) :
    ∃ y : Fin g → toLexInProof g M, (of fun j a => inrSubmodule (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases submoduleSpanInProof_42 (fun c : toLexInProof g M => inrSubmodule (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact detNeZero_39 _ h
  · exfalso
    have hτ : sym v ∈ pNeEval g := hvImpl
    obtain ⟨η₁, η₂, hη⟩ := subIdentity_330 (sym v) hτ ξ
    have hAevalIffEval : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (extInProof_26 g M hM hMBound_9 (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := hasDerivAtGtSym_2 extInProof_44 M v hvImpl c (Sum.elim η₁ η₂)
      rw [centerInvariant (sym v) hτ.1, hAevalIffEval, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end FromRowsApplyInlFromRowsApplyInrTheory

theorem spanBoundIntermediateField : SubmoduleAddCasesCondition := by
  intro extInProof_26 extInProof_44 extInProof_34 extInProof_48 g M hM hMBound_9
  refine ⟨fun v hvImpl => FromRowsApplyInlFromRowsApplyInrTheory.symNeZero_2 extInProof_26 extInProof_44 hM hMBound_9 v hvImpl, ?_⟩
  intro γ ε hε hγ v hvImpl c₀ c
  have hDifferentiableOnEqBy : ∀ τ : Pt g, spanBound M τ c₀ = intermediateFieldInProof_2 τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold spanBound; rw [(extInProof_44 g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : CoreCondition (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := intermediateFieldDistinct extInProof_44 extInProof_34 extInProof_48 hM hMBound_9 γ hγ' v hvImpl
    rw [hDifferentiableOnEqBy, hDifferentiableOnEqBy, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : CoreCondition (2 * M ^ 2) (FromRowsApplyInlFromRowsApplyInrTheory.symplecticGroupMemIff γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((FromRowsApplyInlFromRowsApplyInrTheory.symplecticGroupMemIff γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [FromRowsApplyInlFromRowsApplyInrTheory.symplecticGroupMemIff, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := intermediateFieldDistinct extInProof_44 extInProof_34 extInProof_48 hM hMBound_9 (FromRowsApplyInlFromRowsApplyInrTheory.symplecticGroupMemIff γ) hγ' v hvImpl
    have hact : submoduleInProof_13 (FromRowsApplyInlFromRowsApplyInrTheory.symplecticGroupMemIff γ) v = submoduleInProof_13 γ v := by
      unfold submoduleInProof_13; show isTranscendenceBasisEqTrdeg (arithmeticActionImpl (-γ.1) (sym v)) = isTranscendenceBasisEqTrdeg (arithmeticActionImpl γ.1 (sym v)); rw [FromRowsApplyInlFromRowsApplyInrTheory.arithmeticActionIdentity_11]
    have hden : den (FromRowsApplyInlFromRowsApplyInrTheory.symplecticGroupMemIff γ).1 (sym v) = -den γ.1 (sym v) := FromRowsApplyInlFromRowsApplyInrTheory.denIdentity_2 γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ inrSubmodule (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • inrSubmodule (sym (submoduleInProof_13 γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [hDifferentiableOnEqBy, hDifferentiableOnEqBy, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end OptimalSubvarieties.UniformizingMaps
