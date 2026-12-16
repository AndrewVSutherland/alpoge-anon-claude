import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace SymMapSymSymMapData

def matrixVecMulLinear (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem integerEq (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    matrixVecMulLinear m hm v = v ᵥ* m := rfl

theorem integerEq_2 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (matrixVecMulLinear m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem injectiveIdentityIdentity_2 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    injectiveIdentity (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) = injectiveIdentity d := by
  funext V; simp [injectiveIdentity, Finset.sup_image, Function.comp_def, ExplicitConstantsFormCarrier.subMemSubmodule]

theorem imageIdentity_9 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    mvPolynomialPolynomial_3 (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) = mvPolynomialPolynomial_3 d := by
  funext V; simp [mvPolynomialPolynomial_3, Finset.sup_image, Function.comp_def, ExplicitConstantsFormCarrier.subMemSubmodule]

theorem imageIdentity_4 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    mvPolynomialSubring (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) = (mvPolynomialSubring d).image (· ᵥ* m) := by
  simp [mvPolynomialSubring, Finset.image_image, Function.comp_def, ExplicitConstantsFormCarrier.subMemSubmodule]

theorem imageIdentity_6 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    valuationLtIsAlgebraic (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) = (valuationLtIsAlgebraic d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [valuationLtIsAlgebraic, Finset.image_image, Function.comp_def, ExplicitConstantsFormCarrier.subMemSubmodule]

theorem tailGtIdentity_3 (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : tailGt b (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) = (· ᵥ* m) '' tailGt b d := by
  have hs : Submodule.span b.integer (mvPolynomialSubring (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (mvPolynomialSubring d : Set (Fin ρ → Ω))).map
        (((matrixVecMulLinear m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, imageIdentity_4, Finset.coe_image]; rfl
  ext v
  simp only [tailGt, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [ExplicitConstantsFormCarrier.subMemSubmodule, LinearEquiv.restrictScalars_symm_apply, integerEq_2, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [ExplicitConstantsFormCarrier.subMemSubmodule, integerEq_2, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem algebraMapIdentity_276 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.subMemSubmodule m).prodMemF V ᵥ* m.map (algebraMap Ω F) = E.prodMemF V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.subMemSubmodule m).prodMemF V = 0 := funext fun j => by simp [Ext.prodMemF, Ext.subMemSubmodule, hx]
    have h2 : E.prodMemF V = 0 := funext fun j => by simp [Ext.prodMemF, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.subMemSubmodule m).prodMemF V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.prodMemF, Ext.subMemSubmodule, hx]
    have h2 : E.prodMemF V = E.h := funext fun j => by simp [Ext.prodMemF, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem imageInProof_7 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (h : IntegralIdentityLogCondition (E.subMemSubmodule m) n d) : IntegralIdentityLogCondition E n (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, hspanImpl⟩, hsecImpl⟩ := h
  refine ⟨⟨⟨ExplicitConstantsFormCarrier.subMemSubmodule m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (mvPolynomialSubring d : Set (Fin ρ → Ω))) =
        ((matrixVecMulLinear m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (mvPolynomialSubring d : Set (Fin ρ → Ω))) := rfl
    rw [imageIdentity_4, Finset.coe_image, e, Submodule.span_image, hspanImpl, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := hsecImpl V hV
  refine ⟨by rw [injectiveIdentityIdentity_2]; exact h1, by rw [imageIdentity_9]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [injectiveIdentityIdentity_2]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.subMemSubmodule m).prodMemF V k) ≤ injectiveIdentity d V := h3 i hi
  have key : (ExplicitConstantsFormCarrier.subMemSubmodule m i).g.1 j - (ExplicitConstantsFormCarrier.subMemSubmodule m i).g.2 * E.prodMemF V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.subMemSubmodule m).prodMemF V k) * algebraMap Ω F (m k j) := by
    rw [← algebraMapIdentity_276 E m hm V]
    simp only [ExplicitConstantsFormCarrier.subMemSubmodule, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ injectiveIdentity d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = injectiveIdentity d V := mul_one _

theorem matrixZModIdentity_31 (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : submoduleAddSubmonoid F ρ) :
    matrixZMod κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = matrixZMod (m *ᵥ κ) g := by
  simp only [matrixZMod, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem algebraMapGt_30 (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (submoduleAddSubmonoid F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : DepTauCardDepData E P G V u x σ) :
    DepTauCardDepData ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : submoduleAddSubmonoid F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : submoduleAddSubmonoid F ρ →ₗ[F] submoduleAddSubmonoid F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : submoduleAddSubmonoid F ρ →ₗ[V] submoduleAddSubmonoid F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have hTuImpl : ∀ (u : F) (g : submoduleAddSubmonoid F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have hupImpl : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : submoduleAddSubmonoid F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, hTuImpl, hupImpl, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [hTuImpl, hupImpl]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem valuationBoundIffCoord (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (V : ValuationSubring F) (h : AtTopMeasureCondition t (E.subMemSubmodule m) b d V) :
    AtTopMeasureCondition t E b (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hsuImpl, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [injectiveIdentityIdentity_2]; exact hsuImpl, hxV, ?_, heq⟩
  rw [tailGtIdentity_3 b m hm, imageIdentity_4, imageIdentity_6]
  simp only [Finset.coe_image]
  exact algebraMapGt_30 m _ _ _ V u x σ hS

theorem imageInProof_11 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ))
    (V : ValuationSubring F) (h : MatrixZModSubmoduleCondition (E.subMemSubmodule m) d V) : MatrixZModSubmoduleCondition E (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) V := by
  rw [MatrixZModSubmoduleCondition, Finset.forall_mem_image]
  intro i hi
  have e : matrixZMod E.κ (ExplicitConstantsFormCarrier.subMemSubmodule m i).g = matrixZMod (E.subMemSubmodule m).κ i.g := matrixZModIdentity_31 E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨ExplicitConstantsFormCarrier.subMemSubmodule m i', Finset.mem_image_of_mem _ hi', ExplicitConstantsFormCarrier.subMemSubmodule m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem tailGtLeOne (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ tailGt b d, b ((E.subMemSubmodule m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ tailGt b (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [tailGtIdentity_3 b m hm]
  rintro _ ⟨v, hvImpl, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.subMemSubmodule m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v hvImpl

theorem detNeZero_13 (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem mulBoundInProof_5 (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    logLeNatAbs (b (x * c)) = logLeNatAbs (b x) + logLeNatAbs (b c) := by
  simp only [logLeNatAbs, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem imageInProof_3 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (z y : ℝ) (h : MatrixTailGtCondition (E.subMemSubmodule m) b d z y) :
    MatrixTailGtCondition E b (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := detNeZero_13 b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [tailGtIdentity_3 b m hm]
    rintro _ ⟨v, hvImpl, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v hvImpl)
  · rw [tailGtIdentity_3 b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.subMemSubmodule m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, mulBoundInProof_5 b h3 hm, mulBoundInProof_5 b hmm hm]
    linarith

theorem countImage_2 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (μ : PlaceImpl Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : CountImpl t (E.subMemSubmodule m) n b d μ 𝒱 z) : CountImpl t E n b (d.image (ExplicitConstantsFormCarrier.subMemSubmodule m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold PlaceValuationSubringCondition_2
    rw [injectiveIdentityIdentity_2, imageIdentity_9]
    exact h2
  · rw [imageIdentity_9]
    exact h3
  · rw [injectiveIdentityIdentity_2]
    exact h4

end SymMapSymSymMapData

open SymMapSymSymMapData in
theorem algebraMapVecMulLinear : ArithmeticCondition_104 := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, sinInProof_4, differentiableOnEqExp, hLogIdentity_20⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨imageInProof_7 E m hm n d hadm, fun V hV => valuationBoundIffCoord t E m hm b.1 d V (sinInProof_4 V hV),
    fun V hV => imageInProof_11 E m d V (differentiableOnEqExp V hV), tailGtLeOne t E m hm b.1 d hLogIdentity_20⟩,
    z, μ, 𝒱, imageInProof_3 E m hm b.1 d z y hP, countImage_2 t E m n b.1 d μ 𝒱 z hC⟩

end Arithmetic.Parshin.CanonicalClassInequality
