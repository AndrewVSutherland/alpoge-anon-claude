import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.ComplexTori.AIdentity
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.DifferentiableFstDifferentiableSndTheory
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module

def matrixInProof_26 {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem matrixIdentity_1210 (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : matrixInProof_26 (c • x) (d • y) = (c * d) • matrixInProof_26 x y := by
  funext p
  simp only [matrixInProof_26, Pi.smul_apply, smul_eq_mul]
  ring

theorem matrixIdentity_1298 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : matrixInProof_26 (c • x) y = c • matrixInProof_26 x y := by
  funext p
  simp only [matrixInProof_26, Pi.smul_apply, smul_eq_mul]
  ring

theorem matrixIdentity_1025 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : matrixInProof_26 x (c • y) = c • matrixInProof_26 x y := by
  funext p
  simp only [matrixInProof_26, Pi.smul_apply, smul_eq_mul]
  ring

theorem matrixNeZero_7 {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixInProof_26 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem valueNeZero_95 {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : evalEqSum x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem matrixIdentity_1122 (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : matrixInProof_26 (e ∘ a) (e ∘ b) = e ∘ evalEqSum a b := by
  funext p
  simp only [matrixInProof_26, evalEqSum, Function.comp_apply, map_mul]

theorem differentiableGtMatrix_2 [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => matrixInProof_26 (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem expIdentity_101 (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem hfaImpl (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : relIndexIdentity H (z + w) l = relIndexIdentity H z l + relIndexIdentity H w l := by
  simp only [relIndexIdentity, Matrix.mulVec_add, dotProduct_add]

theorem hfsImpl (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : relIndexIdentity H (z - w) l = relIndexIdentity H z l - relIndexIdentity H w l := by
  simp only [relIndexIdentity, Matrix.mulVec_sub, dotProduct_sub]

theorem hfnImpl (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : relIndexIdentity H (-z) l = -relIndexIdentity H z l := by
  simp only [relIndexIdentity, Matrix.mulVec_neg, dotProduct_neg]

theorem starNegNegDotProductEq (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : relIndexIdentity H z (-l) = -relIndexIdentity H z l := by
  simp only [relIndexIdentity, star_neg, neg_dotProduct]

theorem isHomogeneousEqEval_2 {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => matrixInProof_26 (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => matrixInProof_26 (X p.1) (X p.2) :=
    differentiableGtMatrix_2 (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, ThetaCharacteristics.K.analyticOnNhdInProof isOpen_univ hd.differentiableOn,
    fun p _ => matrixNeZero_7 (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.existsValuationSubringAlgebraMap
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show matrixInProof_26 (X p.1) (X p.2) = (c * d) • matrixInProof_26 (X z) (X w)
    rw [e1, e2, matrixIdentity_1210]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have a4Impl := a3.unique (a1.mul a2)
      have ackBound_2 : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => matrixInProof_26 (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun a4Impl t
      rw [← ackBound_2, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.imm p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.imm p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem matrixIdentity_580 (h : AddSubgroupMatrixWIdentityData Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    matrixInProof_26 (ϑ (z + l + w)) (ϑ (z + l - w)) = c • matrixInProof_26 (ϑ (z + w)) (ϑ (z - w)) ∧ matrixInProof_26 (ϑ (z + l)) (ϑ (z + l)) = c • matrixInProof_26 (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.mapsToIdentity l hl
  refine ⟨_, ?_, by rw [e, matrixIdentity_1210]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, matrixIdentity_1210]
  congr 1
  refine expIdentity_101 _ _ _ _ _ _ ?_
  rw [hfaImpl, hfsImpl]
  ring

theorem matrixIdentity_160 (h : AddSubgroupMatrixWIdentityData Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    matrixInProof_26 (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • matrixInProof_26 (ϑ (z + w)) (ϑ (z - w)) ∧
      matrixInProof_26 (ϑ (w + l)) (ϑ (-(w + l))) = c • matrixInProof_26 (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.mapsToIdentity l hl
  obtain ⟨χ', -, e'⟩ := h.mapsToIdentity (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', matrixIdentity_1210]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', matrixIdentity_1210]
  congr 1
  refine expIdentity_101 _ _ _ _ _ _ ?_
  simp only [hfaImpl, hfsImpl, hfnImpl, starNegNegDotProductEq]
  ring

theorem matrixIdentity_1092 (h : AddSubgroupMatrixWIdentityData Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    matrixInProof_26 (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • matrixInProof_26 (ϑ (z + w)) (ϑ (z - w)) ∧
      matrixInProof_26 (matrixInProof_26 (ϑ (z + l)) (ϑ (z + l))) (matrixInProof_26 (ϑ (w + m)) (ϑ (-(w + m)))) = c • matrixInProof_26 (matrixInProof_26 (ϑ z) (ϑ z)) (matrixInProof_26 (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := matrixIdentity_580 h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := matrixIdentity_160 h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, matrixIdentity_1210]⟩

end CanonicalHeights.P.DifferentiableFstDifferentiableSndTheory

open CanonicalHeights.P.DifferentiableFstDifferentiableSndTheory in
theorem CanonicalHeights.P.canonicalHeights_18 (hk : CanonicalHeights.YPairCondition) (fderivGt : CanonicalHeights.SubringMonomialIsOfFinAdCondition) (cmp : CanonicalHeights.IntermediateFieldGeneralType) : CanonicalHeights.SubringMonomialCondition := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, hNeInProof, hvImpl⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.continuousLinearMapProj
  obtain ⟨r, hr⟩ := ComplexTori.T.existsMetricClosedBall hb.weierstrassPIdentity
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => matrixInProof_26 (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => matrixInProof_26 (matrixInProof_26 (ϑ p.1) (ϑ p.1)) (matrixInProof_26 (ϑ p.2) (ϑ (-p.2))))
    (fun p => matrixInProof_26 (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (differentiableGtMatrix_2 (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (differentiableGtMatrix_2 (differentiableGtMatrix_2 (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (differentiableGtMatrix_2 (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨matrixNeZero_7 (hNeInProof _) (hNeInProof _), matrixNeZero_7 (matrixNeZero_7 (hNeInProof _) (hNeInProof _)) (matrixNeZero_7 (hNeInProof _) (hNeInProof _))⟩) (isHomogeneousEqEval_2 hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := matrixIdentity_1092 hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show matrixInProof_26 (X z) (X w) = (c1 * c2) • matrixInProof_26 (X (z + l)) (X (w + m))
      rw [← matrixIdentity_1210, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.gEqInl a
    obtain ⟨c, hc⟩ := hvImpl z a hz
    refine hNeInProof z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(CanonicalHeights.ht ∘ y) (a + b) + (CanonicalHeights.ht ∘ y) (a - b) - 2 * (CanonicalHeights.ht ∘ y) a - (CanonicalHeights.ht ∘ y) b -
      (CanonicalHeights.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.gEqInl a
    obtain ⟨w, hw⟩ := hb.gEqInl b
    obtain ⟨c1, e1⟩ := hvImpl (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := hvImpl (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨c3Impl, e3Impl⟩ := hvImpl z a hz
    obtain ⟨ofNatCond, e4⟩ := hvImpl w b hw
    obtain ⟨ofNatCond_2, e5⟩ := hvImpl (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (CanonicalHeights.evalEqSum (y (a + b)) (y (a - b))) (CanonicalHeights.evalEqSum (CanonicalHeights.evalEqSum (y a) (y a)) (CanonicalHeights.evalEqSum (y b) (y (-b))))
      (c1 * c2) (c3Impl * c3Impl * (ofNatCond * ofNatCond_2)) (by
        show matrixInProof_26 (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, matrixIdentity_1210, matrixIdentity_1122]) (by
        show matrixInProof_26 (matrixInProof_26 (ϑ z) (ϑ z)) (matrixInProof_26 (ϑ w) (ϑ (-w))) = _
        rw [e3Impl, e4, e5, matrixIdentity_1210, matrixIdentity_1210, matrixIdentity_1210, matrixIdentity_1122, matrixIdentity_1122, matrixIdentity_1122])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (valueNeZero_95 (hy _) (hy _)) (valueNeZero_95 (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := fderivGt G (CanonicalHeights.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
