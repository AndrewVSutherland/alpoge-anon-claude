import P.ShafarevichVarieties.CompactComplexManifolds.Regular
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge.LieSubmoduleCondition
theorem iSqEval {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : NormedAddCommGroupInnerProductData S} {P₀ : NormedAddCommGroupInnerProductData S₀}
    (a : P.CommuteSubmoduleCompletionData) (a₀ : P₀.CommuteSubmoduleCompletionData) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.NEqCompletionData P₀ e e') (nlImpl : NormedAddCommGroupInnerProductData.CompletionCondition P₀.d (depInProof_6 e e' P.L - P₀.L))
    {v : S} (hvImpl : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := nlImpl
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨hvImpl, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.subInProof_13.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.subInProof_13.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.hEqInProof_9 (e v) u
  rw [← i.d, hvImpl, map_zero, NormedAddCommGroupInnerProductData.Q, inner_zero_left, zero_eq_neg, NormedAddCommGroupInnerProductData.Q] at s
  rw [← i.Q, hu, NormedAddCommGroupInnerProductData.Q, NormedAddCommGroupInnerProductData.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V}
theorem nz (H : MatrixConditionSubmonoidSingleData) (G : NormedAddCommGroupNormedSpaceCond n V) : ∃ k, G.q G.degreeEqMonomial ((G.L 1 ^ k) G.degreeEqMonomial) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.MvPolynomialIdealCondition n V G
  obtain ⟨sl, nlImpl, -⟩ := H.subgroupInProof_6 n V G 1 Matrix.PosDef.one
  have v0 : G.degreeEqMonomial ≠ 0 := fun e => by simpa [e] using G.topEqOne_2
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.degreeEqMonomial)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.degreeEqMonomial) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.degreeEqMonomial ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have psImpl : ∀ k, (G.L 1 ^ (k + 1)) G.degreeEqMonomial = G.L 1 ((G.L 1 ^ k) G.degreeEqMonomial) := fun k => by rw [pow_succ']; rfl
  have linearMapFstAdd := st (G.L 1) fun k => psImpl k ▸ m (k + 1)
  have spanToList := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.degreeEqMonomial) = (G.L 1 ^ k) (G.N G.degreeEqMonomial) := ContinuousLinearMap.ext_iff.1 (nlImpl.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.aevalEqPolynomial _ G.degreeEqMonomial ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.degreeEqMonomial)) - G.L 1 (G.h ((G.L 1 ^ k) G.degreeEqMonomial)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.degreeEqMonomial) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [psImpl, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (linearMapFstAdd _ (m k))) (linearMapFstAdd _ ih)
  have hContinuousLinearMap := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [NormedAddCommGroupNormedSpaceCond.Λ, NormedAddCommGroupNormedSpaceCond.a', NormedAddCommGroupNormedSpaceCond.lieLeNorm, G.hValueEqZero_10]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.degreeEqMonomial)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.degreeEqMonomial)) = G.h ((G.L 1 ^ k) G.degreeEqMonomial) :=
        ContinuousLinearMap.ext_iff.1 sl.hMulEqH _
      rw [psImpl, ← sub_eq_iff_comm.1 this]
      exact sub_mem (linearMapFstAdd _ ih) (sh _ (m k))
  have hTMembership : ∀ j, (G.T 1 ^ j) G.degreeEqMonomial ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (spanToList _ ih) (W.smul_mem _ (sub_mem (linearMapFstAdd _ ih) (hContinuousLinearMap _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.degreeEqMonomial ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (hTMembership j)
  have sσ : G.σ 1 G.degreeEqMonomial ∈ W := by
    rw [NormedAddCommGroupNormedSpaceCond.σ, mvPolynomialPolynomial_3, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.degreeEqMonomial (G.σ 1 G.degreeEqMonomial) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.degreeEqMonomial).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.AddValuationCondition n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem mvPolynomialEqAeval (H : MatrixConditionSubmonoidSingleData) {g : FlipCondition n} (hg : g.PosDef) (k : ℕ) : G.q G.degreeEqMonomial ((G.L g ^ k) G.degreeEqMonomial) / g.det = G.q G.degreeEqMonomial ((G.L 1 ^ k) G.degreeEqMonomial) := by
  obtain ⟨-, -, A, -, submoduleSubfield_3, -, -, -, dA, rfl⟩ := (H.EvalEvalCondition n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.subgroupInProof_6 n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A submoduleSubfield_3 dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.degreeEqMonomial) = (G.L (pull A 1) ^ k) (G.Γ A G.degreeEqMonomial) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.degreeEqMonomial ((G.L 1 ^ k) G.degreeEqMonomial)
  rw [e, G.hEqInProof_13] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem mvPolynomialIdentity (H : MvPolynomialEvalCondition_2) {Z : submonoidInProof_2 n} (K : ModelInProof G Z) : ∃ v : K.S, (K.ι v = fun _ => G.degreeEqMonomial) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.degreeEqMonomial ((G.L 1 ^ k) G.degreeEqMonomial) := by
  have r : ∀ c : EtaleCoordinates n Z.M, G.rep (fun _ => G.degreeEqMonomial) c = fun _ => G.degreeEqMonomial := fun c => funext fun y => G.hEqInProof_13 _
  obtain ⟨v, hvImpl⟩ := (K.range fun _ => G.degreeEqMonomial).2 fun x => ⟨_, Z.differentiableAtGtTop x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨oneMemPow, -, -, -, -, -, -, powBoundInProof, -⟩ := H.repCondition n V G Z K
  have reprInProof : K.SubmoduleCondition_5 K.P.L fun x => G.L (Z.g x) := oneMemPow _ ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, hvImpl, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [hvImpl, NormedAddCommGroupNormedSpaceCond.matrixInProof_35, r, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, primrecGtEncode, isPullbackSpec]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.degreeEqMonomial := fun x => by
      induction k with
      | zero => exact congrFun hvImpl x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, reprInProof, ih, ContinuousLinearMap.mul_apply]
    simp only [powBoundInProof, a, hvImpl, mvPolynomialEqAeval H.toMatrixConditionSubmonoidSingleData (Z.pos _), integral_const]
theorem rangeEqIdeal (H : BinaryPolynomialSourceConditionSub) {Z₀ Z : submonoidInProof_2 n} (K₀ : ModelInProof G Z₀) (K : ModelInProof G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : ChartAtSubmonoidCondition Φ) (c : ArithmeticAbelianHeightsCondition_10 Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.BinaryPolynomialImpl n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', heImpl, -⟩ := H.BinaryPolynomialImpl n V G Z₀ K₀ Z K Φ.symm ((H.colIdentityMemValuationSubring n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := mvPolynomialIdentity H.toMvPolynomialEvalCondition_2 K
  obtain ⟨v₀, w1Impl, -, submoduleExpSym⟩ := mvPolynomialIdentity H.toMvPolynomialEvalCondition_2 K₀
  obtain ⟨k, hk⟩ := nz H.toMvPolynomialEvalCondition_2.toMatrixConditionSubmonoidSingleData G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.differentiableAtGtTop (Φ x))).1 v (pNeNatDegree_2 Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, w1Impl, NormedAddCommGroupNormedSpaceCond.rep, G.hEqInProof_13, G.hEqInProof_13])
  have := iSqEval ((H.IdealMvPolynomialCondition_5 n V G Z).2 K).1.1 ((H.IdealMvPolynomialCondition_5 n V G Z₀).2 K₀).1.1 (H.subIff n V G Z K Z₀ K₀ Φ d e e' he heImpl).1
    (H.ModelSpecCondition n V G Z K Z₀ K₀ Φ d e e' he heImpl c) v2 k
  rw [ev, v3, submoduleExpSym] at this
  exact (smul_left_injective ℝ hk this).symm
end ProjectiveVarieties.Hodge.LieSubmoduleCondition
