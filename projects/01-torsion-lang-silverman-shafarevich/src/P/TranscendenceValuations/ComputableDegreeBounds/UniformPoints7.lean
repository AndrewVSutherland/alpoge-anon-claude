import P.TranscendenceValuations.ComputableDegreeBounds.ScalarColumnImage
import P.TranscendenceValuations.ComputableDegreeBounds.FinSuccEquivMemRestrictTotalDegree
set_option autoImplicit false

open MvPolynomial Set

namespace UniformPoints.InvZeroIsEmptyIffIsAlgebraicTheory
open UniformPoints.AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory (MvPolynomialTotalDegreeCondition_33)
theorem supportEqAlgebraMap {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : MvPolynomialTotalDegreeCondition_33 C x t) : MvPolynomialTotalDegreeCondition_33 C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open UniformBounds UniformBoundedness.ReductionModP.J IntermediateField in
theorem uniformPoints_86 (rel : UniformPoints.MvPolynomialCardCondition) (uniformPoints_12 : UniformPoints.LinearIndependentMatrixCondition) (uniformPoints_33 : UniformPoints.IsAlgClosedUniformBoundsCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (wd : SmoothHypersurfaces.EffectiveFormImpl.MvPolynomialTotalDegreeCondition_9) (normIff : UniformPoints.AdjoinRangeCondition_9) : UniformPoints.IntermediateFieldCondition_6 := by
  obtain ⟨c₀, h₀, normIff⟩ := normIff
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, uniformPoints_12⟩ := uniformPoints_12
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.aevalIdentity_5 h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, normIff⟩ := normIff σ
  beta_reduce
  generalize c₀ σ = τ at le normIff ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.valuationStrictBound_2 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen hEvalEqBy subMembership ne submoduleInProof_24
  obtain ⟨w, top, H⟩ := normIff k L W N hN X ξ cut gen hEvalEqBy subMembership ne
  obtain ⟨j₀⟩ := ne
  have sumLeMul : ¬ Algebra.IsAlgebraic k W := fun _ => submoduleInProof_24 (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, tendstoGtAtTop_2, du, m0, hm, g0Impl, tendstoGtAtTop, r1⟩ := subMembership
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule ξ hEvalEqBy
    simpa using ((tendstoGtAtTop_2.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : IntermediateFieldCharZeroCondition k W := IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top
  obtain ⟨Y, hY⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule w top
  obtain ⟨hn, s, ty⟩ := AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.comapDistinct hY tendstoGtAtTop_2
  obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero k W fg (Fin n) _ ty).1
  obtain ⟨J0Impl, hJImpl⟩ := (vEqZero k W fg (Fin n) z tendstoGtAtTop_2).2 _ D isHomogeneousIdentity
  replace hJImpl := hJImpl D₀ ⟨fg, tendstoGtAtTop_2, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have valuationLtOne : ∀ o : Option (Fin n), TwoFamGenSymData D m (fun _ => 1) (o.elim g (fun i => g * z i) * evalInProof D z ^ m) := fun o =>
    AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.differentiableAtEqToP (by cases o; exacts [tendstoGtAtTop, r1 _]) hJImpl
  have pairIdentity := mul_ne_zero g0Impl (pow_ne_zero m J0Impl)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * evalInProof D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have pderivGt := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have b0Impl : aeval ξ b ≠ 0 := fun e => submoduleInProof_24 (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have submoduleInProof_2 : ∀ θ ∈ aevalIdentity_2 k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ hMvPolynomialIsHomogeneous => by
    have sp : ∀ x ∈ aevalIdentity_2 k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, A0Impl, dA, eA⟩ := pderivGt (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ hMvPolynomialIsHomogeneous) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.mvPolynomialEqZero j ty _)
    exact ⟨A, A0Impl, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := uniformPoints_12 (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D isHomogeneousIdentity w (range_comp_subset_range _ _) top fun θ hMvPolynomialIsHomogeneous =>
    let ⟨_, A0Impl, dA, eA⟩ := submoduleInProof_2 θ hMvPolynomialIsHomogeneous
    AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.opt _ _ A0Impl (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.elimDistinct (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb b0Impl w hw s ty.1
    (fun l => (submoduleInProof_2 _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * evalInProof D z ^ m) d0 fun o => (AdjoinEqBotIffEqBotOfIsAlgClosedOfTheory.mNePolynomial w _ _ (hd _ fun O comapInProof => by
      rcases o with _ | o
      · have := (uniformBounds_2 k W fg (Fin n) _ D isHomogeneousIdentity O comapInProof).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (logHeightBound_2 (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (oneBound_2 _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (valuationLtOne o O comapInProof).mono (one_le_pow_of_one_le' (oneBound_2 _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have subIffIdeal : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, MvPolynomialTotalDegreeCondition_33 C y t → SmoothHypersurfaces.EffectiveFormImpl.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => subIffIdeal (v l), e⟩ : SmoothHypersurfaces.EffectiveFormImpl.AlgImpl _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, subIffIdeal v, subIffIdeal v'⟩ : SmoothHypersurfaces.EffectiveFormImpl.ValCondition _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => sumLeMul (tendstoGtAtTop_2.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 pairIdentity,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, subIffIdeal (supportEqAlgebraMap he hx v), subIffIdeal (supportEqAlgebraMap he hx v')⟩⟩,
    fun o p => uniformPoints_33 k W fg (Fin n) _ D isHomogeneousIdentity m _ p (valuationLtOne o)⟩
  convert tendstoGtAtTop_2.1 using 2 with i
  exact (div_eq_iff pairIdentity).2 (show g * z i * evalInProof D z ^ m = _ by ring)
end UniformPoints.InvZeroIsEmptyIffIsAlgebraicTheory
