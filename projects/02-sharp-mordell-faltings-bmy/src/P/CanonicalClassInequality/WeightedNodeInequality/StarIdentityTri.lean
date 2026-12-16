import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.StarIdentityTri2

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem lastIdentity (o : CramerGeneratesSolutionsGlobalData) (hN : MatrixConditionMatrixCondition_5) : SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases => ∀ B z G' D',
    FinEffectiveFormFinsuppBundleData L t x B → LamLowDepData L t B (D' + MatrixPderivGtNotAndCases) IsOpenIsConnectedCondition MatrixPderivGtNotAndCases z → EffectiveFormCondition L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    CastSuccLastCondition ε e → BoundCondition L Ω G e M → B IsOpenIsConnectedCondition (M (.last _) - D) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition ∧
      B (ringHomBound K t) (M (.last _) - D) = B (ringHomBound K t) IsOpenIsConnectedCondition ∧ (∀ i : Fin (r + 1),
        B IsOpenIsConnectedCondition (M i.castSucc - D) = polynomialIdentity_2 (Ω := Ω) ν ε i * B (ringHomBound K t) IsOpenIsConnectedCondition ∧ B (ringHomBound K t) (M i.castSucc - D) = 0) ∧
      ∀ a, CharZeroIntermediateFieldCondition ν P a ε → (∀ b : FieldPointAbsoluteValueStrictData L t, b.1 a = 1 → ∀ V, ValuationConditionConjCondition b.1 V → GeneralPositionImpl MatrixPderivGtNotAndCases V 1) →
        B IsOpenIsConnectedCondition IsOpenIsConnectedCondition - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, prodEqZero, existsCastSubmatrix, hT, hB, hG⟩ : SchemeBranchSmoothCurveIntegralData ∧ UnderRingsCentreRedData ∧ CharZeroIsHomogeneousCondition_2 ∧ SubmoduleConditionMatrixCondition_3 ∧ GeneralPositionAlgebraMapCondition ∧ SubmoduleConditionBoundCondition :=
    ⟨o.k, o.prodEqZero, o.gen, o.triImpl, o.parInProof_14, o.parInProof_10⟩
  have := hK.closed
  have aevalEqZero := k.meanInProof hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.spanRange_3 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h ε e m M he hm hM
  have hf : EffectiveFormCondition L Ω B (ringHomBound K t) := by
    rw [ringHomBound, idealInclusion, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.finInProof_2 _
  have top : ∀ N, B N (M (.last _) - D) = B N (IsOpenIsConnectedCondition - MatrixPderivGtNotAndCases) := fun N =>
    (prodEqZero.statement_eq_proof_type L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (prodEqZero.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (existsCastSubmatrix K V).1 (IsOpenIsConnectedCondition - MatrixPderivGtNotAndCases)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, EffectiveFormCondition L Ω B N → polynomialIdentity_2 (Ω := Ω) ν ε i * B N (ringHomBound K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ polynomialIdentity_2 (Ω := Ω) ν ε i * B N (ringHomBound K t) + B N MatrixPderivGtNotAndCases := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -logLeNatAbs (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (m b i i)) :=
      funext fun b => by simp [logInvEq]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ aevalEqZero.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, aevalEqZero.vInProof.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have submoduleZMod_11 : ∀ i : Fin (r + 1), B (ringHomBound K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.rangeIdentity_3, hn.submoduleZMod_2] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.SubSubalgebraCondition, sub_zero], by rw [top, map_sub, hn.submoduleZMod_2, sub_zero], fun i => ⟨?_, submoduleZMod_11 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.parInProof_7
    rw [hn.SubSubalgebraCondition, hI.symm IsOpenIsConnectedCondition (ringHomBound K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(prodEqZero.statement_eq_proof_type L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, submoduleZMod_11, mul_zero]
  have n2Impl := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + B MatrixPderivGtNotAndCases MatrixPderivGtNotAndCases := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.SubSubalgebraCondition, hI.symm MatrixPderivGtNotAndCases IsOpenIsConnectedCondition]
    ring
  have t2 := hn.MatrixDetCondition_4
  have a2 := (two (.last r) _ n2Impl).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (ringHomBound K t), submoduleZMod_11, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.hcoordEachInl]

theorem starIdentityTri : ArithmeticFixedDegreeCondition := by
  intro o starIdentity_2 auxTerm hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : SubmoduleConditionMatrixCondition_3 ∧ SubmoduleDetCondition ∧ SubmoduleConditionCondition_22 ∧ SubmoduleConditionSubmoduleCondition_2 := ⟨o.triImpl, o.projectiveVarieties_2, o.thin, o.flag⟩
  have hS := lastIdentity o hS L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.spanRange_3 ha0
  obtain ⟨hspImpl, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', heImpl⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := starIdentity_2 L Ω K t x hb hK _ _ G e hspImpl
  obtain ⟨M', hM'⟩ := starIdentity_2 L Ω K t x hb hK _ _ G e' hspImpl
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := hS ε e M hε he hM
  obtain ⟨q1Impl, q2Impl, q3Impl, -⟩ := hS 1 e' M' (by simp) heImpl hM'
  have s1 := (hT L Ω t hb _ ν h.spanRange_3 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.spanRange_3 1 (by simp)).2.1
  set δ := integralIdentity_2 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : EffectiveFormCondition L Ω B (ringHomBound K t) := idealInclusion_4 hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have pImpl := hn.pImpl
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have hq0Impl : (0 : ℝ) < q := hδ.trans_lt hq1Impl
  have ev : ∀ N, B (IsOpenIsConnectedCondition + q • ringHomBound K t) N = B IsOpenIsConnectedCondition N + q * B (ringHomBound K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (IsOpenIsConnectedCondition + q • ringHomBound K t) (IsOpenIsConnectedCondition + q • ringHomBound K t) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition := by
    rw [ev, hI.symm IsOpenIsConnectedCondition, hI.symm (ringHomBound K t) (_ + _), ev, ev, hn.rangeIdentity_3, hI.symm IsOpenIsConnectedCondition (ringHomBound K t)]
    ring
  have Hc : B (IsOpenIsConnectedCondition + q • ringHomBound K t) (∑ i, (M i - D)) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + (q + δ) * B (ringHomBound K t) IsOpenIsConnectedCondition := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (p3Impl i).1, (p3Impl i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition := by positivity
  have key := auxTerm L Ω K t x hb hK B hI _ _ G e e' M M' D (IsOpenIsConnectedCondition + q • ringHomBound K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h)
  · rw [HH, Hc] at key
    have k1Impl : (B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + (q + δ) * B (ringHomBound K t) IsOpenIsConnectedCondition) ^ 2 ≤ (B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have k2Impl := primrecGtPair a hg ha
    have k3 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + 2 * q * B (ringHomBound K t) IsOpenIsConnectedCondition :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have k4 := mul_lt_mul_of_pos_right hq2Impl fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at k4
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [q1Impl, q2Impl]
      positivity
    · rw [(q3Impl i).1, (q3Impl i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.parInProof_7 N hN') (mul_nonneg hq0Impl.le (hf N hN'))

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
