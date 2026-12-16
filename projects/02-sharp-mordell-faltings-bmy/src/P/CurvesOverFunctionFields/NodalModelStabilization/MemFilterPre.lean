import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem memFilterPre : GroundCondition_11 := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', n2Impl, hvImpl, ho, l1, l2Impl⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨hXMemValuationSubring, x1, x2Impl⟩ := h'.par β'
  obtain ⟨c0, hAddEqAddBound, hLtInProof_14, hxy⟩ := x2Impl n2Impl
  obtain ⟨c, rfl⟩ := hB.sIdentity_4 c0 two_pos
  have hc : c ≠ 0 := fun h => hAddEqAddBound (by simp [h])
  have cbImpl : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.topInProof β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.topInProof β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at hLtInProof_14
  have len : M'.lengthInProof β' = 2 * logLeNatAbs (b.1 c) := by rw [EtaleCoordinates.lengthInProof, v2, subEqCard_2, Nat.cast_two]
  have mid : M'.SubmoduleSubmoduleConditionCondition b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr cbImpl) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [EtaleCoordinates.gen, if_pos n2Impl]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ l2Impl⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.algebraicIndependentIdentity L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.localInProof_2 L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.oneIdentity_21, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, addBound, -⟩ := W.redInProof L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), ValuationEtaleCoordinatesSlopePar b.1 M → ∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X n i q) (Finset.mem_univ i)).trans
      ((W.sSupInProof L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 addBound
  have subInProof_48 : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.idealMvPowerSeries β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.placeCondition _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [addBound h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨subInProof_48, fun h0 => ?_⟩
  rw [hvImpl] at v1
  rw [ho] at x1
  have q1Impl : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.redIff (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.redIff v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.ratFunc _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.localRedCondition L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [EtaleCoordinates.ratFuncEqTop, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [hvImpl, e, map_mul, q1Impl, g2, one_mul]
  have a2 := (K.parInProof_4 L Ω F t hB X b S' M' h' β' n2Impl _ subInProof_48.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ subInProof_48).1.resolve_left ((h'.toValuationAlgebraMapInjRedData.redIff a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have a4Impl : β'.2.valuationIdentity (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.valuationIdentity (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) := by
    have u := (hV.redIff g1.le).mp g1
    rw [ho, e, hV.polynomialIdentityIdentity _ _ _ q1Impl.le g2.le, hV.redIdentity_6 g1, hC.unfoldVAdd _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.unfoldVAdd _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.valuationIdentityIdentity hC.unfoldVAdd u, β.2.valuationIdentityIdentity hC.unfoldVAdd s1,
      hV.redIdentity_3 v1.le d1, β.2.valuationIdentityIdentity_2 hC.unfoldVAdd ((hV.redIff v1.le).mp v1) ((hV.redIff d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.ratFunc_9 _ _ _ _ _ x1, x1, EtaleCoordinates.ratFuncEqTop]
    ring
  rw [a4Impl] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end Arithmetic.FunctionFieldCurves.SkelParTheory
