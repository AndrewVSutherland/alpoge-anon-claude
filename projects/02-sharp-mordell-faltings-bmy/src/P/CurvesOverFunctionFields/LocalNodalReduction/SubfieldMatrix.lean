import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem subfieldMatrix : ArithmeticAllDegreesFormCondition_3 := by
  intro G hPolynomialNodeIdentity hAnalyticAtLeMax hClosureMembership L Ω F _ _ _ _ _ _ t hB X b S M hM β u hu0 hu1 hu2
  have hC := G.aevalEqAlgebraMap
  have hR := G.spanRange_3.mean L Ω t hB
  have hV := hM.toValuationAlgebraMapInjRedData
  have g1 := fun i => ((hPolynomialNodeIdentity L Ω F t hB X b).2 S M.toValuationRedRedData hV i).2.1
  obtain ⟨coeffEqConstantCoeff_2, powBoundInProof_41, hPar, -⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM β
  obtain ⟨existsNumberFieldSubalgebra, addPos, -⟩ := hClosureMembership L Ω F t hB X b S M hM β
  obtain ⟨hxO, hx1, hx2⟩ := hM.par β
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hu : u ≠ 0 := nz hu1
  have hx0 := nz hPar
  have isRegularDet : ∀ x, M.Over x β → x.oneLeFinrank 0 u := fun x hx => .inr (hu0 x hx).ge
  have D : ∀ (γ : S.endInProof) (e : Ω), M.v γ.1 u = 1 → γ.2.oneLeFinrank 1 (M.red γ.1 u - 1) → ¬b.1 (e - 1) < 1 →
      u - algebraMap Ω F e ≠ 0 ∧ M.toValuationRedRedData.o Ω γ.1 γ.2 (u - algebraMap Ω F e) = 0 ∧
        (b.1 e ≤ 1 → M.v γ.1 (u - algebraMap Ω F e) = 1) := by
    intro γ e h1 h2 h3
    rcases le_or_gt (b.1 e) 1 with he | he
    · obtain ⟨l, hl⟩ := hR.residue b e he
      have hl1Impl : (1 - l : L) ≠ 0 := fun h => h3 (by rwa [← sub_eq_zero.mp h, map_one] at hl)
      have hle := (hV.ext γ.1 e).le.trans he
      have e1 : M.red γ.1 (u - algebraMap Ω F e) = algebraMap L _ (1 - l) + (M.red γ.1 u - 1) := by
        rw [hV.redIdentity h1.le hle, hV.redEqAlgebraMap (b.algebraMapLeOne_2 l) hl, map_sub, map_one]
        ring
      have tendstoGtAtTop : γ.2.oneLeFinrank 0 (M.red γ.1 (u - algebraMap Ω F e)) :=
        e1 ▸ hC.addValuationWithTop _ _ _ _ _ _ (γ.2.algebraMapInProof_4 hC.ratFunc _) (γ.2.leTransInProof zero_le_one h2)
      have r1 := γ.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (a := M.red γ.1 (u - algebraMap Ω F e))
        (c := 1 - l) (by rwa [e1, add_sub_cancel_left])
      have r2 : M.red γ.1 (u - algebraMap Ω F e) ≠ 0 := fun h =>
        hl1Impl (r1 ▸ (γ.2.iffAlgebraMap hC tendstoGtAtTop).mpr (.inl h))
      have addBound := (hV.redIff (hV.subLeOne h1.le hle)).mpr r2
      exact ⟨nz addBound, (hV.valuationIdentityIdentity_37 hC hR _ addBound).trans ((γ.2.valuationIdentityIff_2 hC r2 tendstoGtAtTop).mp (r1 ▸ hl1Impl)), fun _ => addBound⟩
    · have he0 : e ≠ 0 := fun h => by simp [h] at he
      refine ⟨fun h => ?_, ?_, fun h => (he.not_ge h).elim⟩
      · rw [sub_eq_zero.mp h, hV.ext] at h1
        exact he.ne' h1
      · rw [hV.smulSubMulLtMulOfPosLeftEq hC hR (g1 _) γ.2 (a := algebraMap Ω F (-e)), hV.algebraMapEqZero_11 hC hR _ (neg_ne_zero.mpr he0)]
        rwa [hV.ext, Valuation.map_neg, map_neg, sub_neg_eq_add, sub_add_cancel, h1]
  have two : M.v (S.topInProof β).1 u = 1 ∧ (S.topInProof β).2.oneLeFinrank 1 (M.red (S.topInProof β).1 u - 1) := by
    by_cases hβ : β ∈ S.rangeBound
    swap
    · rw [S.rangeBoundIffTop.mp hβ]
      exact ⟨hu1, hu2⟩
    have hSubringIdentity_2 : M.toValuationRedRedData.o Ω β.1 β.2 (M.par β) = 1 := (hV.valuationIdentityIdentity_37 hC hR _ hPar).trans hx1
    have matrixIndicatorIdentity : M.toValuationRedRedData.o Ω (S.topInProof β).1 (S.topInProof β).2 (M.par β) = -1 := by
      have := hM.cardIdentity_16 hC hR g1 β hx0
      rw [(M.valuationIdentityEqZero_10 hC hx0 hxO.1).mpr (addPos hβ), if_pos hβ] at this
      omega
    have A : ∀ a, (∀ x, M.Over x β → x.oneLeFinrank 0 a) → M.v β.1 a = 1 → M.toValuationRedRedData.o Ω β.1 β.2 a = 0 →
        1 ≤ M.v (S.topInProof β).1 a := by
      intro a h1 h2 h3
      by_contra hlt
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one
        (pos_iff_ne_zero.mpr ((map_ne_zero (M.v (S.topInProof β).1)).mpr hx0)) (not_le.mp hlt)
      have hp : M.v β.1 (a ^ N) = 1 := by rw [map_pow, h2, one_pow]
      have aevalMemSubmodule := (hV.redIff h2.le).mp h2
      rw [hV.valuationIdentityIdentity_37 hC hR _ h2] at h3
      have e0 : β.2.valuationIdentity (M.red β.1 a ^ N) = 0 := by rw [β.2.orderIdentity_3 hC.unfoldVAdd aevalMemSubmodule, h3, mul_zero]
      have e1 : M.red β.1 (a ^ N + M.par β) = M.red β.1 a ^ N + M.red β.1 (M.par β) := by
        rw [hV.polynomialIdentityIdentity_2 _ _ _ hp.le hPar.le, hV.redIdentity_4 h2.le]
      have e2 : M.red β.1 (a ^ N + M.par β) ≠ 0 := by
        intro h
        rw [e1, add_eq_zero_iff_eq_neg] at h
        rw [h, β.2.valuationIdentityIdentity_6 hC.unfoldVAdd, hx1] at e0
        exact one_ne_zero e0
      have e3Impl := (hV.redIff (hV.addLeOne hp.le hPar.le)).mpr e2
      have e4 := hM.cardIdentity_16 hC hR g1 β (nz e3Impl)
      rw [if_pos hβ, hV.valuationIdentityIdentity_37 hC hR _ e3Impl, e1, β.2.valuationIdentityIdentity_9 hC (pow_ne_zero _ aevalMemSubmodule) (by omega), e0,
        hV.smulSubMulLtMulOfPosLeftEq hC hR (g1 _) _ (a := M.par β) (by rwa [add_sub_cancel_right, map_pow]), matrixIndicatorIdentity] at e4
      have e5 := M.valueNonneg_89 hC (nz e3Impl) fun x hx =>
        hC.addValuationWithTop _ _ _ _ _ _ (x.powMem hC (h1 x hx) N) (hxO.1 x hx)
      omega
    have ou : M.toValuationRedRedData.o Ω β.1 β.2 u = 0 := (hV.valuationIdentityIdentity_37 hC hR _ hu1).trans (β.2.valuationIdentityEqZero_2 hC hu2)
    have v2 : M.v (S.topInProof β).1 u = 1 := by
      have h1 := A u isRegularDet hu1 ou
      have h2 := A u⁻¹ (fun x hx => x.inrOrderIdentity hC hu (hu0 x hx)) (by rw [map_inv₀, hu1, inv_one])
        (by rw [hV.invNeZeroOneNeZeroEq hC hR (g1 _) _ hu, ou, neg_zero])
      rw [map_inv₀] at h2
      exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le h1)).mp h2) h1
    have powBoundInProof := hM.cardIdentity_16 hC hR g1 β hu
    rw [(M.valuationIdentityEqZero_10 hC hu isRegularDet).mpr hu0, if_pos hβ, ou, zero_add, hV.valuationIdentityIdentity_37 hC hR _ v2] at powBoundInProof
    have s1 := (S.topInProof β).2.algebraMapInProof_11 hC (a := M.red (S.topInProof β).1 u) (.inr powBoundInProof.le)
    generalize (S.topInProof β).2.val (M.red (S.topInProof β).1 u) = l at s1
    refine ⟨v2, ?_⟩
    by_cases hl : l = 1
    · rwa [hl, map_one] at s1
    exfalso
    obtain ⟨a0, a1, a2⟩ := D β (algebraMap L Ω l) hu1 hu2 (by
      rw [← map_one (algebraMap L Ω), ← map_sub, b.algebraMapEqOne (sub_ne_zero.mpr hl)]
      exact lt_irrefl _)
    replace a2 := a2 (b.algebraMapLeOne_2 l)
    have hle := (hV.ext (S.topInProof β).1 _).le.trans (b.algebraMapLeOne_2 l)
    rw [← hV.polynomialIdentityEqAlgebraMap, ← hV.redIdentity v2.le hle] at s1
    have hAlgebraMapIdentity_278 : ∀ x, M.Over x β → x.oneLeFinrank 0 (u - algebraMap Ω F (algebraMap L Ω l)) := fun x hx =>
      x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (isRegularDet x hx) (x.algebraMapInProof_4 hC.ratFunc _)
    have a3 := le_antisymm (hV.subLeOne v2.le hle) (A _ hAlgebraMapIdentity_278 a2 a1)
    generalize u - algebraMap Ω F (algebraMap L Ω l) = a at *
    have a4Impl := hM.cardIdentity_16 hC hR g1 β a0
    have ackBound_2 := s1.resolve_left ((hV.redIff a3.le).mp a3)
    rw [if_pos hβ, a1, zero_add, hV.valuationIdentityIdentity_37 hC hR _ a3] at a4Impl
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.valuationIdentity a ≠ 0 := by
      by_contra h
      have := (M.valuationIdentityEqZero_10 hC a0 hAlgebraMapIdentity_278).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    obtain ⟨m1, prodEqMul⟩ := coeffEqConstantCoeff_2 y hy
    obtain ⟨d1, d2, d3⟩ := existsNumberFieldSubalgebra _ m1
    have d0 := nz d1
    have key := A (a * M.par β * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹) (fun x hx => .inr ?_)
      (by rw [map_mul, map_mul, map_inv₀, a2, hPar, d1]; simp) (by
        rw [hV.mulEqAdd_30 hC hR (g1 _) _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hV.mulEqAdd_30 hC hR (g1 _) _ a0 hx0,
          hV.invNeZeroOneNeZeroEq hC hR (g1 _) _ d0, hV.valuationIdentityIdentity_37 hC hR _ d1, d2, hx1, a1, hSubringIdentity_2]
        rfl)
    · rw [map_mul, map_mul, map_inv₀, a3, one_mul, d3 hβ, ← div_eq_mul_inv,
        one_le_div₀ (zero_le.trans_lt (m1.2 hβ))] at key
      exact key.not_gt (m1.2 hβ)
    · rw [hC.unfoldVAdd _ _ x _ _ (mul_ne_zero a0 hx0) (inv_ne_zero d0), hC.unfoldVAdd _ _ x _ _ a0 hx0,
        x.orderIdentity hC.unfoldVAdd d0, addPos hβ x hx]
      have tendstoGtAtTop := (hAlgebraMapIdentity_278 x hx).resolve_left a0
      by_cases hxy : x = y
      · subst hxy
        omega
      · have r1 := hxO.1 x hx
        have r2 := x.algebraMapInProof_4 hC.ratFunc (y.val (M.par β))
        have addBound := (x.valuationIdentityIff_2 hC d0 (x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop r1 r2)).mp (by
          rw [x.valuationBound_11 hC r1 r2, x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, sub_ne_zero]
          exact fun h => hxy ((powBoundInProof_41 _ m1).unique ⟨hx, h⟩ ⟨hy, rfl⟩))
        omega
  refine ⟨fun x hx => ⟨hu0 x hx, ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨a0, a1, -⟩ := D β _ hu1 hu2 h
    have a2 := (D (S.topInProof β) _ two.1 two.2 h).2.1
    have a3 := hM.cardIdentity_16 hC hR g1 β a0
    have a4Impl := M.valuationIdentityBound hC a0 (fun y hy => y.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (isRegularDet y hy) (y.algebraMapInProof_4 hC.ratFunc _)) hx
    have ackBound_2 := (x.algebraMapInProof_11 hC (isRegularDet x hx)).resolve_left a0
    rw [a1, a2, ite_self] at a3
    omega
  · rintro _ (rfl | rfl)
    exacts [⟨hu1, hu2⟩, two]

end Arithmetic.FunctionFieldCurves.LocalImpl
