import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem submonoidInProof_15 : SpanFinrankConditionCondition_2 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 hsmImpl f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have fromBlocksIdentity := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨submonoidInProof, EvalEvalCondition, G2⟩, -⟩ := T.integerInProof_3 L Ω F t₀ hB X b S M hM
  have g0Impl : ∀ γ, M.gen X γ ≠ 0 := fun γ h => submonoidInProof.ne γ (by simp [h])
  obtain ⟨MvPolynomialIdealCondition, -, subgroupInProof_6⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ submonoidInProof).1 j
  let p : S.endInProof → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.idealMvPowerSeries γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.idealMvPowerSeries γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, hvImpl, e⟩ := hf γ
    have := pow_ne_zero (k + j) (g0Impl γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (g0Impl γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.topInProof γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.rangeBound
    · have : ∀ w, w * M.gen X (S.topInProof γ) ^ (k + j) ∈ M.idealMvPowerSeries (S.topInProof γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.idealMvPowerSeries γ := fun w => by
        rw [(T.loc.parInProof L Ω F t₀ hB X b S M hM γ h).1, M.topIdentity_4, neg_pow, ← M.isIntegralIff_3 hC, ← M.isIntegralIff_3 hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.rangeBoundIffTop.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using submonoidInProof.size i P P'
  obtain ⟨φ, hφ⟩ := T.matrixLogMemV L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} MvPolynomialIdealCondition
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(subgroupInProof_6 i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(subgroupInProof_6 i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.placeNotMemRangeBound hC.ratFunc_8 i).nonempty
      obtain ⟨u, hu, v, hvImpl, e⟩ := hsmImpl ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨b1Impl, b2Impl, b3Impl⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.idealMvPowerSeries ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ MvPolynomialIdealCondition).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := g0Impl ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (b3Impl - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.subLeOne (hM.mulLeOne hu.2.1 (hM.subLeOne (mv _ _ a2) (mv _ _ b2Impl)))
        (hM.mulLeOne hvImpl.2.1 (hM.subLeOne (mv _ _ a1) (mv _ _ b1Impl)))))
    (((hC.ratFunc_4 Ω F s s0).union submonoidInProof.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.overInProof x)
      have a2 := x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_3 hC.unfoldVAdd a1 (x.powMem hC (.inr h.2.ge) (k + j)))
        (x.inrOrderIdentity hC s0 h.1)
      have := g0Impl (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (fromBlocksIdentity _ _).mpr fun γ => ?_, s * φ, (fromBlocksIdentity _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.isIntegralIff_3 hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((fromBlocksIdentity _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.isIntegralIff_3 hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((fromBlocksIdentity _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end Arithmetic.Parshin.Loc
