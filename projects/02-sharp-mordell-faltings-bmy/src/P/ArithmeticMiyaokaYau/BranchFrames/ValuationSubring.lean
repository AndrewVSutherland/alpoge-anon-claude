import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

def valuationSubringInProof_29 (cl : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl k K) (β : Valuation k ℝ≥0) : ValuationSubring K where
  carrier := {a | ∃ c, SrcCompatAevalIffTgtData y a c ∧ β c ≤ 1}
  mul_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.mul cl h', by rw [map_mul]; exact mul_le_one' hc hc'⟩
  one_mem' := ⟨1, by simpa using SrcCompatAevalIffTgtData.const cl (y := y) 1, by simp⟩
  add_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.add cl h', β.map_add_le hc hc'⟩
  zero_mem' := ⟨0, by simpa using SrcCompatAevalIffTgtData.const cl (y := y) 0, by simp⟩
  neg_mem' := fun ⟨_, h, hc⟩ => ⟨_, h.existsCharZeroIsAlgClosed cl, by simpa using hc⟩
  mem_or_inv_mem' a := by
    by_cases h : y.oneLeFinrank 0 a
    · rcases le_or_gt (β (y.val a)) 1 with h1 | h1
      · exact .inl ⟨_, ⟨h, rfl⟩, h1⟩
      · refine .inr ⟨_, SrcCompatAevalIffTgtData.fderivIdentity cl ⟨h, rfl⟩ fun e => by simp [e] at h1, ?_⟩
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h1.le
    · exact .inr ⟨0, .valuationEqOne_2 cl h, by simp⟩

theorem matrixIdentity_1239 (va : Val.ModelCondition) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : AnalyticOnNhdSubfieldCondition X b) (β : Valuation k ℝ≥0)
    (w : ℕ) (φ : K) : ∃ e, matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ = β e := by
  have := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  have : Nonempty (Fin (asIdealEqP X)) := ⟨⟨0, (va.cardIffValuationIdentity k K X s b hb).2.2.1⟩⟩
  have h1 (p c e) : ∃ a, algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c (β e) = β a := by
    by_cases he : e = 0
    · have h (j) : logHeightLeFinrank_2 β ((Polynomial.taylor c p).coeff j) * (β e : ℝ) ^ j ≤ β ((Polynomial.taylor c p).coeff 0) := by
        cases j <;> simp [he]
      exact ⟨_, le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h⟩ 0 (by simp))⟩
    · obtain ⟨j, hj⟩ := (va.poly k β c _ (by exact_mod_cast (Valuation.pos_iff β).mpr he)).hitImpl p
      exact ⟨(Polynomial.taylor c p).coeff j * e ^ j, by simpa using hj⟩
  obtain ⟨π, hπ⟩ := exists_eq_ciSup_of_finite
    (f := fun π : Fin s × Fin s => valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b w φ (b π.1) (logHeightLeFinrank_2 β (b π.1 - b π.2)))
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (asIdealEqP X) =>
    algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) (b π.1) (logHeightLeFinrank_2 β (b π.1 - b π.2)) ^ (1 / (i.1 + 1 : ℝ)))
  obtain ⟨a, ha⟩ := h1 (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) (b π.1) (b π.1 - b π.2)
  obtain ⟨a', rfl⟩ := IsAlgClosed.exists_pow_nat_eq a i.1.succ_pos
  have h2 (j) : ∃ c, max (logHeightLeFinrank_2 β (b π.1 - b π.2)) (logHeightLeFinrank_2 β (b π.1 - b j)) = β c :=
    (max_choice _ _).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  choose c hc using h2
  refine ⟨a' * ((b π.1 - b π.2) / ∏ j, c j) ^ w, ?_⟩
  rw [matrixInProof_26, ← hπ, valuationLtIsAlgebraic, ← hi, ha, map_pow, NNReal.coe_pow, one_div, ← Nat.cast_succ,
    Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) i.1.succ_ne_zero]
  simp [hc]

theorem powBoundEvalDistinct : ValRegularCondition_2 := by
  intro cl va re k K _ _ _ _ X s b hb β N w hN h1 φ hφ
  obtain ⟨oneMemPow, powBoundInProof, -⟩ := va.cardIffValuationIdentity k K X s b hb
  have hom := va.evalDistinct_2 k K X s b hb (logHeightLeFinrank_2 β) (fun _ => NNReal.coe_nonneg _) (by simp [logHeightLeFinrank_2]) (by simp [logHeightLeFinrank_2]) w φ hφ
  have pos (h : φ ≠ 0) : 0 < matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ := by
    have := hb.two
    have hρ : 0 < logHeightLeFinrank_2 β (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := by
      exact_mod_cast (Valuation.pos_iff β).mpr (sub_ne_zero.mpr (hb.inj.ne (by simp)))
    obtain ⟨ν, hν⟩ := (va.metricStrictBound k K β X.x (b ⟨0, by omega⟩)).1 _ hρ oneMemPow inferInstance
    have h2 : (0 : ℝ) < ν φ := by exact_mod_cast (Valuation.pos_iff ν).mpr h
    exact ((mul_pos h2 (pow_pos hρ w)).trans_le (va.below k K X s b hb β N w hN h1 φ hφ _ _ hρ ν hν)).trans_le
      (le_ciSup (f := fun π : Fin s × Fin s => valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b w φ (b π.1) (logHeightLeFinrank_2 β (b π.1 - b π.2)))
        (Finite.bddAbove_range _) (_, _))
  refine ⟨pos, fun y hy hc => ?_⟩
  by_cases h0 : φ = 0
  · have : y.val φ = 0 := by simpa [h0] using (SrcCompatAevalIffTgtData.const cl (y := y) 0).2
    simpa [this, logHeightLeFinrank_2] using (hom 0).2.1
  obtain ⟨e, he⟩ := matrixIdentity_1239 va hb β w φ
  have h2 := he ▸ pos h0
  obtain ⟨i, c, h3, h4⟩ := va.valuationInProof_16 k K X s b hb β N w (valuationSubringInProof_29 cl y β) hN h1
    (fun a => ⟨fun ⟨_, h, hc⟩ => by rwa [← h.2, (SrcCompatAevalIffTgtData.const cl a).2] at hc, fun h => ⟨a, .const cl a, h⟩⟩)
    (e⁻¹ • φ) (Submodule.smul_mem _ _ hφ) (by rw [(hom _).2.2, he]; simp [logHeightLeFinrank_2, h2.ne'])
  have h5 := ((SrcCompatAevalIffTgtData.smul cl ⟨((re k K X s b hb w φ hφ).2.2.2 y hy hc).1, rfl⟩ e⁻¹).mul cl
    ((SrcCompatAevalIffTgtData.intermediateFieldGt cl ⟨hy, rfl⟩ (.const cl (b i))).pow cl w)).2
  rw [← h3.2, h5, mul_assoc, map_mul, map_inv₀, inv_mul_le_iff₀ (by exact_mod_cast h2), mul_one, map_mul,
    map_pow] at h4
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.iInf_nonneg fun _ => NNReal.coe_nonneg _)
    (ciInf_le (Finite.bddBelow_range _) i) w) (NNReal.coe_nonneg _)) (by exact_mod_cast h4)

end Arithmetic.Parshin.DataImpl
