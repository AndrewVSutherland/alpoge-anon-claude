module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.IteTrueCardSubtype

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.LtDivMulAddMeasureRealUnionLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuationEqIdeal : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : expIdentity E.w.D q → Θ → expIdentity E.w.D q'),
        (∀ (X : MixedSampleSpace → expIdentity E.w.D q) (W : MixedSampleSpace → Θ) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ),
          IsUniformLocal (pairVariables (pairVariables X W) V) → IsUniformLocal (pairVariables (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : MixedSampleSpace → expIdentity E.w.D q) (W : MixedSampleSpace → Θ), IsUniformLocal (pairVariables X W) →
          eventProbability (fun o => E.finrankBound r X o ≠ E.finrankBound r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with mvPowerSeriesSlice
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hPowEqPowPos_13 : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ hPowEqPowPos_13) hq.2.1
  have hLeTransIdentity_173 : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ hPowEqPowPos_13) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos hLeTransIdentity_173 (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => SumProductRightUnivProductUnivTheory.zMod_190 (q := q') (m := a)
      ((fun j => ((QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_67 (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : IsUniformLocal (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (uniqueApplySymmApply (Γ := (expIdentity E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (expIdentity E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : IsUniformLocal (fun o => (QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_78 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (QuantitativeImpl.CoprimePowRightIffSplitTheory.toFunInvFun_6 (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_79 (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : IsUniformLocal (fun o => ((fun j => (QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_78 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_78 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (uniqueApplySymmApply (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := ExportDependsOnTheory.submoduleHASubmodule h3
    exact h4.comp (QuantitativeImpl.CoprimePowRightIffSplitTheory.toFunInvFun_6 (Y := Γ)
      (SumProductRightUnivProductUnivTheory.zMod_194 (q := q') (m := a) (D := E.w.D)))
  · intro X W indepInProof_38
    have hX : IsUniformLocal X := ExportDependsOnTheory.submoduleSubmoduleHA indepInProof_38
    have hW : IsUniformLocal W := ExportDependsOnTheory.submoduleHASubmodule indepInProof_38
    have hY : IsUniformLocal (fun o => (W o).2.2) :=
      ExportDependsOnTheory.submoduleHASubmodule (E := fun o => (W o).2.1)
        (ExportDependsOnTheory.submoduleHASubmodule (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : MixedSampleSpace → expIdentity E.w.D q₀) (o : MixedSampleSpace),
        E.finrankBound r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => SumProductRightUnivProductUnivTheory.zModIdentity_107 _ _ _
    have hsub : ∀ o, E.finrankBound r X o ≠ E.finrankBound r (fun o => SumProductRightUnivProductUnivTheory.zMod_190 (q := q') (m := a)
        ((fun j => ((QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_67 (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o hNeInProof
      by_contra hallImpl
      push Not at hallImpl
      apply hNeInProof
      rw [hres, hres]
      funext j
      obtain ⟨hl1Impl, hl2Impl⟩ := hallImpl j (Finset.mem_univ _)
      simp only [SumProductRightUnivProductUnivTheory.zMod_190, SumProductRightUnivProductUnivTheory.zModMatrix_4, hl2Impl, ite_true, QuantitativeImpl.CoprimePowRightIffSplitTheory.zMod_67, hl1Impl,
        dite_true]
      rw [QuantitativeImpl.CoprimePowRightIffSplitTheory.zModEqAdd_2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : MixedSampleSpace → Prop}, (∀ o, A o → A' o) → eventProbability A ≤ eventProbability A' := by
      intro A A' h; unfold eventProbability; exact measureReal_mono fun o ho => h o ho
    have aMemB : ∀ (A A' : MixedSampleSpace → Prop), eventProbability (fun o => A o ∨ A' o) ≤ eventProbability A + eventProbability A' := by
      intro A A'; unfold eventProbability; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have hAddBound_17 : ∀ {q₀ : ℕ} [NeZero q₀] (Z : MixedSampleSpace → ZMod q₀), IsUniformLocal Z →
        eventProbability (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z hZImpl
      rw [ExportDependsOnTheory.filterIdentityUnivGt hZImpl (fun x => ¬ x.val < q₀ / a * a), ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := QuantitativeImpl.CoprimePowRightIffSplitTheory.univEqMul (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((AbsEqNatAbsSumReprTheory.sumBound_4 _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (aMemB _ _).trans (add_le_add (hAddBound_17 _ (AbsEqNatAbsSumReprTheory.coordGt hX j)) (hAddBound_17 _ (AbsEqNatAbsSumReprTheory.coordGt hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hPowIdentity_982 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast hPowEqPowPos_13
    have hq1Impl : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) hPowIdentity_982, one_mul]
      exact_mod_cast hq.2.1
    have hResDistinct : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') hPowIdentity_982, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.mBound)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have hPowEqBy_476 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.hPowBound_9
      simp only [LocalResolutionData.Υ]
      push_cast
      exact this
    have hArithmeticActionMemSubmodule : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
    have hW' := E.logBound.1.2
    have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := hW'.2.2.1
    have hMulEqLeSelfPow : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
    have hcR : 1 ≤ E.matrixInProof_11 := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have hAddBound_15 : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hPowBound_72
    have hBaseIdentity_4 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ hBaseIdentity_4 (by omega)).trans hMulEqLeSelfPow
    have hPowEqBy_196 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hPowEqBy_476 2
    have coefficientNormMvPolynomial : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have hcoordEach_2 : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left coefficientNormMvPolynomial (by linarith)
      linarith
    have hLe_105 : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ hAddBound_15 (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul hLe_105 hcoordEach_2 (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := hPowEqBy_196
    have filterInProof_54 : E.g.β ≠ 0 := by linarith
    have hZ0 : (0 : ℝ) ≤ E.Z := by linarith [E.hZBound]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add hq1Impl hResDistinct) (by positivity) hZ0
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ hPowIdentity_982]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ filterInProof_54]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end ArtinLSeries.LocalResolutionData.LtDivMulAddMeasureRealUnionLeTheory

end
