module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.PowLeNatCastSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem mulLeTop_9 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (pairVariables (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.coeffIdentity (E.submoduleExpIdentity_3 r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      IsUniformLocal (pairVariables (fun ω (i : ι) => E.submoduleExpIdentity_3 r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, eventProbability (fun o => E.finrankBound r (X i) o ≠ E.finrankBound r (E.coeffIdentity (E.submoduleExpIdentity_3 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, eventProbability (fun o => E.w.submoduleInProof_5 1 (E.coeffIdentity (E.submoduleExpIdentity_3 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_3 r (D i) (H i) E.top) o +
            lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, expIdentity E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → expIdentity E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E epInProof_3 ι _ _ m r q _ X D H hι hr hCardBound_12 hq hU => ?_⟩
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have dualCondition_5 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    exact_mod_cast le_trans (le_trans hr dualCondition_5) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.localResolutionData r := by
    simp only [LocalResolutionData.top, LocalResolutionData.localResolutionData, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := SetOfOrModModOfDvdTheory.updateGt X D H hU
  have h3 : IsUniformLocal (pairVariables (fun ω (i : ι) => E.submoduleExpIdentity_3 r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := ExportDependsOnTheory.submoduleIndep h1 (SetOfOrModModOfDvdTheory.expIdentity_151 (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [SetOfOrModModOfDvdTheory.expIdentity_151, SetOfOrModModOfDvdTheory.zMod_88,
      SetOfOrModModOfDvdTheory.zMod_3, LocalResolutionData.submoduleExpIdentity_3, LocalResolutionData.finrankBound, SetOfOrModModOfDvdTheory.expIdentityIdentity_9]
  have h2 : IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.coeffIdentity (E.submoduleExpIdentity_3 r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := ExportDependsOnTheory.submoduleIndep h3 (SetOfOrModModOfDvdTheory.expIdentity_76 (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [SetOfOrModModOfDvdTheory.expIdentity_76, LocalResolutionData.coeffIdentity]
  obtain ⟨hcR, hZT, _⟩ := epInProof_3
  have hZ0 : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  have hMBoundIdentity : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hValueNonneg_30 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos hZ0]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have hLeTransIdentity_87 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hT
  have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have cardinalInProof_2 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have hCardEqBy_83 : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, hArithmeticActionMemSubmodule⟩, hW⟩, _⟩ := E.logBound
    obtain ⟨_, _, hPowBound_72, hLoBound_3, _⟩ := hW
    have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
    have hMatrixEqLeTrans : E.matrixInProof_11 ≠ 0 := by omega
    have logInProof_149 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ coefficientNormInProof hMatrixEqLeTrans) hPowBound_72
    have hAddBound_15 : (1 : ℝ) ≤ E.g.β := le_trans coefficientNormInProof logInProof_149
    have hBaseIdentity_4 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ hBaseIdentity_4 hMatrixEqLeTrans) hLoBound_3
    have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.hPowBound_9
      simpa [LocalResolutionData.Υ] using this
    have filterInProof_54 : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := hArithmeticActionMemSubmodule
    have hbiImpl : 0 < E.g.β⁻¹ := inv_pos.2 filterInProof_54
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have hT2Impl : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.tEqLeSelfPowLe]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := hT2Impl
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq hOneBound_29) (by positivity) (le_trans hbiImpl.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := indepIff.1 h1
      exact indepIff.2 ⟨hA, ExportDependsOnTheory.submoduleSubmoduleHA hBC,
        hI.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective _ _)⟩
    have hw1 := SetOfOrModModOfDvdTheory.zModLeCard_3 (E.w.linearIndependentMemSubmodule 1) (q := fun _ => E.P ^ r) hXD i
    have hw2Impl := SetOfOrModModOfDvdTheory.zModLeCard_3 (E.w.linearIndependentMemSubmodule 1) (N := fun _ => E.top) h3 i
    have aMemB := SetOfOrModModOfDvdTheory.addBound_33 hw1 hw2Impl
    have hdvd : E.P ^ r ∣ E.top := ⟨E.localResolutionData r, hN⟩
    refine le_trans (SetOfOrModModOfDvdTheory.unfoldMeasureRealMonoLe_3 ?_) (le_trans aMemB ?_)
    · intro o hNeInProof
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply hNeInProof
      funext j
      have c1 := congrArg (fun t => (E.w.linearIndependentMemSubmodule 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.linearIndependentMemSubmodule 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, ZeroFreeHalfPlane.Field.reprIdentity] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have hCardEqGcongr : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have hD'' : ((((E.submoduleExpIdentity_3 r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [LocalResolutionData.submoduleExpIdentity_3]
        rw [SetOfOrModModOfDvdTheory.zModIdentity_143 hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [LocalResolutionData.finrankBound, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5]
        exact SetOfOrModModOfDvdTheory.expIdentityIdentity_9 _ _ _
      simp only [LocalResolutionData.finrankBound, LocalResolutionData.coeffIdentity, expIdentity_2, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.reprIdentity, Pi.sub_apply]
      rw [hCardEqGcongr, c2, Int.cast_add, Int.cast_add, hD'']
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hLtOfLtOfLeIdentity_6 : (0 : ℝ) < E.Υ := by linarith
      have hq0Impl : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (hCardBound_12 i).2.1
      have hTopIdentity_3 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have hPowEqPowPos_19 : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have hPowEqLeSelfPow_47 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have hPowEqOneLeMulOfOneLeOfOneLe_5 : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left hPowEqLeSelfPow_47 hPowEqPowPos_19) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ hq0Impl hLtOfLtOfLeIdentity_6]
        nlinarith [mul_le_mul_of_nonneg_left hPowEqOneLeMulOfOneLeOfOneLe_5 hd0Impl]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop hLtOfLtOfLeIdentity_6]
        nlinarith [mul_le_mul_of_nonneg_left hTopIdentity_3 hd0Impl]
      have e3Impl : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hLtOfLtOfLeIdentity_6 (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := SetOfOrModModOfDvdTheory.zModLeCard_3 (E.w.linearIndependentMemSubmodule 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hTopIdentity_3 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have hq0Impl : (0 : ℝ) ≤ q i := by positivity
    have hscImpl : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have inlInProof_57 : 0 ≤ E.sc.τ := E.sc.valuePos_2.le
      nlinarith [mul_le_mul_of_nonneg_left hTopIdentity_3 inlInProof_57, mul_le_mul_of_nonneg_left hCardEqBy_83 hq0Impl]
    simp only [one_mul]
    exact le_trans hw hscImpl
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ hZ1 (by omega)
    have hXLeExp : IsUniformLocal (fun o (i : ι) => X i o) :=
      ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (ZeroFreeHalfPlane.Field.ArithmeticCondition.expIdentityLePow_2 hXLeExp (S := E.sc.T) (by linarith [E.sc.tEqLeSelfPowLe]) ?_ ?_).2
    · intro i
      have hOneBound_29 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ hOneBound_29) (hq i)
      have hq0Impl : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have differentiableOnEqExp : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log hq0Impl (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [LocalResolutionData.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hPowEqLeTrans_6 : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) hZ1]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.hZBound]
            nlinarith [pow_pos hZ0 6]
          exact le_trans this (pow_le_pow_right₀ hZ1 (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → expIdentity E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ hZ1 (by omega)

end ArtinLSeries.LocalResolutionData.PowLeNatCastSelfTheory

end
