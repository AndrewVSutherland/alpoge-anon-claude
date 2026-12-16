module
public import P.GaloisReductionEstimates.RationalPointHeights.LogLeZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.InnerScTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

theorem tendstoIdentity (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership} (hX : IsUniformLocal fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.scInProof.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.scInProof.T) ^ (c₁ + 2) ∧
      w.IsHomogeneousSubalgebraCondition (entropyFiltration w.W fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) (D.scInProof.T ^ (c₁ + 110)) B₁
        (D.scInProof.T ^ 20)⁻¹ ∧
      w.IsHomogeneousSubalgebraCondition (entropyFiltration w.W fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)) (D.scInProof.T ^ (c₁ + 110)) B₁
        (D.scInProof.T ^ 20)⁻¹ ∧
      w.IsHomogeneousSubalgebraCondition ((⌈D.scInProof.T ^ 10⌉₊ : ℝ).toNNReal • D.IsAlgebraicCoeffCondition X) (D.scInProof.T ^ (c₁ + 110)) B₂ (D.scInProof.T ^ 20)⁻¹ := by
  set T := D.sc.T with hTdef
  set S := D.scInProof.T with hSdef
  have hT2Impl : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.hSubalgebraBound
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.dualCondition_2.2.2.2.2.1
  have hk2Impl : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ coefficientNormInProof hk2Impl
  have hLeTransIdentity_115 : T ≤ S := le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) hTS
  have hLogEqBy_28 : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT2Impl 6
      _ ≤ T ^ k := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.valuePos_7
  have hNS : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ coefficientNormInProof
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.expBound_3
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hAlgebraMapLeT : w.algebraMapInProof ≤ S := by
    have hcLT : w.algebraMapInProof ^ 10 ≤ T := D.logBound.2.2.2
    by_cases h : 1 ≤ w.algebraMapInProof
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) hcLT) hLeTransIdentity_115
    · push_neg at h; linarith
  have hz0Impl : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ powIdentityMembership := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne powIdentityMembership)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.hCardLeZ_2
  have hHLeAdd : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log powIdentityMembership)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.hCardLeZ_2 (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ hNS (by positivity) (by linarith)) D.mulLeDim hz0Impl (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have derivInProof_3 : Loc (fun o i => X i o) := hX.1
  have hZModEqBy_11 : IsDeterminedBy (fun o (i : κ × Fin D.N) => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have hAdjoinMembershipGt : IsDeterminedBy (fun o (i : κ × Fin D.N) => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have mvPolynomialEval_2 : IsDeterminedBy (fun o i => D.expIdentity_18 X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [AdjoinMembershipNeZeroScData.expIdentity_18, AdjoinMembershipNeZeroScData.submoduleInProof_144, AdjoinMembershipNeZeroScData.toNNRealInProof_11, PairMemDomUpperData.submoduleInProof_5, hi]
  set e : ℝ := (S ^ 20)⁻¹ with measurableEquivPiFinSuccAbove
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [measurableEquivPiFinSuccAbove, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have carrierInProof_15 : w.algebraMapInProof * (S + 1) ≤ S ^ 3 := by
    calc w.algebraMapInProof * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right hAlgebraMapLeT (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have hMulEqOneLeMulOfOneLeOfOneLe_8 : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have hpowImpl : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with faInProof_2
  have algebraMapInProof_148 : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have algebraMapInProof_151 : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have kInProof : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, hpowImpl 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := hpowImpl 14 (by omega)
  · have hA := algebraMapInProof_9 w (Loc.rootSharpMordellConjecture derivInProof_3 hZModEqBy_11) hS1 he0 he1 ((logIdentityCardBoundLe derivInProof_3 hZModEqBy_11).trans hHLeAdd)
    exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hA hrange carrierInProof_15 le_rfl
  · have hA := algebraMapInProof_9 w (Loc.rootSharpMordellConjecture derivInProof_3 hAdjoinMembershipGt) hS1 he0 he1 ((logIdentityCardBoundLe derivInProof_3 hAdjoinMembershipGt).trans hHLeAdd)
    exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hA hrange carrierInProof_15 le_rfl
  · have hDivPosIdentity_6 : 0 < e / ρ := div_pos he0 kInProof
    have hDivLeOneIdentity_5 : e / ρ ≤ 1 := (div_le_one kInProof).mpr (he1.trans algebraMapInProof_148)
    have hA := PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w
      (algebraMapInProof_9 w (Loc.rootSharpMordellConjecture derivInProof_3 mvPolynomialEval_2) hS1 hDivPosIdentity_6 hDivLeOneIdentity_5 ((logIdentityCardBoundLe derivInProof_3 mvPolynomialEval_2).trans hHLeAdd)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [measurableEquivPiFinSuccAbove]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left carrierInProof_15 kInProof.le
    · exact le_of_eq (by field_simp)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.InnerScTheory
