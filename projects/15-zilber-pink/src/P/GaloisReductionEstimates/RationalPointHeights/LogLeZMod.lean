module
public import P.GaloisReductionEstimates.RationalPointHeights.ToNNRealIdeal
public import P.GaloisReductionEstimates.RationalPointHeights.SpanIdentity2
public import P.GaloisReductionEstimates.RationalPointHeights.SpanIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.LogCardLeZMod
public import P.GaloisReductionEstimates.RationalPointHeights.SmulLowIdentity
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValueEqZero
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace AdjoinMembershipNeZeroScData
variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership}

theorem submoduleInProof_501 (p : valuationSubringInProof L) (i : κ × Fin D.N) : IsDeterminedBy (D.submoduleInProof_162 X p i) (X i) := by
  intro o o' h
  simp only [submoduleInProof_162, submoduleInProof_144, toNNRealInProof_11, PairMemDomUpperData.submoduleInProof_5, h]

theorem submoduleInProof_383 (i : κ × Fin D.N) : IsDeterminedBy (D.expIdentity_18 X i) (X i) := by
  intro o o' h
  simp only [expIdentity_18, submoduleInProof_144, toNNRealInProof_11, PairMemDomUpperData.submoduleInProof_5, h]

theorem submoduleGt_63 (p : valuationSubringInProof L) : IsDeterminedBy (fun o i => D.submoduleInProof_162 X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.submoduleInProof_501 p i o o' (congrFun h i)

theorem submoduleGt_69 : IsDeterminedBy (fun o i => D.expIdentity_18 X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.submoduleInProof_383 i o o' (congrFun h i)

theorem sqrtInProof_17 (hX : IsUniformLocal fun o i => X i o) : (∀ i, IsUniformLocal (X i)) ∧ MutuallyIndependent X := iffCardSubmoduleIndep.mp hX

theorem locInProof_49 (hX : IsUniformLocal fun o i => X i o) (p : valuationSubringInProof L) (i : κ × Fin D.N) : Loc (D.submoduleInProof_162 X p i) :=
  ((D.sqrtInProof_17 hX).1 i).1.rootSharpMordellConjecture (D.submoduleInProof_501 p i)

theorem locLocSubmodule (hX : IsUniformLocal fun o i => X i o) (p : valuationSubringInProof L) : MutuallyIndependent (D.submoduleInProof_162 X p) :=
  ZeroFreeHalfPlane.LocSubmoduleCondition.locLoc (D.sqrtInProof_17 hX).2 (D.submoduleInProof_501 p)

theorem locGt_10 (hX : IsUniformLocal fun o i => X i o) : Loc fun o i => D.expIdentity_18 X i o :=
  Loc.productSubmodules fun i => ((D.sqrtInProof_17 hX).1 i).1.rootSharpMordellConjecture (D.submoduleInProof_383 i)

open Classical in
theorem matrixCondition_31 (hX : IsUniformLocal fun o i => X i o) (p : valuationSubringInProof L) : IsPolarToInvariants (D.submoduleToNNReal X p) := by
  unfold submoduleToNNReal
  split_ifs
  · exact MetricSpaceCountablePolynomialDep.matrixCondition_22 w.toSubmoduleMaskElimMaskData _ _ (D.locLocSubmodule hX p) (D.locInProof_49 hX p)
  · exact (matrixCondition (D.locGt_10 hX)).smul _

open Classical in
theorem submoduleMatrixGt_5 (hX : IsUniformLocal fun o i => X i o) (p : valuationSubringInProof L) : IsFixedByStabilizer (fun o i => X i o) (D.submoduleToNNReal X p) := by
  unfold submoduleToNNReal
  split_ifs
  · exact (MetricSpaceCountablePolynomialDep.submoduleMatrixGt_4 w.toSubmoduleMaskElimMaskData _ _ (D.locInProof_49 hX p)).mono (D.submoduleGt_63 p)
  · exact ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.submoduleMatrix_7 ((submoduleMatrix_3 (D.locGt_10 hX)).mono D.submoduleGt_69) _

open Classical in
theorem unfoldLoc (hX : IsUniformLocal fun o i => X i o) (p : valuationSubringInProof L) : QuantitativeCondition w.toSubmoduleMaskElimMaskData (D.submoduleToNNReal X p) := by
  unfold submoduleToNNReal
  split_ifs
  · exact MetricSpaceCountablePolynomialDep.cardZModLocGt w.toSubmoduleMaskElimMaskData _ _ (D.locLocSubmodule hX p) (D.locInProof_49 hX p)
  · exact (setoidKer_2 (D.locGt_10 hX)).smul _

theorem matrixConditionIdentity (hX : IsUniformLocal fun o i => X i o) :
    (D.IsAlgebraicCoeffCondition X).firstMoment = 0 ∧ IsPolarToInvariants (D.IsAlgebraicCoeffCondition X) ∧ IsFixedByStabilizer (fun o i => X i o) (D.IsAlgebraicCoeffCondition X) :=
  ⟨(matrixCondition (D.locGt_10 hX)).eNNRealLeBall, matrixCondition (D.locGt_10 hX), (submoduleMatrix_3 (D.locGt_10 hX)).mono D.submoduleGt_69⟩


theorem oneBound_228 : 1 ≤ D.g.β := (one_le_pow₀ D.hOneLeR_2).trans D.hPowBound_26

theorem twoLeLe : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.hSubalgebraBound

theorem mulPos_8 : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.oneBound_228]) (by linarith [D.twoLeLe])

theorem logBound_221 : Real.log (Fintype.card (expIdentity w.D powIdentityMembership)) ≤ D.z := by
  have h : Real.log (Fintype.card (expIdentity w.D powIdentityMembership)) = (Fintype.card w.D : ℝ) * Real.log powIdentityMembership := by
    show Real.log (Fintype.card (w.D → ZMod powIdentityMembership)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.hCardLeZ_2

theorem valueNonneg_102 : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (expIdentity w.D powIdentityMembership) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.logBound_221

open Classical in
theorem minBound_5 (hX : IsUniformLocal fun o i => X i o) {p : valuationSubringInProof L} (hp : p ∈ D.Ps ∪ D.P₂) :
    radius (D.submoduleToNNReal X p) ≤ min (D.valuationSubringInProof_19 p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.valuationSubringInProof_19 p) (D.g.β * D.sc.T) with hm
  have hz := D.valueNonneg_102
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have hHLeAdd : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.sqrtInProof_17 hX).1 i).H]; exact D.logBound_221
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [valuationSubringInProof_19, if_pos hP]; exact D.hValuationSubringNonneg p) D.mulPos_8.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [valuationSubringInProof_19, if_pos hP]; exact D.sLeCard _ _
      · rcases D.hMulIdentity_4 i.1 p with h | h
        · rw [h]; exact D.mulPos_8.le
        · exact h.2
    have key : radius (D.submoduleToNNReal X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [submoduleToNNReal, if_pos hP]
      rw [MetricSpaceCountablePolynomialDep.smulLowIdentity w.toSubmoduleMaskElimMaskData _ _ (D.locLocSubmodule hX p) (D.locInProof_49 hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.submoduleInProof_162 X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.submoduleInProof_162 X p i) ≤ D.z :=
              (logIdentityCardBoundLe ((D.sqrtInProof_17 hX).1 i).1 (D.submoduleInProof_501 p i)).trans (hHLeAdd i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (valueNonneg_20 _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.oneBound_228]) (by linarith [D.twoLeLe])).trans D.hLe_25
    have hAlgebraMapBound_7 : m = D.a₂ := by
      simp only [hm, valuationSubringInProof_19, if_neg hP, if_pos hQ]; exact min_eq_left D.hMulBound_11
    have key : radius (D.submoduleToNNReal X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [submoduleToNNReal, if_neg hP]
      rw [RadialMetricAction.valuationIdentity_3, mul_pow, IsAlgebraicCoeffCondition, radius_sq_entropyFiltration_eq_entropy (D.locGt_10 hX), Real.coe_toNNReal _ ha₂, hAlgebraMapBound_7]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.expIdentity_18 X i o) ≤ H (fun o i => X i o) := logIdentityCardBoundLe (hX.1) D.submoduleGt_69
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (expIdentity w.D powIdentityMembership)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.logBound_221 (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [hAlgebraMapBound_7]; positivity) two_ne_zero).1 key

open Classical in
theorem suppLogLeMin (hX : IsUniformLocal fun o i => X i o) :
    w.suppLog_2 (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * (min (D.valuationSubringInProof_19 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  logBound_64 (D.submoduleToNNReal X) _ fun p hp => by
    rw [yIdentity_5 (D.matrixCondition_31 hX p).eNNRealLeBall]
    exact D.minBound_5 hX hp

open Classical in
theorem spanIdentity_78 (hX : IsUniformLocal fun o i => X i o) {p : valuationSubringInProof L} (hp : p ∈ D.Ps ∪ D.P₂) :
    boxSum Finset.univ (fun i : κ × Fin D.N => (D.toNNRealInProof i.1 p).toNNReal • entropyFiltration w.W (fun o =>
      (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 1 (fun o => zModQ (adjoinMembership i.1) (X i o)) o),
        elimInProof_10 (D.Ω i.1) (zModQ (adjoinMembership i.1) (X i o)), zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)))) = D.submoduleToNNReal X p :=
  CastEqZeroIffHltTheory.spanIdentity_72 D hX hp

open Classical in
theorem spanIdentity_77 (hX : IsUniformLocal fun o i => X i o) {p : valuationSubringInProof L} (hp : p ∈ D.Ps ∪ D.P₂) :
    boxSum Finset.univ (fun i : κ × Fin D.N => (D.toNNRealInProof i.1 p).toNNReal • entropyFiltration w.W (fun o =>
      (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 D.σ (X i) o), elimInProof_10 (D.Ω i.1) (X i o), ()))) = D.submoduleToNNReal X p :=
  ToAlgEquivApplyToLinearEquivApplyTheory.spanIdentity_81 D hX hp

open Classical in
theorem logLeZMod (hX : IsUniformLocal fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ i : κ × Fin D.N, D.toNNRealInProof i.1 p * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) ≤
      boundedDegreeMembership (D.ν X) (entropyFiltration w.W fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) +
        boundedDegreeMembership (D.ν X) (entropyFiltration w.W fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)) :=
  LeCoeToNNRealKerDefTheory.logCardLeZMod D hX

end AdjoinMembershipNeZeroScData
end ZeroFreeHalfPlane.Field.QuantitativeImpl
