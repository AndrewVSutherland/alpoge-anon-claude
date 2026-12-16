module
public import P.GaloisReductionEstimates.RationalPointHeights.ToNNRealIdeal
public import P.GaloisReductionEstimates.RationalPointHeights.SmulLowIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LeCoeToNNRealKerDefTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership}

theorem adjoinMembershipNeZeroNe_2 (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : adjoinMembership α ≠ 0 := NeZero.ne _
  have h2 : powIdentityMembership ≠ 0 := NeZero.ne _
  rw [D.hAdjoinMembershipEqProd α] at h1
  rw [D.hAdjoinMembershipIdentity α] at h2
  simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem valueNeZero_230 : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.hPowBound_28
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.tEqLeSelfPowLe]) c
  linarith

open Classical in
theorem logCardLeZMod (hX : IsUniformLocal fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ i : κ × Fin D.N, D.toNNRealInProof i.1 p * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) ≤
      boundedDegreeMembership (D.ν X) (entropyFiltration w.W fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) +
        boundedDegreeMembership (D.ν X) (entropyFiltration w.W fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.algebraMapInProof_5.hM0Pos.ne'⟩
  haveI : NeZero D.v₁ := ⟨valueNeZero_230 D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(adjoinMembershipNeZeroNe_2 D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(adjoinMembershipNeZeroNe_2 D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (valueNeZero_230 D) (adjoinMembershipNeZeroNe_2 D α).2⟩
  have hqA : ∀ α, adjoinMembership α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.hAdjoinMembershipEqProd α]; simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]; ring
  have coeffInProof_55 : ∀ α, powIdentityMembership = adjoinMembership α * D.v' α := D.hAdjoinMembershipIdentity
  have evalInProof_31 := iffCardSubmoduleIndep.mp hX
  have hkerImpl : ∀ α (x y : expIdentity w.D powIdentityMembership),
      zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) x = zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) y →
      zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) x = zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) y ∧
        zMod_18 (adjoinMembership α) (D.v' α) x = zMod_18 (adjoinMembership α) (D.v' α) y := by
    intro α x y hxy
    have h := setoidIdentity_7 (D := w.D) (hqA α) (coeffInProof_55 α)
    have h' : Setoid.ker (fun x : expIdentity w.D powIdentityMembership =>
        (zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) x, zMod_18 (adjoinMembership α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, IsUniformLocal fun o => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o) := fun i =>
    submoduleHASubmodule (adjoinMembershipGt (hqA i.1) (coeffInProof_55 i.1) (evalInProof_31.1 i))
  have hCutEqMin : ∀ i : κ × Fin D.N, IsUniformLocal fun o => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o) := fun i =>
    submoduleHASubmodule (expIdentityGt_4 (hqA i.1) (coeffInProof_55 i.1) (evalInProof_31.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.TopGoodCutEqnData α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × expIdentity w.D w.m0)) := by
    intro α
    have e : Nat.card (D.TopGoodCutEqnData α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × expIdentity w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [AdjoinMembershipNeZeroScData.TopGoodCutEqnData, expIdentity, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have mvPolynomialInProof_4 : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, MixedSampleSpace → Γ i), MutuallyIndependent Z → (∀ i, Loc (Z i)) →
      (∀ i, IsDeterminedBy (D.toNNRealInProof_11 X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : valuationSubringInProof L),
      ∑ i, t i * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) ≤
        (w.surjectiveIffValuation p).b (entropyFiltration w.W fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o))
            ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W Z fun i => (t i).toNNReal)) +
          (w.surjectiveIffValuation p).b (entropyFiltration w.W fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o))
            ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z hZImpl hL hR t p
    have hT := MetricSpaceCountablePolynomialDep.logBound_175 w.toSubmoduleMaskElimMaskData Z (fun i => (t i).toNNReal) hZImpl hL
      (A := fun i o => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (hkerImpl i.1 _ _ (hR i o o' h)).2) p
    have hC := MetricSpaceCountablePolynomialDep.logBound_175 w.toSubmoduleMaskElimMaskData Z (fun i => (t i).toNNReal) hZImpl hL
      (A := fun i o => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)) hCutEqMin
      (fun i o o' h => (hkerImpl i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have pairInProof_27 : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.toNNRealInProof i.1 p * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) ≤
      (w.surjectiveIffValuation p).b (entropyFiltration w.W fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) ((w.surjectiveIffValuation p).isUnitIffEval (D.submoduleToNNReal X p)) +
        (w.surjectiveIffValuation p).b (entropyFiltration w.W fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o))
          ((w.surjectiveIffValuation p).isUnitIffEval (D.submoduleToNNReal X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have hZImpl : MutuallyIndependent (D.submoduleInProof_162 X p) := ZeroFreeHalfPlane.LocSubmoduleCondition.locLoc evalInProof_31.2 fun i o o' h => by
        simp only [AdjoinMembershipNeZeroScData.submoduleInProof_162, AdjoinMembershipNeZeroScData.submoduleInProof_144, AdjoinMembershipNeZeroScData.toNNRealInProof_11, PairMemDomUpperData.submoduleInProof_5, h]
      have hR : ∀ i, IsDeterminedBy (D.toNNRealInProof_11 X i) (D.submoduleInProof_162 X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.submoduleToNNReal X p = normLeBoundedContinuousFunction w.W (D.submoduleInProof_162 X p) fun i => (D.toNNRealInProof i.1 p).toNNReal := by
        simp only [AdjoinMembershipNeZeroScData.submoduleToNNReal, AdjoinMembershipNeZeroScData.toNNRealInProof, hPs, if_true]
      rw [ht]
      exact mvPolynomialInProof_4 _ hZImpl hZImpl.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have hZImpl : MutuallyIndependent (D.expIdentity_18 X) := ZeroFreeHalfPlane.LocSubmoduleCondition.locLoc evalInProof_31.2 fun i o o' h => by
        simp only [AdjoinMembershipNeZeroScData.expIdentity_18, AdjoinMembershipNeZeroScData.submoduleInProof_144, AdjoinMembershipNeZeroScData.toNNRealInProof_11, PairMemDomUpperData.submoduleInProof_5, h]
      have hR : ∀ i, IsDeterminedBy (D.toNNRealInProof_11 X i) (D.expIdentity_18 X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.submoduleToNNReal X p = normLeBoundedContinuousFunction w.W (D.expIdentity_18 X) fun i => (D.toNNRealInProof i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.toNNRealInProof i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [AdjoinMembershipNeZeroScData.toNNRealInProof, hPs, hP₂]
        rw [e, ZeroFreeHalfPlane.spanIdentitySmulApplyEq, ZeroFreeHalfPlane.yIdentity w.W hZImpl hZImpl.1]
        simp only [AdjoinMembershipNeZeroScData.submoduleToNNReal, hPs, if_false, AdjoinMembershipNeZeroScData.IsAlgebraicCoeffCondition]
      rw [ht]
      exact mvPolynomialInProof_4 _ hZImpl hZImpl.1 hR _ p
  have hwt : ∀ p : valuationSubringInProof L, 0 ≤ w.logCard p := fun p => by
    unfold Ext.logCard
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, boundedDegreeMembership (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * (w.surjectiveIffValuation p).b y ((w.surjectiveIffValuation p).isUnitIffEval (D.submoduleToNNReal X p)) := by
    intro y
    unfold boundedDegreeMembership
    rw [AdjoinMembershipNeZeroScData.ν, suppEqPs]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [quantitativeEq _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pairInProof_27 p hp) (hwt p)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LeCoeToNNRealKerDefTheory
