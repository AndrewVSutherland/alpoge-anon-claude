module
public import P.GaloisPrimeEstimates.TelescopingSums.AlgebraMapCardCondition
import P.GaloisReductionEstimates.RationalPointHeights.LogLeZMod
import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix
import P.GaloisPrimeEstimates.TelescopingSums.PowBound
import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd
import P.Framework.GaussianModelRealization.PartitionPaths.NegMulLogHright
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace InnerScTheory_2

theorem addLePow_82 {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have h6Impl : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have h8Impl : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem finsuppLeCard {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ coefficientNormInProof
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ coefficientNormInProof hk))

end InnerScTheory_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace TilesIsGaloisTheory

theorem matrixConditionEqSubmoduleMatrix [NeZero w.m0] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : UltrafilterTendstoAtTopRepData}
    (hT : s.T = D.scInProof.T) (J : ∀ α, w.MulSemiringActionCarrier s (D.M α) (fun τ' => (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof))
    (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (hX : IsUniformLocal (fun o i => X i o)) :
    IsPolarToInvariants (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X) ⊞₂ entropyFiltration w.W (fun o i => D.toNNRealInProof_11 X i o)) ∧ (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X) ⊞₂ entropyFiltration w.W (fun o i => D.toNNRealInProof_11 X i o)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun o i => X i o) (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X) ⊞₂ entropyFiltration w.W (fun o i => D.toNNRealInProof_11 X i o)) ∧
      radius (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X)) ^ 2 + H (fun o i => D.toNNRealInProof_11 X i o) ≤ D.scInProof.T ^ 9 - D.scInProof.T ^ 8 := by
  classical
  have singleInProof_50 : ∀ i, IsUniformLocal (X i) := (iffCardSubmoduleIndep.mp hX).1
  have hqA : ∀ α, adjoinMembership α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.hAdjoinMembershipEqProd α]
    simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, IsUniformLocal (submoduleExpIdentity_11 D X i) := fun i =>
    ExportDependsOnTheory.submoduleSubmoduleHA (expIdentityGt_5 (hqA i.1) (D.hAdjoinMembershipIdentity i.1) (singleInProof_50 i))
  have hStepInProof : ∀ i : κ × Fin D.N, IsDeterminedBy (submoduleExpIdentity_11 D X i) (fun o i => X i o) := fun i o o' h => by
    show expIdentity_13 w.m0 (D.M i.1) (X i o) = expIdentity_13 w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have hToNNRealIdentity_7 : IsDeterminedBy (fun o i => D.toNNRealInProof_11 X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = zModExpIdentity w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have hLocIdentity_41 : Loc (fun o i => D.toNNRealInProof_11 X i o) := hX.1.rootSharpMordellConjecture hToNNRealIdentity_7
  have hk' : ∀ i : κ × Fin D.N, IsFixedByStabilizer (submoduleExpIdentity_11 D X i) (w.pderivIdentity (J i.1) (submoduleExpIdentity_11 D X i)) ∧ IsPolarToInvariants (w.pderivIdentity (J i.1) (submoduleExpIdentity_11 D X i)) :=
    fun i => (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData (submoduleExpIdentity_11 D X i)).spanInProof fun τ' _ =>
      ⟨(PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eqvRefl w (J i.1 τ').toNeZeroSubmoduleZModDigitsData).eqv.aevalEqU (hmid i),
        (PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eqvRefl w (J i.1 τ').toNeZeroSubmoduleZModDigitsData).isCentered _ (hmid i)⟩
  have hY : w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X) ∈ submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (fun o i => X i o) :=
    (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData (fun o i => X i o)).spanInProof fun i _ => ⟨(hk' i).1.mono (hStepInProof i), (hk' i).2⟩
  have hR : entropyFiltration w.W (fun o i => D.toNNRealInProof_11 X i o) ∈ submoduleMatrix_14 w.toSubmoduleMaskElimMaskData (fun o i => X i o) :=
    ⟨(submoduleMatrix_3 hLocIdentity_41).mono hToNNRealIdentity_7, matrixCondition hLocIdentity_41⟩
  have hS := (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.eNNRealLeBall, hS.1, ?_⟩
  set T : ℝ := D.sc.T with hTdef
  have hTBound_2 : (100 : ℝ) ≤ T := D.sc.tEqLeSelfPowLe
  have ncardInProof_5 : D.scInProof.T = T ^ k := D.dualCondition_2.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have hDBound : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.cardEqFinrank]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.cardEqFinrank]; exact Module.finrank_pos
    exact_mod_cast this
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := hD1.trans w.cardLeAlgebraMap
  have hdT : d ≤ T := by
    rw [hDBound]
    exact w.cardLeAlgebraMap.trans ((le_self_pow₀ hOneLeC_2 (by norm_num)).trans D.logBound.2.2.2)
  have hd0Impl : 0 ≤ d := by rw [hDBound]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have hA0Impl : 0 ≤ A := Nat.cast_nonneg _
  have hAle : A ≤ T ^ k := by
    refine InnerScTheory_2.finsuppLeCard (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.expBound_3
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have hPowEqBy_165 : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.scInProof.T with hx
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x := D.scInProof.tEqLeSelfPowLe
  have hsTImpl : s.T = x := hT
  have logInProof_151 : radius (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X)) ≤ A * (d * (2 * √x)) := by
    unfold PairMemDomUpperData.spanUniv_8
    refine (SumMapToListSqrtMulTheory.spanLeCard_3 w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => AbsLeOfSqLeSqScTheory.pderivIdentityLeCard w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsTImpl]
  have hsq : radius (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := valueNonneg (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X))
    have h1 : radius (w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 logInProof_151 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [ncardInProof_5]; exact hAle
    have hdx : d ≤ x := by rw [ncardInProof_5]; exact hdT.trans hPowEqBy_165
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hA0Impl hAx 2) (pow_le_pow_left₀ hd0Impl hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.TopGoodCutEqnData α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.TopGoodCutEqnData α) ≤ powIdentityMembership ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.TopGoodCutEqnData α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [AdjoinMembershipNeZeroScData.TopGoodCutEqnData, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have coeffInProof_55 : powIdentityMembership = w.m0 * D.M α * D.v₁ * D.v' α := (D.hAdjoinMembershipIdentity α).trans (by rw [hqA α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = powIdentityMembership := coeffInProof_55.symm
    have hpos : (0 : ℝ) < Fintype.card (D.TopGoodCutEqnData α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.TopGoodCutEqnData α)) ≤ Real.log ((powIdentityMembership : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log powIdentityMembership := by rw [Real.log_pow]
      _ ≤ D.z := D.hCardLeZ_2
  have hH : H (fun o i => D.toNNRealInProof_11 X i o) ≤ A * T := by
    refine (ZeroFreeHalfPlane.logBound_3 hLocIdentity_41).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.TopGoodCutEqnData i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.mulLeDim
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hH2 : H (fun o i => D.toNNRealInProof_11 X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [ncardInProof_5]; exact hAle
    have hEvalGtInl : T ≤ x := by rw [ncardInProof_5]; exact hPowEqBy_165
    rw [pow_two]
    exact mul_le_mul hAx hEvalGtInl (by linarith) (by linarith)
  exact InnerScTheory_2.addLePow_82 hLeTransIdentity_6 hsq hH2

end TilesIsGaloisTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
