module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.DistLeMul4
import P.RationalPointApproximation.FamilyOperations.DistLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtOneDistLeMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations LengthNilFoldrNilTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famGt_11 {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hCardLeR : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, FamImpl w (Γ' α)) {o : ℝ} (hz : ∀ v α, CoeffCondition_3 (z v α) (R' / t) o) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R fun v => FamImpl.productSubmodules (z v)) (FamImpl.productSubmodules fun α => aevalEqAlgebraMap hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := hptImpl.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := fun α =>
    comapGt FamilyOperations.toFunInvFunMap_2 _ (comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (hHyx_2 α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set lab : Fin k → σ → w.A.M.F := fun v α => BinaryForms.roundedTruncation R' (t • a v α) with hDistEqBy_9
  have hlab : ∀ v α, BinaryForms.IsIntegerStepWithin (lab v α) R' := fun v α => BinaryForms.rangeStepIdentity R' _
  have hfix : ∀ v α, IsFixedByStabilizer (fun o => X o α) (lab v α) := fun v α =>
    submoduleMatrixSupportMonomial (submoduleMatrix_116 ((z v α).fix _ (hHyx_2 α)) t) R'
  set F : σ → w.A.M.F := fun α => (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) (fun v => lab v α) R' (fun v => hlab v α)).saturatedFiltration.fiber q with hF
  set idealInProof_7 := supportMonomialData_2 hν t R (fun v => FamImpl.productSubmodules (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, BinaryForms.IsIntegerStepWithin (((Finset.univ : Finset σ).toList.map (lab v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => supportMonomialFoldr _ (hlab v)
  set subringMvPowerSeries := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (lab v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with hDS
  have hIdealIdentity_96 : idealInProof_7.g = subringMvPowerSeries.g := by rw [hDL, hDS]; rfl
  have hIntermediateFieldMembership : ∀ v, idealInProof_7.z v = BinaryForms.roundedTruncation R (t • boxSum Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have hCoeffMemS : ∀ v, subringMvPowerSeries.z v = boxSum Finset.univ (lab v) := fun v => by rw [hDS]; rfl
  have c1 : dist (idealInProof_7.saturatedFiltration.fiber q) (subringMvPowerSeries.saturatedFiltration.fiber q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (BinaryForms.distBound_11 idealInProof_7 subringMvPowerSeries hIdealIdentity_96 q hq0Impl).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [hIntermediateFieldMembership, hCoeffMemS]
          have hUnivEqCardUniv : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact hCardLeR
          have := distLeCard_32 (R := R) (R' := R') (Finset.univ : Finset σ) ht hUnivEqCardUniv
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (subringMvPowerSeries.saturatedFiltration.fiber q) (boxSum Finset.univ F) ≤ 10 * k * n := by
    have := distLeMul_81 hν hptImpl hX hlab hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (aevalEqAlgebraMap hν pt t R fun v => FamImpl.productSubmodules (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (idealInProof_7.saturatedFiltration.fiber q).shiftByNegFirstMoment := rfl
  have hY' : (FamImpl.productSubmodules fun α => aevalEqAlgebraMap hν pt t R' fun v => z v α).Y X =
      boxSum Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).shiftByNegFirstMoment := rfl
  rw [hY, hY', ← spanIdentity_3, ← spanIdentity_122, ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have c3Impl := L2Filtration.distBound_2 hm (idealInProof_7.saturatedFiltration.fiber q) (boxSum Finset.univ F)
  have hNNRealIdentity_5 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hNNRealIdentity_5]
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos hk0Impl ht0Impl
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (c3Impl.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr zeroLeCardDistinct.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
        linarith

end ArtinLSeries.SqrtOneDistLeMulTheory
