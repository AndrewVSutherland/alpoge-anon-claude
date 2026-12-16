module

public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.RampProfileBounds.FullGtCore
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace MeasurableSumUnivUniqueTheory

theorem unfoldMeasurableSum (g : TendstoFinsetSumCondition) {m n : ℕ} (hmn : m ≤ n) (i₀ kl hMap : ℕ) (α : matrixInProof_2 1 m) :
    ZeroFreeHalfPlane.MeasurableCondition n (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold CoefficientNets.icoIndicator_3
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold CoefficientNets.icoIndicator_3
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.tendstoGtElimDistinct i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold CoefficientNets.icoIndicator_3
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold CoefficientNets.icoIndicator_3
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem divLeOneOfLeZeroLe (g : TendstoFinsetSumCondition) {m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 1 m) (j : ℕ) (μ : ℝ) :
    CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hValuePos_29⟩ := hμ
    unfold CoefficientNets.icoIndicator_3
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hValuePos_29, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.tendstoGtElimDistinct b := fun h => Set.disjoint_left.mp (g.disjointInProof_2 hb) h hValuePos_29
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap α j μ = 0 := by
      unfold CoefficientNets.icoIndicator_3
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.tendstoGtElimDistinct i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end MeasurableSumUnivUniqueTheory

theorem logFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (g : TendstoFinsetSumCondition) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl hMap : ℕ) {N₁ : ℕ} [NeZero N₁]
    (IsWeightedHomogeneousSingleCondition_2 : ∀ α : Unit × Fin (m + 1), w.AtTopMeasureCondition sc N₁ (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (hGLeLamIdentity : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (IsWeightedHomogeneousSingleCondition_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (fun P E => if h : 7 ≤ (P : ℕ) then ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (ResidueFamilyEstimates.oneInProof sc 6) ∧
    FamilyOperations.RationalPointInProof (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (IsWeightedHomogeneousSingleCondition_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), ZeroFreeHalfPlane.MeasurableCondition sc.n (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), α.2)) :=
    fun α => MeasurableSumUnivUniqueTheory.unfoldMeasurableSum g hmn i₀ kl hMap _
  obtain ⟨hsh, logHeightLeNum⟩ := ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.fullGtCore (w := w) (Φ := Unit) (r := m) hscImpl N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), α.2)) hst
    (fun α j μ => MeasurableSumUnivUniqueTheory.divLeOneOfLeZeroLe g i₀ kl hMap _ j μ) IsWeightedHomogeneousSingleCondition_2 hnm hN (fun _ => hGLeLamIdentity)
  refine ⟨?_, logHeightLeNum⟩
  intro X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (hsh X hX) le_rfl fun P _ h E hE hMulEqJ => ?_
  have key : (if h : 7 ≤ (P : ℕ) then ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • ShiftedCoefficientFamilies.coreInProof_5 P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold ShiftedCoefficientFamilies.coreInProof_5
    split_ifs with h7
    · rw [Finset.univ_unique, spanIdentity_8]
      have squarefreeInProof_10 : IsUniformLocal fun o (l : Fin (m + 1)) => E o ((), l) :=
        IsUniformLocal.reindexImpl (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : coneRev (w.sys P h7) sc.n (fun l => CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n (fun l => CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [coneRev, coneAevalIdentity, aevalIdentity_6, Int.cast_zero, matrixEqOne_7, Matrix.one_mulVec]
      rw [e0]
      exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq (w.sys P h7) (fun i => hst ((), i)) _ squarefreeInProof_10
    · rw [RadialMetricAction.valueEqZero_10]
  beta_reduce
  rw [key]
  exact h E hE hMulEqJ

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
