module

public import P.BoxTileEstimates.SaturatedSystems.SysCore
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

private theorem coordGt {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hF : IsUniformLocal F) (α : σ) : IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

theorem measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) : ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem measurableConditionGt (n : ℕ) : ZeroFreeHalfPlane.MeasurableCondition n (ZeroFreeHalfPlane.Cone.coneInProof_2 n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ZeroFreeHalfPlane.Cone.coneInProof_2; split_ifs <;> exact measurable_const
  · unfold ZeroFreeHalfPlane.Cone.coneInProof_2; split_ifs <;> simp
  · unfold ZeroFreeHalfPlane.Cone.coneInProof_2; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold ZeroFreeHalfPlane.Cone.coneInProof_2; rw [if_neg (by omega)]

theorem coneIdentity_92 (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • ZeroFreeHalfPlane.Cone.coneInProof_2 n 1 := by
  funext j μ
  simp only [ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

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
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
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

theorem coreInProof_85 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (r m k n : ℕ) (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun o (i : Fin (m + 1)) => E o ((), i)) :
    coreInProof_21 (w := w) r m k n g i₀ kl hMap P E =
      boxSum Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • entropyFiltration (w.core P).W' fun o => E o ((), i)) ⊞₂
      ZeroFreeHalfPlane.Cone.lNeCard (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), ZeroFreeHalfPlane.MeasurableCondition n (((5 * r - k : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 n 1) := fun _ =>
    measurableCondition_2 (measurableConditionGt n) _
  have hB : ∀ i : Fin (m + 1), ZeroFreeHalfPlane.MeasurableCondition n ((5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i)) := fun i =>
    measurableCondition_2 (unfoldMeasurableSum g hmn i₀ kl hMap _) _
  have hsplit : bkImpl r m k n g i₀ kl hMap = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 n 1) +
      fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i) := by
    funext i j μ
    simp only [bkImpl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs <;> simp
  unfold coreInProof_21
  rw [dif_pos hP, hsplit, ZeroFreeHalfPlane.Cone.addIdentity_18 _ hA hB hE]
  congr 1
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  refine spanIdentity fun i _ => ?_
  beta_reduce
  rw [ZeroFreeHalfPlane.Cone.matrixMatrixMembershipMem _ (measurableConditionGt n) _ (coordGt hE i), ZeroFreeHalfPlane.Cone.tendstoGtSingle _ w.fueterPolyaConjectureStatement le_rfl (coordGt hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem coreInProof_72 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (r m k n : ℕ) (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun o (i : Fin (m + 1)) => E o ((), i)) :
    coreInProof_21 (w := w) r m k n g i₀ kl hMap P E =
      boxSum Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • entropyFiltration (w.core P).W' fun o => E o α) ⊞₂
      ZeroFreeHalfPlane.Cone.lNeCard (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [coreInProof_85 r m k n g i₀ kl hMap P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := (w.sys P hP).matrixEqZero_5 (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, coneInProof_45.spanIdentity_7 f]
  · rfl
  · intro i _
    have h1 := ZeroFreeHalfPlane.Cone.tendstoGtSingle (w.sys P hP) w.fueterPolyaConjectureStatement (le_refl n) (coordGt hE i)
    have h2 := ZeroFreeHalfPlane.Cone.matrixMatrixMembershipMem (w.sys P hP) (measurableConditionGt n) ((5 * r - k : ℕ) : ℝ≥0) (coordGt hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • entropyFiltration (w.core P).W' (fun o => E o (f i)) =
        spanRange (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (ZeroFreeHalfPlane.Cone.coneSpanRange _ (measurableCondition_2 (measurableConditionGt n) _))

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
