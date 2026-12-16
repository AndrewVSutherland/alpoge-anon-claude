import P.MilnorWoodMethod.CoverReprojections.EvalZeroHQ

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace MetricENNRealTheory
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem univSingleGt {k : ℕ} (hW : ∀ i, U.MvPolynomialEvalCondition_3 (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.MvPolynomialEvalCondition_3 fun x => A (fun i => W i x) j := by
  classical
  refine arithmeticOrder_6 (sumGt_8 (s := Finset.univ) fun i _ =>
    mulGt_5 (hW i) (cGt_2 (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem mvPolynomialNeAeval_3 (sh : FderivMvPolynomialCondition) (al : AlgebraicImpl) (hU : U.IsConnectedCondition) (hW : ∀ i, U.MvPolynomialEvalCondition_3 (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := mLeK (Z := coneImpl U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (coneEqZero_6 sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((coneIffIndep W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : MvPolynomialEvalCondition_24 (coneImpl U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (univSingleGt hW _ 0)).1 _ (fun j => univSingleGt hW _ j.succ)
      ((coneIffIndep W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (coneIffIndep W A).1 hA, fun x hx => normGt_6 hC hx⟩

private theorem detIdentityIdentity_33 {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + detIdentity t) = detIdentity y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [detIdentity, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem detIdentityLeCard_3 {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    detIdentity v ≤ Fintype.card ι * C ^ 2 * detIdentity w :=
  calc detIdentity v ≤ Fintype.card ι * ‖v‖ ^ 2 := detIdentityLeCard_2 v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * detIdentity w := by gcongr; exact normLeDetIdentity w

end MetricENNRealTheory

theorem oneNeZeroSucc : AlgebraicCondition_2 := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := MetricENNRealTheory.mvPolynomialNeAeval_3 sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (cGt_2 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => MetricENNRealTheory.univSingleGt hW A j.succ) (MetricENNRealTheory.univSingleGt hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    MetricENNRealTheory.univSingleGt hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [MetricENNRealTheory.detIdentityIdentity_33 h₀ hp]
  have h₁ := MetricENNRealTheory.detIdentityLeCard_3 (hC x (sepSubsetSubset hV hx))
  have h₂ := MetricENNRealTheory.detIdentityLeCard_3 (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (valueNonneg_9 _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (valueNonneg_9 _)

end Arithmetic.MilnorWood.BranchedCoverAnalysis
