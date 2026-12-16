import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space)

private lemma hBSubmodule {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ}
    (h : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma oneLeFactorial_5 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hlowImpl : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have hAddBound_17 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert hAddBound_17 using 2
    field_simp

private lemma tendstoGtFactorial (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have hupImpl : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupImpl ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (oneLeFactorial_5 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (oneLeFactorial_5 n μ hμ).2

private lemma tendstoGtIntegralIdentity_4 (pullInProof_25 : TopologicalSpaceLocallyLipschitz) (elimInProof_171 : TopologicalSpaceSpaceCondition_9) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (y : X → Space (d + 2)) (L : X → ℝ) (hU : U.IsConnectedCondition) (hy : U.ContinuousInjectiveCondition y)
    (hL : U.IsCoveringMapOnCondition L) :
    Tendsto (fun t : ℝ => U.integralIdentity (L - (1 / 2 - t) • maxLeRange y)) (𝓝 0) (𝓝 (U.integralIdentity (L - (1 / 2 : ℝ) • maxLeRange y))) := by
  have hψ : U.ContinuousOnClosedBallCondition (maxLeRange y) := Submodule.subset_span (elimInProof_171 (n + 1) d X U y hU.1 hy).1
  have hBlockTriangularEqBy : U.ContinuousOnClosedBallCondition L := hBSubmodule hL
  have hB : ∀ k, U.ContinuousOnClosedBallCondition ((![L, maxLeRange y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [hBlockTriangularEqBy, hψ]
  have hlip := (pullInProof_25 n X (Fin 2) U ![L, maxLeRange y] hU hB).1
  have hcoefImpl : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.integralIdentity (L - (1 / 2 - t) • maxLeRange y)) =
      (fun x : Fin 2 → ℝ => U.integralIdentity (∑ k, x k • (![L, maxLeRange y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp hcoefImpl).tendsto 0
  rw [← key] at h
  simpa using h

private lemma SpaceMvPolynomialIsCoveringMapOnData.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : SpaceMvPolynomialIsCoveringMapOnData X n} {π : X' → X} (hπ : U.ChartMvPolynomialChartAtSourceData π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have hNeInProof : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := hNeInProof
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma DiamondCondition.pull (hcover : ContinuousSurjectiveCondition) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {π : X' → X} (hU : U.MvPolynomialEvalCondition) (hπ : U.ChartMvPolynomialChartAtSourceData π e) {y : X → Space d}
    (hy : DiamondCondition U y m) : DiamondCondition (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem bGtCore : ModelConditionCondition_14 := by
  intro bGt towerImpl _ diamondInProof_10 diamondInProof_2 diamondInProof_7 algebraMapIdentity_95 diamondInProof_15 n d m₀ X ι _ _ U y b L hvar hopen elimInProof_171 hind hint η hη
  obtain ⟨E, hE⟩ := towerImpl d
  have hMinpolyIdentity_13 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) <
        U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (tendstoGtFactorial n).mul_const (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, hSubmoduleSpan⟩ := hMinpolyIdentity_13.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (oneLeFactorial_5 n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, hSqrtIdentity_2⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have hIntegralIdentityStrictBound : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.integralIdentity (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • maxLeRange y) <
      U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (tendstoGtIntegralIdentity_4 diamondInProof_2 diamondInProof_7 U y (L i) hvar elimInProof_171 (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, hSupportSubsetV⟩ := hIntegralIdentityStrictBound.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, hCenterMembership, hHopen_5, hHopen_4, hHopen_2, hHopen_3⟩ := algebraMapIdentity_95 (n + 1) d m X U y hvar hopen elimInProof_171 hm
  obtain ⟨hψ, -, -, -, -, hpullImpl⟩ := diamondInProof_7 (n + 1) d X U y hvar.1 elimInProof_171
  obtain ⟨hInlEqArithmetic, hHpull⟩ := hpullImpl X₁ π₁ e₁ hCenterMembership hHopen_5
  obtain ⟨-, -, -, -, hHcompBGt, -, -, -, -, hcomp⟩ := bGt.cover (n + 1) X X₁ U π₁ e₁ hvar.1 hCenterMembership
  have hPullEqIndep : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := SpaceMvPolynomialIsCoveringMapOnData.Indep.pull hCenterMembership he₁ hind
  have hPullEqBy_5 : ∀ i, (U.pull π₁).IsCoveringMapOnCondition (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, hHcompBGt B hB, hHcompBGt B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with cellInProof_7
  have existsCongr : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => diamondInProof_15 n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE hHopen_4
    hInlEqArithmetic hPullEqIndep (hPullEqBy_5 i) hμ hm hHopen_3 η' existsCongr).exists
  obtain ⟨-, -, -, -, hHconn_3, -⟩ := diamondInProof_7 (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) hHopen_4.1 hInlEqArithmetic
  have hPull_4 := (hHconn_3 (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ hPull_4, hHpull (E j) hHopen_2,
    DiamondCondition.pull bGt.cover hHopen_4.1 hPull_4 hHopen_3, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (L i - c • maxLeRange y) :=
    Submodule.sub_mem _ (hBSubmodule (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).integralIdentity (L i ∘ π₁ - c • maxLeRange (y ∘ π₁)) ≤ e₁ * U.integralIdentity (L i - c • maxLeRange y) :=
    diamondInProof_10 n X X₁ U π₁ e₁ (L i - c • maxLeRange y) hvar hCenterMembership primeFactorsInProof_6
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).isBoundedAtImInftyGtModularForm (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).integralIdentity (L i ∘ π₁ - c • maxLeRange (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have hFactorialIdentity_11 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [cellInProof_7]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).integralIdentity (L i ∘ π₁ - c • maxLeRange (y ∘ π₁)) ≤
      e₁ * (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).integralIdentity (L i ∘ π₁ - c • maxLeRange (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.integralIdentity (L i - c • maxLeRange y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.integralIdentity (L i - c • maxLeRange y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSupportSubsetV i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + η / 3) := by
          rw [mul_add, hSqrtIdentity_2]
      _ ≤ e₁ * (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [hSubmoduleSpan i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).isBoundedAtImInftyGtModularForm (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).integralIdentity (L i ∘ π₁ - c • maxLeRange (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).integralIdentity (L i ∘ π₁ - c • maxLeRange (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [hFactorialIdentity_11]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.integralIdentity (L i - (1 / 2 : ℝ) • maxLeRange y) + η) := by
        push_cast
        ring

end Arithmetic.MilnorWood.VolumePositivity
