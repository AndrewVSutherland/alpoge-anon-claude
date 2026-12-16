import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma arithmeticInProof_298 {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hV : U.CoeffCondition_4 V J) {B : X → ℝ}
    (hB : U.LinearIndependentCondition B) : V.LinearIndependentCondition B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [mvPowerSeriesPderiv] at hx
  exact hx.1

private lemma sumIdentity_564 {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hα : U.LinearIndependentCondition U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.ContinuousOnClosedBallCondition (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.LinearIndependentCondition (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma sumIdentity_454 (hyyInProof_3 : TrdegFinrankCondition) {V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hV : V.MvPolynomialEvalCondition) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.ContinuousOnClosedBallCondition (F k)) (a : κ → ℝ) :
    V.sSupEvalIdentity (∑ k, a k • F k) = ∑ k, a k * V.sSupEvalIdentity (F k) := by
  classical
  have hL := (hyyInProof_3 n X V hV).1
  have primeFactorsInProof_6 : ∀ s : Finset κ, V.ContinuousOnClosedBallCondition (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.sSupEvalIdentity (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.sSupEvalIdentity (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (primeFactorsInProof_6 s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma sumIdentity_219 {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma coeffConditionEqMul (hVMemL : TopologicalSpaceIntegralIdentity) (hSB : TopologicalSpaceBelowCondition) (hFu : TopologicalSpaceIntegralIdentity_2) (toBlocksInProof_2 : LocLocalTensorTensorData)
    {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hU : U.IsConnectedCondition) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.LinearIndependentCondition (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.integralIdentity (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.integralIdentity (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.integralIdentity (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.integralIdentity (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.CoeffCondition_4 V J ∧
            b = fun k => c * V.sSupEvalIdentity (F k)} := by
  have primeFactorsInProof_6 : ∀ y : κ → ℝ, U.ContinuousOnClosedBallCondition (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have hstepImpl : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.integralIdentity (∑ j, y j • F j) ≤ U.integralIdentity (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := hVMemL n X U _ hU (primeFactorsInProof_6 y)
    rw [sumIdentity_219]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.integralIdentity (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.integralIdentity (∑ j, y j • F j) ≤
        U.integralIdentity (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (hstepImpl _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine toBlocksInProof_2 κ k₀ _ _ (fun y => (hVMemL n X U _ hU (primeFactorsInProof_6 y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [sumIdentity_219, hk₀] using (hVMemL n X U _ hU (primeFactorsInProof_6 y)).2.2.1
  · obtain ⟨V, l, hl, xInProof_13, hvol⟩ := hFu n X U _ hU (primeFactorsInProof_6 y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.sSupEvalIdentity (F i) / (l : ℝ) ^ n,
      ⟨V, xInProof_13.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, xInProof_13.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (primeFactorsInProof_6 y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      xInProof_13
    have hvImpl : U.integralIdentity (∑ k, y k • F k) ≤ V.asIdealEqP / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [sumIdentity_219, sumIdentity_219, hk₀]
    linarith

theorem sumIdentityLinearMap : ModelConditionCondition_55 := by
  intro logHeightInProof_12 hVMemL hyyInProof_3 hSB hFu toBlocksInProof_2 hyyInProof_5 n X ι _ _ U B hU hB
  have hα : U.LinearIndependentCondition U.α := (logHeightInProof_12.detIdentityZeroLeOne (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := sumIdentity_564 hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.integralIdentity (∑ i, x i • B i)) = (fun y : κ → ℝ => U.integralIdentity (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (coeffConditionEqMul hVMemL hSB hFu toBlocksInProof_2 hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ hdegImpl
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      sumIdentity_564 hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨botInProof_4, hderImpl⟩ := coeffConditionEqMul hVMemL hSB hFu toBlocksInProof_2 hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have primeFactorsInProof_6 : ∀ y : κ → ℝ, U.ContinuousOnClosedBallCondition (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := hyyInProof_5 κ (fun y : κ → ℝ => U.integralIdentity (∑ k, y k • F k)) (c 1) botInProof_4
      (fun y => (hVMemL n X U _ hU (primeFactorsInProof_6 y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := hderImpl y hy hd
    set D := {b | ∃ (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.CoeffCondition_4 V J ∧
      b = fun k => a * V.sSupEvalIdentity (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have realInProof_52 : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.sSupEvalIdentity (F k))
      rw [show ∑ k, c 1 k * (a * V.sSupEvalIdentity (F k)) = a * ∑ k, c 1 k * V.sSupEvalIdentity (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← sumIdentity_454 hyyInProof_3 hch.1 F (fun k => Submodule.subset_span (arithmeticInProof_298 hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (hdegImpl V J hch)
    have h1 := closure_minimal realInProof_52 hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end Arithmetic.MilnorWood.VolumePositivity
