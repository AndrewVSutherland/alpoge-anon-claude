import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X X' : Type} {n : ℕ}

private lemma sumLeSumOfSubsetOfNonnegLogNonnegLe (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.eNNRealLeMetric g ≤ U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma logGt_6 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.LinearIndependentCondition fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : Arithmetic.MilnorWood.sNeMass (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [Arithmetic.MilnorWood.sNeMass, detIdentity]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma sumMembership_22 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.LinearIndependentCondition (B i)) : U.LinearIndependentCondition (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, haddImpl, -⟩ := l.detIdentityZeroLeOne n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact haddImpl _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sumMembershipRange (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {B : X → ℝ} (h : U.LinearIndependentCondition B)
    (k : ℕ) : U.LinearIndependentCondition ((k : ℝ) • B) := by
  have := sumMembership_22 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma subZero_2 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {B : X → ℝ} (h : U.LinearIndependentCondition B) :
    U.IsCoveringMapOnCondition B :=
  ⟨B, 0, h, (l.detIdentityZeroLeOne n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma hBHC (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (hφ : U.IsCoveringMapOnCondition φ)
    (hψ : U.IsCoveringMapOnCondition ψ) : U.IsCoveringMapOnCondition (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, haddImpl, -⟩ := l.detIdentityZeroLeOne n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', haddImpl _ _ hB hC, haddImpl _ _ hB' hC', by abel⟩

private lemma hBHC_2 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (hφ : U.IsCoveringMapOnCondition φ)
    (hψ : U.IsCoveringMapOnCondition ψ) : U.IsCoveringMapOnCondition (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, haddImpl, -⟩ := l.detIdentityZeroLeOne n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, haddImpl _ _ hB hC', haddImpl _ _ hB' hC, by abel⟩

private lemma hBSubmodule {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ} (h : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma hBInProof_2 {n' : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {U' : SpaceMvPolynomialIsCoveringMapOnData X n'} (transcendentalAlgebraMap_9 : ∀ B, U.LinearIndependentCondition B → U'.LinearIndependentCondition B) {φ : X → ℝ}
    (h : U.IsCoveringMapOnCondition φ) : U'.IsCoveringMapOnCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', transcendentalAlgebraMap_9 B hB, transcendentalAlgebraMap_9 B' hB', rfl⟩

private lemma arithmeticInProof_237 {U U' : SpaceMvPolynomialIsCoveringMapOnData X n} (mvPowerSeriesPderiv : U'.Ω ⊆ U.Ω) (hmodImpl : ∀ f, U.MvPolynomialEvalCondition_3 f → U'.MvPolynomialEvalCondition_3 f)
    {B : X → ℝ} (h : U.LinearIndependentCondition B) : U'.LinearIndependentCondition B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => hmodImpl _ (hW i), fun x hx => hpos x (mvPowerSeriesPderiv hx)⟩

private lemma aevalIdentityBound_14 (l : ModelCondition) {d m : ℕ} (W : SpaceMvPolynomialIsCoveringMapOnData X' n) (hW : W.MvPolynomialEvalCondition)
    (z : X' → Space (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : DiamondCondition W z m) : ∃ θ' : X' → ℝ, W.IsCoveringMapOnCondition θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      aevalIdentity_4 z x / m ≤ θ' x ∧ θ' x ≤ aevalIdentity_4 z x / m + K := by
  classical
  choose! r rootsOfUnityInProof hPowEqLam using hr
  have hMultiplicityEqBy : (0 : ℝ) < m := by exact_mod_cast hm
  have hNeInProof : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := hPowEqLam i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← hPowEqLam i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have hSuccNeZeroIdentity : ∀ k, W.MvPolynomialEvalCondition_3 (a k) := fun k => rootsOfUnityInProof _ _ (Fin.succ_ne_zero k)
  have hContDiffEqContDiffId : ∀ x ∈ W.Ω, detIdentity (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := hPowEqLam k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold detIdentity
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have hSPos : ∀ x ∈ W.Ω, 0 < Arithmetic.MilnorWood.sNeMass a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := hNeInProof _ _ (Fin.succ_ne_zero 0) x hx
    unfold Arithmetic.MilnorWood.sNeMass detIdentity
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, maxLeRange z x / m ≤ Real.log (Arithmetic.MilnorWood.sNeMass a x) ∧
      Real.log (Arithmetic.MilnorWood.sNeMass a x) ≤ maxLeRange z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := hSPos x hx
    have hLogIdentity_10 : Arithmetic.MilnorWood.sNeMass a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have hA0Impl : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have hASImpl : ∀ k, ‖a k x‖ ^ 2 ≤ Arithmetic.MilnorWood.sNeMass a x := fun k => by
      rw [hLogIdentity_10]; exact Finset.single_le_sum (fun j _ => hA0Impl j) (Finset.mem_univ k)
    have hContinuousEqBy : maxLeRange z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [maxLeRange, hContDiffEqContDiffId x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := hNeInProof _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (hA0Impl k) m) (Finset.mem_univ 0))
    have hlowImpl : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ Arithmetic.MilnorWood.sNeMass a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, Arithmetic.MilnorWood.sNeMass a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hA0Impl k) (hASImpl k) m') (hA0Impl k)
        _ = Arithmetic.MilnorWood.sNeMass a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← hLogIdentity_10, pow_succ]
    have hupImpl : Arithmetic.MilnorWood.sNeMass a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => hA0Impl k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← hLogIdentity_10] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (Arithmetic.MilnorWood.sNeMass a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT hlowImpl
    have h2 : m * Real.log (Arithmetic.MilnorWood.sNeMass a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) hupImpl
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [hContinuousEqBy]
    constructor
    · rw [div_le_iff₀ hMultiplicityEqBy]
      linarith
    · have h3 : m * Real.log (Arithmetic.MilnorWood.sNeMass a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (Arithmetic.MilnorWood.sNeMass a x) = m * Real.log (Arithmetic.MilnorWood.sNeMass a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have hLogIdentity_314 : W.LinearIndependentCondition fun x => Real.log (Arithmetic.MilnorWood.sNeMass a x) :=
    ⟨d + 1, a, hSuccNeZeroIdentity, fun x hx => ⟨hSPos x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (Arithmetic.MilnorWood.sNeMass a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (Arithmetic.MilnorWood.sNeMass a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact sumMembership_22 l hW _ fun i _ => sumMembership_22 l hW _ fun j _ => hLogIdentity_314
    · exact sumMembership_22 l hW _ fun i _ => sumMembership_22 l hW _ fun j hj =>
        logGt_6 (rootsOfUnityInProof i j (Finset.ne_of_mem_erase hj).symm) (hNeInProof i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have hidImpl : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (Arithmetic.MilnorWood.sNeMass a x) - Real.log (‖r i j x‖ ^ 2))) = aevalIdentity_4 z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (Arithmetic.MilnorWood.sNeMass a x) - maxLeRange z x / m) := by
      rw [aevalIdentity_4, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [hidImpl]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (Arithmetic.MilnorWood.sNeMass a x) - maxLeRange z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

private lemma pullLtTop (l : ModelCondition) {e : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} {π : X' → X}
    (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V J) (hπ : U.ChartMvPolynomialChartAtSourceData π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (hENNRealGt : U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (hIcoMembership : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).eNNRealLeMetric (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, hPull_18, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, hCover_9, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [hPull_18 _ hg]
  calc (U.pull π).eNNRealLeMetric (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).eNNRealLeMetric (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun z hz => ?_
        by_cases hJImpl : J (π z) = 0
        · simp [hJImpl]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 hJImpl) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [hIcoMembership z hz])
    _ = U.eNNRealLeMetric (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := hCover_9 _
    _ ≤ U.eNNRealLeMetric (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hENNRealGt

theorem hrootsInProof : GeneratorsConditionCondition_3 := by
  intro l c hilImpl hElimGt n d m e X X' _ _ U V J y κ π hU hy hκ hENNRealGt hUV hπ hm hroots
  have hUs : U.MvPolynomialEvalCondition := hU.1
  have hVs : V.MvPolynomialEvalCondition := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := hUV.2.2.1
    rw [mvPowerSeriesPderiv]
    exact fun x hx => hx.1
  have hPull_5 : V.MvPolynomialEvalCondition_3 J := hUV.2.2.2.2.1
  have hJ0Impl : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, hSubmoduleIdentity_12, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨hLinearMapEqBy, -, hPull_15, -, -⟩ := hcov X' π e hπ
  obtain ⟨hCover_13, -, -, -, hCover_11, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, hCover_10, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs hLinearMapEqBy
  obtain ⟨-, hintInProof, hFinrankEqLeAbsSelf, -, -, -⟩ := hElimGt (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', hPull_28, K, hIcoMembership⟩ := aevalIdentityBound_14 l (U.pull π) hCover_13 (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have hPullIdentity_13 : (V.pull π).IsCoveringMapOnCondition θ' :=
    hBInProof_2 (fun B hB => arithmeticInProof_237 hWU hPull_15 hB) hPull_28
  have hPullEqBy_3 : (V.pull π).IsCoveringMapOnCondition (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', hHB_6⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, arithmeticInProof_237 hWU hPull_15 (hCover_11 B hB),
      arithmeticInProof_237 hWU hPull_15 (hCover_11 B' hB'), ?_⟩
    rw [hHB_6]
    rfl
  have hPullIdentity_3 : (V.pull π).LinearIndependentCondition fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    logGt_6 (hCover_10 J hPull_5) fun z hz => hJ0Impl _ hz
  have hPullIdentity_2 : (V.pull π).IsCoveringMapOnCondition fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    hBHC_2 l hWs (hBHC_2 l hWs hPullEqBy_3 (subZero_2 l hWs hPullIdentity_3)) hPullIdentity_13
  have continuousInProof_102 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.detIdentityZeroLeOne (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (hBSubmodule hPullIdentity_2)).1
  have hOneDivPosIdentity_4 := pullLtTop l hU hUV hπ (hENNRealGt (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : aevalIdentity_4 y (π z) / m ≤ θ' z := (hIcoMembership z hz).1
      calc 1 / (m : ℝ) * aevalIdentity_4 y (π z) = aevalIdentity_4 y (π z) / m := by ring
        _ ≤ θ' z := h) continuousInProof_102
  have hHBSubmoduleIdentity : V.ContinuousOnClosedBallCondition κ := hSubmoduleIdentity_12 κ (hBSubmodule hκ)
  have hAlgebraMapMemV : V.ContinuousOnClosedBallCondition (aevalIdentity_4 y) := hSubmoduleIdentity_12 _ (hBSubmodule hintInProof)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((hilImpl n X V hVs).1 κ hHBSubmoduleIdentity).1, ((hilImpl n X V hVs).1 _ hAlgebraMapMemV).1,
    c.saturationInProof_3 n X' (V.pull π) _ hWs continuousInProof_102 hOneDivPosIdentity_4] with L hBoundaryEqCanonicalHeights subringMembership_2 hAlgebraMapEqBy_4 hFinrankIdentity_4 hlocMon
  obtain ⟨hPull_24, hHUV_10, -, -, -, hPull_20, -, -⟩ := hBoundaryEqCanonicalHeights
  obtain ⟨hCs, -, -, hSubringMembership_3, hSubringMembership_5, -, -, -⟩ := subringMembership_2
  have hC : (V.pull π).aevalNeIdeal L = (V.aevalNeIdeal L).pull π := rfl
  have hPull_3 : (V.aevalNeIdeal L).ChartMvPolynomialChartAtSourceData π e := ⟨fun x hx => hLinearMapEqBy.1 x hx.1, fun x hx => hLinearMapEqBy.2 x hx.1⟩
  obtain ⟨-, connectedComponentInInProof_2, -, -, -, hCover_8, -, -, -, -⟩ := l.cover 1 X X' (V.aevalNeIdeal L) π e hPull_24 hPull_3
  obtain ⟨-, -, -, -, hDegree_5⟩ := l.degree X (V.aevalNeIdeal L) hPull_24
  obtain ⟨-, hPosIdentity_7, hIsUnitEqBy_6, -, hDegreePull⟩ := l.degree X' ((V.pull π).aevalNeIdeal L) hCs
  obtain ⟨-, -, -, -, -, -, hDim_2, -, -⟩ := l.detIdentityZeroLeOne 1 X' ((V.pull π).aevalNeIdeal L) hCs
  set C := (V.pull π).aevalNeIdeal L with hCdef
  have hEvalIdentity_17 : C.ContinuousOnClosedBallCondition (κ ∘ π) := by rw [hC]; exact hCover_8 κ (hPull_20 κ hHBSubmoduleIdentity)
  have hLamEqBy_4 : C.ContinuousOnClosedBallCondition (aevalIdentity_4 y ∘ π) := by rw [hC]; exact hCover_8 _ (hPull_20 _ hAlgebraMapMemV)
  have hPull_8 : C.IsCoveringMapOnCondition θ' := hBInProof_2 hSubringMembership_5 hPullIdentity_13
  have hJC : C.LinearIndependentCondition fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := hSubringMembership_5 _ hPullIdentity_3
  have hLogIdentity_151 : C.IsCoveringMapOnCondition fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    hBHC l hCs (hBHC_2 l hCs (hBInProof_2 hSubringMembership_5 hPullEqBy_3)
      (subZero_2 l hCs hJC)) (subZero_2 l hCs (sumMembershipRange l hCs hDim_2 n))
  have hMulIdentity_152 : C.transcendentalEqFinrank (κ ∘ π) = e * V.sSupEvalIdentity κ := by
    rw [hC, (hDegree_5 κ (hPull_20 κ hHBSubmoduleIdentity)).2.2.2 X' π e hPull_3, hAlgebraMapEqBy_4]
  have hAevalIdentityIdentity_3 : C.transcendentalEqFinrank (aevalIdentity_4 y ∘ π) = e * V.sSupEvalIdentity (aevalIdentity_4 y) := by
    rw [hC, (hDegree_5 _ (hPull_20 _ hAlgebraMapMemV)).2.2.2 X' π e hPull_3, hFinrankIdentity_4]
  have hCardEqBy_39 : C.transcendentalEqFinrank (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    hIsUnitEqBy_6 (J ∘ π) (hSubringMembership_3 _ (hCover_10 J hPull_5)) fun z hz => hJ0Impl _ hz.1
  have hMulIdentity_80 : C.transcendentalEqFinrank C.α = e * V.asIdealEqP := by
    rw [hPosIdentity_7, hC, connectedComponentInInProof_2, hHUV_10]
    push_cast
    ring
  have hJt : C.ContinuousOnClosedBallCondition fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := hBSubmodule (subZero_2 l hCs hJC)
  have hαt : C.ContinuousOnClosedBallCondition ((n : ℝ) • C.α) :=
    hBSubmodule (subZero_2 l hCs (sumMembershipRange l hCs hDim_2 n))
  have hLogIdentity_156 : C.transcendentalEqFinrank (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.sSupEvalIdentity κ + e * n * V.asIdealEqP := by
    have h1 := ((hDegreePull _ (Submodule.sub_mem _ hEvalIdentity_17 hJt)).2.2.1 _ hJt).1
    have h2 := ((hDegreePull _ (Submodule.sub_mem _ hEvalIdentity_17 hJt)).2.2.1 _ hαt).1
    have h3 := (hDegreePull _ (hBSubmodule (subZero_2 l hCs hDim_2))).2.1 n
    rw [sub_add_cancel, hMulIdentity_152, hCardEqBy_39] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, hMulIdentity_80]
    linarith
  have hLe : C.Le θ' ((1 / (m : ℝ)) • (aevalIdentity_4 y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ aevalIdentity_4 y (π z) / m + K := (hIcoMembership z (hWU hz.1)).2
    calc θ' z ≤ aevalIdentity_4 y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (aevalIdentity_4 y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have hAevalIdentityEqBy_2 : C.transcendentalEqFinrank θ' ≤ e * V.sSupEvalIdentity (aevalIdentity_4 y) / m := by
    have h1 := ((hDegreePull _ (hBSubmodule hPull_8)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) hLamEqBy_4)).2 hLe
    rw [(hDegreePull _ hLamEqBy_4).2.1, hAevalIdentityIdentity_3] at h1
    calc C.transcendentalEqFinrank θ' ≤ 1 / (m : ℝ) * (e * V.sSupEvalIdentity (aevalIdentity_4 y)) := h1
      _ = e * V.sSupEvalIdentity (aevalIdentity_4 y) / m := by ring
  have hByIdentity_681 : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := hFinrankEqLeAbsSelf
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : aevalIdentity_4 y (π z) / m ≤ θ' z := (hIcoMembership z (hWU hz.1)).1
    have h2 : 0 ≤ (aevalIdentity_4 y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have hENNRealGt_2 : C.eNNRealLeMetric (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert hlocMon using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs hLogIdentity_151 hPull_8 hByIdentity_681 zero_le_one hENNRealGt_2
  rw [hLogIdentity_156] at hadj
  have key : (e : ℝ) * (n * V.asIdealEqP + (V.sSupEvalIdentity κ - 2 * V.sSupEvalIdentity (aevalIdentity_4 y) / m)) =
      e * V.sSupEvalIdentity κ + e * n * V.asIdealEqP - 2 * (e * V.sSupEvalIdentity (aevalIdentity_4 y) / m) := by ring
  rw [key]
  linarith

end Arithmetic.MilnorWood.VolumePositivity
