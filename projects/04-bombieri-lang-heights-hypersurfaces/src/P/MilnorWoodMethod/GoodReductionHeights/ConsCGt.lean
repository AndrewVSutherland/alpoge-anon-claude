import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Arithmetic.MilnorWood.Cone
open Hyperbolic (detIdentity)

private lemma isEvenlyCoveredToIsEvenlyCovered {X : Type} [TopologicalSpace X] {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma cGt_2 {X : Type} [TopologicalSpace X] {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℂ) :
    U.MvPolynomialEvalCondition_3 fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma arithmeticNonneg_8 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ Arithmetic.MilnorWood.sNeMass W x := by
  simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
  positivity

private lemma mulBoundInProof_171 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.eNNRealLeMetric g ≤ K * U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  calc ∫⁻ ξ, ∑' x : U.detLogIff ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.detLogIff ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.detLogIff ξ, g' x := lintegral_const_mul' _ _ hK

private lemma eNNRealBound_4 {k m : ℕ} (hk : 0 < k) {C₁ C ofRealInProof_13 s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {subgroupRingAut hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * ofRealInProof_13)) :
    ‖subgroupRingAut * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ofRealInProof_13 + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖subgroupRingAut‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have subalgebraInProof_119 : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases rEqZero : fx = 0
  · by_cases hF0 : subgroupRingAut = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [rEqZero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 rEqZero) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖subgroupRingAut * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ofRealInProof_13 + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖subgroupRingAut * hx ^ m‖ ^ 2 * Real.exp (-(ofRealInProof_13 + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖subgroupRingAut * hx ^ m‖ ^ 2), subalgebraInProof_119]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖subgroupRingAut‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖subgroupRingAut‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖subgroupRingAut‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, subalgebraInProof_119 subgroupRingAut]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-ofRealInProof_13) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp ofRealInProof_13 := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * ofRealInProof_13)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp ofRealInProof_13 := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp ofRealInProof_13) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖subgroupRingAut * hx ^ m‖ ^ 2 * Real.exp (-(ofRealInProof_13 + m * Real.log (1 + s))) =
      ‖subgroupRingAut‖ ^ 2 * (Real.exp (-ofRealInProof_13) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖subgroupRingAut‖ ^ 2 * (Real.exp (-ofRealInProof_13) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖subgroupRingAut‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem consCGt : SubalgebraConditionCondition_13 := by
  intro h n r X _ U y b Λ hU hy hind hΛ hNInProof_4
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have hInrIdentity_10 : ∀ i, U.MvPolynomialEvalCondition_3 (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using cGt_2 U 1
    · simpa [W] using hy j
  have hIndepIdentity_14 : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have hSqrtIdentity_4 : ∀ x, Arithmetic.MilnorWood.sNeMass W x = 1 + Arithmetic.MilnorWood.sNeMass y x := by
    intro x
    simp [Arithmetic.MilnorWood.sNeMass, detIdentity, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, hSubmoduleIdentity_9, hInrIdentity_8, hOfReal_11⟩ :=
    h.bGt.spanBound_3 n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU hInrIdentity_10 hIndepIdentity_14
  obtain ⟨-, -, -, hcov⟩ := h.bGt.change n X U V J hU hSubmoduleIdentity_9
  obtain ⟨hCovers, ⟨x₁, hx₁⟩, ⟨h', hByIdentity_60, hVeqImpl, -⟩, hBGtIdentity_5, -, hJImpl, -⟩ := hSubmoduleIdentity_9
  obtain ⟨-, reflInProof_11, -, -, hadj⟩ := hcov X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  obtain ⟨-, -, -, -, -, hcont, hdenseImpl, -⟩ := h.bGt.fderivIdentity_2 n X U hU.1
  obtain ⟨k, hk, f, ⟨hPull_16, hToFinset_2, C₁, hfC⟩, rEqZero⟩ := hNInProof_4
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra hNeInProof
    simp only [not_exists, not_and, not_not] at hNeInProof
    refine rEqZero (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [hNeInProof x hx, hToFinset_2 x hx]
  have hHxUIdentity : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [hVeqImpl] at hx₁; exact hx₁
  obtain ⟨x₀, hOfReal_6, hOfReal_13⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have hclImpl := (hdenseImpl hU.2.isPreconnected f hPull_16 hfne).1 hHxUIdentity.1
    have := mem_closure_iff_nhdsWithin_neBot.1 hclImpl
    have logHeightLeFinrank : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' hByIdentity_60.1 x₁ hHxUIdentity.1) hHxUIdentity.2)
    obtain ⟨x₀, hx₀, hValueNeZero_42⟩ := (logHeightLeFinrank.and self_mem_nhdsWithin).exists
    exact ⟨x₀, hValueNeZero_42, hx₀⟩
  have hMemFilterIdentity_2 : x₀ ∈ V.Ω := by rw [hVeqImpl]; exact ⟨hOfReal_6.1, hOfReal_13⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have hArithmeticEqNorm : ∀ x, Arithmetic.MilnorWood.sNeMass (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [Arithmetic.MilnorWood.sNeMass, detIdentity]
  obtain ⟨F, ⟨hOfReal_10, hOfReal_12, hAddLeNNReal⟩, hF1Impl, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ hCovers (fun _ => reflInProof_11 f hPull_16) (by positivity) x₀ hMemFilterIdentity_2
      (by rw [hArithmeticEqNorm]; exact pow_pos (norm_pos_iff.2 hOfReal_6.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + Arithmetic.MilnorWood.sNeMass y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => Arithmetic.MilnorWood.sNeMass y x) U.Ω := by
      simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [arithmeticNonneg_8 y x] : (0 : ℝ) < 1 + Arithmetic.MilnorWood.sNeMass y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have hEquivFunIdentity : G ∈ V.countableLeIntermediateField φ := by
    refine ⟨fun O σ hs => (hOfReal_10 O σ hs).mul (((hBGtIdentity_5 hh hInrIdentity_8).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, hOfReal_12 x hx], ?_⟩
    refine lt_of_le_of_lt (mulBoundInProof_171 V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAddLeNNReal)
    obtain ⟨-, -, hN⟩ := hOfReal_11 x hx
    have hxU : x ∈ U.Ω := by rw [hVeqImpl] at hx; exact hx.1
    have hs0 := arithmeticNonneg_8 y x
    have hN' : ‖hh x‖ ^ 2 * (1 + detIdentity (V.p x)) ≤ max C 1 * (1 + Arithmetic.MilnorWood.sNeMass y x) := by
      rw [hSqrtIdentity_4] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := eNNRealBound_4 (m := n + 1) (subgroupRingAut := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [detIdentity]; positivity) hN' (hf' x hxU)
    simp only [SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity, hArithmeticEqNorm]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, hDerivativeIdentity_2⟩ := (hadj φ hφc).1 G hEquivFunIdentity
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := hDerivativeIdentity_2 x₀ hMemFilterIdentity_2
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, hF1Impl, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((hOfReal_11 x₀ hMemFilterIdentity_2).1)) (hJImpl x₀ hMemFilterIdentity_2) this.symm

end Arithmetic.MilnorWood.Cone
