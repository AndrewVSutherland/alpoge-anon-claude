import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Filter Set Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

private theorem hBSubmodule {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {L : X → ℝ}
    (hL : U.IsCoveringMapOnCondition L) : U.ContinuousOnClosedBallCondition L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem expLeNorm_4 (bGt : ModelCondition) {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    {L : X → ℝ} {K K' : Set (Space n)} {C₀ C₁ c : ℝ} (hU : U.IsConnectedCondition) (hL : U.IsCoveringMapOnCondition L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.ChartMvPolynomialChartAtSourceData π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).detLogIff ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (carrierInProof_25 : ∀ (X : Type) [TopologicalSpace X] (U' : SpaceMvPolynomialIsCoveringMapOnData X n) (V : Submodule ℂ (X → ℂ)), U'.MvPolynomialEvalCondition →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.OpensDifferentiableAtToMulData f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.detLogIff ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.asIdealEqP * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.ChartMvPolynomialChartAtSourceData π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π))) :
    ∃ f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.asIdealEqP * ‖f w‖ ^ 2 := by
  have hcov := bGt.cover n X X' U π e hU.1 hπ
  have hPullIdentity : (U.pull π).MvPolynomialEvalCondition := hcov.1
  have primeFactorsInProof_6 : (U.pull π).ContinuousOnClosedBallCondition (L ∘ π) := hcov.2.2.2.2.2.1 L (hBSubmodule hL)
  have hfin := ((bGt.sliceInProof n X' (U.pull π) hPullIdentity).2 (L ∘ π) primeFactorsInProof_6).2.1
  have hspanImpl := (bGt.mass n X' (U.pull π) hPullIdentity).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π) := fun f hf => (Set.ext_iff.1 hspanImpl f).1 hf
  have hzeroImpl : ∀ f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf hvan
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have hAdjoinMembership_2 : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [hvan z hz.1 hAdjoinMembership_2])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, hfVImpl, hK1, w, hw, hHrankPull, hrank⟩ := carrierInProof_25 X' (U.pull π) V hPullIdentity rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, hzeroImpl f (hmem f hf)⟩
  have hfb := hmem f hfVImpl
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, hHrankPull, ?_⟩
  have hdegImpl : ((U.pull π).asIdealEqP : ℝ) = e * U.asIdealEqP := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.asIdealEqP * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).asIdealEqP * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.asIdealEqP * ‖f w‖ ^ 2) := by rw [hdegImpl]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem hboundCharZero : ArithmeticHyperbolicCondition_28 := by
  intro bGt hdiscInProof_3 hPolynomialIdentity_2 dualInProof_81 subfieldInProof_129 n d A X Z bGtInstA bGtInstA_2 instA U y π ι L c hU hy hinj hpullImpl hL hc evalIdentity_510
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := hPolynomialIdentity_2 n X U L hU hL
  obtain ⟨K', C₁, hK', carrierInProof_25⟩ := dualInProof_81 n U.Δ K hK
  have hcover : ∀ j, U.ChartMvPolynomialChartAtSourceData ((A.F j).proj y) (A.F j).deg := fun j => (hdiscInProof_3 d X y hy hinj).1 (A.F j) n U
  have hsecImpl : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.asIdealEqP * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        expLeNorm_4 bGt hU hL hbound carrierInProof_25 (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb quotientInProof_6 quotientInProof_5 using hsecImpl
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (hpullImpl.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have hIsLocalRingEqBy_2 : MatrixSquareAlternatingBlockData A.G π U.Ω :=
    { covering := fun x _ => hpullImpl.1.covering x (mem_univ x)
      cont := hpullImpl.1.cont
      inv := hpullImpl.1.inv
      surj := fun x _ => hpullImpl.1.surj x (mem_univ x)
      trans := fun z z' _ h => hpullImpl.1.trans z z' (mem_univ _) h }
  have hContinuousEqContinuousOnUniv : Continuous π := continuousOn_univ.1 (by simpa using hpullImpl.1.covering.continuousOn)
  have hContinuousOnIdentity_3 : ContinuousOn L U.Ω :=
    ((bGt.detIdentityZeroLeOne n X U hU.1).2.2.2.2.2.2.2.2 L (hBSubmodule hL)).1
  have t2SpaceInProof_4 : ∀ j, (U.pull π).OpensDifferentiableAtToMulData (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (hContinuousEqContinuousOnUniv.prodMk ((A.quotient j).1.comp hpullImpl.2.1)).subtype_mk (hq j)
    have circleMapInProof_4 : (U.pull ((A.F j).proj y)).IsOpenDifferentiableOnCondition O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) circleMapInProof_4
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have pairInProof_27 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 pairInProof_27] with j hj k z hz
    have hInjOnEqBy : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra hNeInProof
      refine hj (g, g') (Finset.mk_mem_product hg hg') hNeInProof ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [hpullImpl.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact hpullImpl.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) hInjOnEqBy).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := quotientInProof_6 j (π z) hz _ hB
  have hM : 0 < C₁ * U.asIdealEqP := by
    obtain ⟨j, hj⟩ := evalIdentity_510.exists
    obtain ⟨w, -, -, hw⟩ := quotientInProof_5 j hj
    by_contra hneg
    have : C₁ * U.asIdealEqP * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.asIdealEqP)) := Real.sqrt_pos.2 (div_pos hc hM)
  have expInProof_151 : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.asIdealEqP)) ≤ ‖s j z‖ := by
    refine evalIdentity_510.mono fun j hj => ?_
    obtain ⟨w, hConnectedComponentIn_6, hwK, hwc⟩ := quotientInProof_5 j hj
    obtain ⟨z₀, hz₀⟩ := hpullImpl.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have hqe : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, hpullImpl.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [hpullImpl.2.2.2 z₀]; exact hinj _) hqe
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (hpullImpl.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [hpullImpl.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [hpullImpl.1.inv]; rw [hz₀]; exact hConnectedComponentIn_6
    · rw [hpullImpl.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.asIdealEqP)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.asIdealEqP) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact subfieldInProof_129 n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.asIdealEqP))) s hU.1 hIsLocalRingEqBy_2 hContinuousOnIdentity_3 hK' hc' t2SpaceInProof_4
    hsum expInProof_151

end Arithmetic.MilnorWood.Order
