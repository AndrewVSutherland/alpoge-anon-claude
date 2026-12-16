import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.RootMonodromy

private theorem aEqB_23 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : LogCondition_2 σ φ a) (hb : LogCondition_2 σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have differentiableOnEqExp : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have hform : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [hform]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', hslImpl⟩ :=
    (hc.and (hc'.and (differentiableOnEqExp.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have hAbsNonnegIdentity_4 : 0 ≤ c' := (abs_nonneg _).trans hs'
  set L := Real.log (‖s‖ ^ 2)
  have hdiff : |(a - b) * L| ≤ c + c' := by
    have hsplit : (a - b) * L = (φ (σ s) - b * L) - (φ (σ s) - a * L) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at hdiff
  have hL : (c + c' + 1) / |a - b| ≤ |L| := by
    have := neg_abs_le L
    linarith
  rw [div_le_iff₀ hpos] at hL
  nlinarith

private theorem notArithmeticGeneratorsCondition {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.PowerSeriesCoeffCondition σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem isCoveringMapOnUniv {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def mulActionInProof_3 (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def towerConstants_11 (X : Type) [TopologicalSpace X] : TowerConstantsImpl X where
  G := Unit
  Z := X
  act := mulActionInProof_3 X
  π := id
  principal := by
    let := mulActionInProof_3 X
    exact
      { covering := isCoveringMapOnUniv
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  aevalEqValuationSubring := mulActionInProof_3 Unit
  t₀ := ()
  c _ _ := 0
  isDiag := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.arithmeticOrder_2], fun _ _ _ _ => by simp; positivity⟩
  matrixCastMulEq _ _ _ := rfl

theorem factorialHgood_2 : FrameConditionCondition_5 := by
  intro nestedInProof_14 frameCondition nestedInProof_13 nestedInProof_11 infinityInProof_4 infinityInProof_5 n k d X _ U y ψ θ hk factorialInProof_2 mvPowerSeriesPderiv hy hgood
    hCellIdentity_4
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨towerConstants_11 X, fun σ _ hσ _ => (notArithmeticGeneratorsCondition hempty σ hσ).elim,
      fun σ _ hσ _ => (notArithmeticGeneratorsCondition hempty σ hσ).elim⟩
  choose ε hε using fun u => nestedInProof_13 k d (nestedInProof_14 (d + 2)).some (frameCondition k (d + 2) hk).some u hk
  let Q : SchemeBranchSmoothCurveIntegralData k (d + 2) := ⟨(nestedInProof_14 (d + 2)).some, (frameCondition k (d + 2) hk).some, ε, hε, hk, factorialInProof_2⟩
  let fieldEqCorollaries : X → ValuationCondition k (d + 2) := fun x => ⟨y x, hgood x⟩
  have hContinuousEqSubtypeMk : Continuous fieldEqCorollaries := hy.subtype_mk _
  obtain ⟨A, Ω, hByIdentity_22, flagInProof⟩ := infinityInProof_4 k d Q (fieldEqCorollaries x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ fieldEqCorollaries ⁻¹' Ω := mvPowerSeriesPderiv.subset_isClopen (flagInProof.1.preimage hContinuousEqSubtypeMk) ⟨x₀, hx₀, hByIdentity_22⟩
  have hmono := infinityInProof_5 k d Q A Ω ⟨0, hk⟩ flagInProof
  obtain ⟨A', hA'⟩ := nestedInProof_11 (ValuationCondition k (d + 2)) X A fieldEqCorollaries hContinuousEqSubtypeMk
  have lmulCharpoly_4 : ∀ σ, U.PowerSeriesCoeffCondition σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (fieldEqCorollaries ∘ σ) s ∧ (fieldEqCorollaries ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨hContinuousEqSubtypeMk.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, hmodImpl, hcusp, hψ, -⟩ := hCellIdentity_4 σ hσ
    rw [aEqB_23 ha hψ]
    exact (hA' σ).1 _ (hmono (fieldEqCorollaries ∘ σ) N e u (lmulCharpoly_4 σ hσ) hmodImpl hcusp).1
  · obtain ⟨N, e, u, hmodImpl, hcusp, -, hθ⟩ := hCellIdentity_4 σ hσ
    have hiff : (e = 0 ∧ (u 0).SubMatrixLowRelEqCases) ↔ a = 0 :=
      hθ.symm.trans ⟨fun h0 => aEqB_23 ha h0, fun h => h ▸ ha⟩
    have hpullImpl := (hA' σ).2 _ (hmono (fieldEqCorollaries ∘ σ) N e u (lmulCharpoly_4 σ hσ) hmodImpl hcusp).2
    rwa [hiff] at hpullImpl

end Arithmetic.MilnorWood.RootMonodromy
