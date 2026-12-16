import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Filter

namespace Arithmetic.MilnorWood.VolumePositivity

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma sumMembershipRange (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {B : X → ℝ}
    (hB : U.LinearIndependentCondition B) (m : ℕ) : U.LinearIndependentCondition ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, haddImpl, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using haddImpl _ _ ih hB

private lemma hBHC_3 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition)
    {φ χ : X → ℝ} (hφ : U.IsCoveringMapOnCondition φ) (hχ : U.IsCoveringMapOnCondition χ) (m : ℕ) : U.IsCoveringMapOnCondition (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have haddImpl := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', haddImpl _ _ hB (sumMembershipRange hM hU hC m),
    haddImpl _ _ hB' (sumMembershipRange hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma hBSubmodule {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ} (h : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma hBInProof (hC : CoeffConditionAlgEquivCondition) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hV : U.CoeffCondition_4 V J) {φ : X → ℝ} (h : U.IsCoveringMapOnCondition φ) : V.IsCoveringMapOnCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, transcendentalAlgebraMap_9, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', transcendentalAlgebraMap_9 B hB, transcendentalAlgebraMap_9 B' hB', rfl⟩

private lemma subNonneg_2 (hH : TrdegFinrankCondition) {W : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hW : W.MvPolynomialEvalCondition) {φ ψ : X → ℝ}
    (hφ : W.ContinuousOnClosedBallCondition φ) (hψ : W.ContinuousOnClosedBallCondition ψ)
    (evalIdentity_510 : ∃ᶠ l in evalIdentity_9 n, (W.aevalNeIdeal l).transcendentalEqFinrank ψ ≤ 2 * (W.aevalNeIdeal l).transcendentalEqFinrank φ) :
    0 ≤ W.sSupEvalIdentity (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨hframesInProof, -⟩ := hH n X W hW
  have hφ' := hframesInProof φ hφ
  have hψ' := hframesInProof ψ hψ
  obtain ⟨l, hl, hlφ, hInfinitePlace_22⟩ := (evalIdentity_510.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.ContinuousOnClosedBallCondition ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, hInfinitePlace_22] at hl
  linarith

theorem hcoverInProof_2 : DualDualNumberCondition := by
  intro logHeightInProof_12 hToFrame finrankInProof_22 degInProof_3 degInProof_2 degInProof_4 n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, expInProof_162⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • maxLeRange y + U.α := ⟨_, rfl⟩
  obtain ⟨hSubmoduleIdentity_17, -, -, hHcover_4, hcover, -⟩ := degInProof_4 (n + 1) d X U y hU.1 hy
  have hDim_2 : U.LinearIndependentCondition U.α := (logHeightInProof_12.detIdentityZeroLeOne (n + 1) X U hU.1).2.2.2.2.2.2.1
  have hBlockTriangularEqBy : U.ContinuousOnClosedBallCondition L := hBSubmodule hL
  have hΛ : U.ContinuousOnClosedBallCondition Λ := by
    rw [expInProof_162]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hBlockTriangularEqBy (Submodule.smul_mem _ _ (Submodule.subset_span hSubmoduleIdentity_17)))
      (Submodule.subset_span hDim_2)
  obtain ⟨r, ξ, hDeg_3, hHcardHcomp, hDeg, hσ⟩ := degInProof_3 n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, hVpImpl, hχ, fIdentity, hdim⟩ := degInProof_2 n r X U ξ hU hDeg_3 hHcardHcomp
  have hV : V.IsConnectedCondition := (logHeightInProof_12.change (n + 1) X U V 1 hU hUV).1
  have hAddIdentity_186 : V.IsCoveringMapOnCondition (L + (μ : ℝ) • χ) :=
    hBHC_3 logHeightInProof_12.detIdentityZeroLeOne hV.1 (hBInProof logHeightInProof_12.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.ContinuousInjectiveCondition y := hHcover_4 V 1 hUV
    obtain ⟨hSubmoduleIdentity_16, -, -, -, hBGt_3, -⟩ := degInProof_4 (n + 1) d X V y hV.1 hyV
    have hβ : V.ContinuousOnClosedBallCondition (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • maxLeRange y) :=
      Submodule.sub_mem _ (hBSubmodule hAddIdentity_186) (Submodule.smul_mem _ _ (Submodule.subset_span hSubmoduleIdentity_16))
    have hNatDegreeMapOfLeadingCoeffNeZero : ∀ V' J, V.CoeffCondition_4 V' J → 0 ≤ V'.sSupEvalIdentity (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • maxLeRange y) := by
      intro V' J hVV'
      obtain ⟨hV', -, -, hHVHVV⟩ := logHeightInProof_12.change (n + 1) X V V' J hV hVV'
      have hyV' : V'.ContinuousInjectiveCondition y := (degInProof_4 (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J hVV'
      have hSumEqSumMem : V'.LinearIndependentCondition (maxLeRange y) := (degInProof_4 (n + 1) d X V' y hV'.1 hyV').1
      have hAddEqHVV : V'.IsCoveringMapOnCondition (L + (μ : ℝ) • χ) := hBInProof logHeightInProof_12.change hV hVV' hAddIdentity_186
      refine subNonneg_2 hToFrame hV'.1 (hBSubmodule hAddEqHVV) (Submodule.subset_span hSumEqSumMem) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' hyV' hAddEqHVV hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨hDeg_2, hDeg_4⟩ := hBGt_3 (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((logHeightInProof_12.detIdentityZeroLeOne (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (hBSubmodule hAddIdentity_186)).1.comp
          hDeg_2.continuousOn fun _ hz => hz
      rw [((hHVHVV _ ((E j).proj y) (E j).deg hDeg_4).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, listHeightLog⟩ := finrankInProof_22 n X V _ hV hβ (Or.inr hNatDegreeMapOfLeadingCoeffNeZero) 1 one_pos
    have hSubmoduleIdentity_22 : V.α = U.α := by
      funext x
      simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hVpImpl]
    have hfunImpl : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • maxLeRange y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [hSubmoduleIdentity_22, expInProof_162]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [hfunImpl] at hh
    obtain ⟨g, hg, hgf, hgvImpl⟩ := fIdentity ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg hgvImpl
    apply listHeightLog
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 hBlockTriangularEqBy
    have hd' : (dim ((U.pull ((E j).proj y)).isBoundedAtImInftyGtModularForm (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.asIdealEqP * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.integralIdentity (Λ + (μ : ℝ) • U.α) = U.integralIdentity (L - (1 / 2 : ℝ) • maxLeRange y + (μ + 1 : ℝ) • U.α) := by
      rw [expInProof_162, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at hDeg
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.asIdealEqP * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.integralIdentity (L - (1 / 2 : ℝ) • maxLeRange y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.asIdealEqP * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.asIdealEqP * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.integralIdentity (L - (1 / 2 : ℝ) • maxLeRange y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left hDeg h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end Arithmetic.MilnorWood.VolumePositivity
