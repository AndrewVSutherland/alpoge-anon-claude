import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Filter

namespace Arithmetic.MilnorWood.Core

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

private lemma arithmeticCore_3 (hC : CoeffConditionAlgEquivCondition) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hV : U.CoeffCondition_4 V J) {φ : X → ℝ} (h : U.ContinuousOnClosedBallCondition φ) : V.ContinuousOnClosedBallCondition φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma sepSubsetSubset {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hV : U.CoeffCondition_4 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, mvPowerSeriesPderiv, -⟩, -⟩ := hV
  rw [mvPowerSeriesPderiv]
  exact fun x hx => hx.1

private lemma mvPolynomialEvalXGt_2 (hM : TopologicalSpaceMvPolynomial) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hU : U.MvPolynomialEvalCondition)
    (hV : U.CoeffCondition_4 V J) (l : Fin n) : V.MvPolynomialEvalCondition_3 fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma subNonneg_2 (hH : VolumePositivity.TrdegFinrankCondition) {W : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hW : W.MvPolynomialEvalCondition) {φ ψ : X → ℝ}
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
  intro logHeightInProof_12 hE primeCharP degInProof_3 degInProof_2 n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht interInProof η hη
  obtain ⟨Λ, expInProof_162⟩ : ∃ Λ : A.GenElimCondition i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have hDim_2 : W.LinearIndependentCondition W.α := (logHeightInProof_12.detIdentityZeroLeOne (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have hBlockTriangularEqBy : W.ContinuousOnClosedBallCondition L := hBSubmodule hL
  have hΛ : W.ContinuousOnClosedBallCondition Λ := by
    rw [expInProof_162]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hBlockTriangularEqBy (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span hDim_2))
  obtain ⟨r, x, hInjectiveEqBy_20, hxW, hDeg, hσ⟩ := degInProof_3 n c μ t _ W Λ hW hΛ hμ ht interInProof
  obtain ⟨V, χ, hWV, hVpImpl, hχ, fIdentity, hdim⟩ := degInProof_2 n r _ W x hW hInjectiveEqBy_20 hxW
  have hV : V.IsConnectedCondition := (logHeightInProof_12.change (n + 1) _ W V 1 hW hWV).1
  have hAddIdentity_186 : V.IsCoveringMapOnCondition (L + (μ : ℝ) • χ) :=
    hBHC_3 logHeightInProof_12.detIdentityZeroLeOne hV.1 (hBInProof logHeightInProof_12.change hW hWV hL) hχ μ
  have hPolynomialIdentityIdentity_14 : ∀ j (h : i ≤ j), W.ChartMvPolynomialChartAtSourceData (A.polynomialIdentity_2 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((primeCharP X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ A.polynomialIdentity_2 h)) : ℝ)
  · exfalso
    have hSubmoduleIdentity_16 : V.ContinuousOnClosedBallCondition (ψ ∘ A.proj i) := arithmeticCore_3 logHeightInProof_12.change hW hWV hψ
    have hβ : V.ContinuousOnClosedBallCondition (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (hBSubmodule hAddIdentity_186) (Submodule.smul_mem _ _ hSubmoduleIdentity_16)
    have injectiveIndex_3 : 0 < (A.N i).index := (primeCharP X A i).1
    have hNatDegreeMapOfLeadingCoeffNeZero : ∀ V' J, V.CoeffCondition_4 V' J → 0 ≤ V'.sSupEvalIdentity (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J hVV'
      obtain ⟨hV', -, -, hHVHVV⟩ := logHeightInProof_12.change (n + 1) _ V V' J hV hVV'
      have hAddEqHVV : V'.IsCoveringMapOnCondition (L + (μ : ℝ) • χ) := hBInProof logHeightInProof_12.change hV hVV' hAddIdentity_186
      have hSumEqSumMem : V'.ContinuousOnClosedBallCondition (ψ ∘ A.proj i) := arithmeticCore_3 logHeightInProof_12.change hV hVV' hSubmoduleIdentity_16
      refine subNonneg_2 hE.hMap_25 hV'.1 (hBSubmodule hAddEqHVV) hSumEqSumMem ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (sepSubsetSubset hWV (sepSubsetSubset hVV' hy))
      have hmodImpl : ∀ l, V'.MvPolynomialEvalCondition_3 fun y => U.p (A.proj i y) l := by
        intro l
        have h := mvPolynomialEvalXGt_2 logHeightInProof_12.detIdentityZeroLeOne hV.1 hVV' l
        simpa [hVpImpl, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps hmodImpl hAddEqHVV (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have hPolynomialIdentityIdentity_23 : V.ChartMvPolynomialChartAtSourceData (A.polynomialIdentity_2 h) ((A.N j).relIndex (A.N i)) :=
        ((logHeightInProof_12.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.polynomialIdentity_2 h) _ (hPolynomialIdentityIdentity_14 j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.polynomialIdentity_2 h) (A.polynomialIdentity_2 h ⁻¹' V.Ω) :=
        ((logHeightInProof_12.detIdentityZeroLeOne (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (hBSubmodule hAddIdentity_186)).1.comp
          ((primeCharP X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((hHVHVV _ (A.polynomialIdentity_2 h) _ hPolynomialIdentityIdentity_23).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr hNatDegreeMapOfLeadingCoeffNeZero) (1 / t) (by positivity)
    have hSubmoduleIdentity_22 : V.α = W.α := by
      funext y
      simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hVpImpl]
    have hfunImpl : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [hSubmoduleIdentity_22, expInProof_162]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [hfunImpl] at hg
    obtain ⟨g', hg', hgg', hvan⟩ := fIdentity ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have hHgIdentity : g' = 0 := hσ k hk g' hg' hvan
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, hHgIdentity]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ A.polynomialIdentity_2 h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.GenElimCondition j) (A.polynomialIdentity_2 h) ((A.N j).relIndex (A.N i)) μ L (hPolynomialIdentityIdentity_14 j h) hBlockTriangularEqBy
    have hd' : (dim ((W.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm (L ∘ A.polynomialIdentity_2 h)) : ℝ) ≤
        dim ((V.pull (A.polynomialIdentity_2 h)).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • χ) ∘ A.polynomialIdentity_2 h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.integralIdentity (Λ + (c / t : ℝ) • W.α) =
        W.integralIdentity (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [expInProof_162]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at hDeg
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.integralIdentity (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.integralIdentity (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end Arithmetic.MilnorWood.Core
