import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core
open Hyperbolic (Space detIdentity)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma sumMembershipRange (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {B : X → ℝ}
    (hB : U.LinearIndependentCondition B) (k : ℕ) : U.LinearIndependentCondition ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, haddImpl, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact haddImpl _ _ ih hB

private lemma hBHC (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ}
    (hφ : U.IsCoveringMapOnCondition φ) (hψ : U.IsCoveringMapOnCondition ψ) : U.IsCoveringMapOnCondition (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, haddImpl, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', haddImpl _ _ hB hC, haddImpl _ _ hB' hC', by abel⟩

private lemma hBSmulSub (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.IsCoveringMapOnCondition φ) (k : ℕ) : U.IsCoveringMapOnCondition ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', sumMembershipRange hM hU hB k, sumMembershipRange hM hU hB' k,
    smul_sub _ _ _⟩

private lemma hBEqNatOrNeg (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.IsCoveringMapOnCondition φ) (k : ℤ) : U.IsCoveringMapOnCondition ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', sumMembershipRange hM hU hB j, sumMembershipRange hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, sumMembershipRange hM hU hB' j, sumMembershipRange hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma hBSubmodule {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ} (hφ : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma subZero_3 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {ψ κ : X → ℝ}
    (hψ : U.IsCoveringMapOnCondition ψ) (hκ : U.IsCoveringMapOnCondition κ) (v : ℤ × ℤ × ℤ) : U.IsCoveringMapOnCondition (U.normLeBoundedContinuousFunction ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.IsCoveringMapOnCondition U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact hBHC hM hU (hBHC hM hU (hBEqNatOrNeg hM hU hα' _)
    (hBEqNatOrNeg hM hU hψ _)) (hBEqNatOrNeg hM hU hκ _)

end Weights

private lemma mulIdentity_1236 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.normLeBoundedContinuousFunction ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.normLeBoundedContinuousFunction ψ κ v := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.normLeBoundedContinuousFunction, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma fwdDiffIdentity (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dimBound_20 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem coreLogBound : ValuationConditionFilterCondition_2 := by
  intro l logLeFinrank coreInProof_3 logBound_18 deep charZeroCharZeroOfInjectiveAlgebra_2 n m M X _ A U V ψ κ θ v hD xInProof_13 η hη
  obtain ⟨⟨J, hUV⟩, h, hh, listHeightLog⟩ := xInProof_13
  have hDimKerIdentity : U.IsConnectedCondition := hD.dimKer
  have hUs : U.MvPolynomialEvalCondition := hDimKerIdentity.1
  obtain ⟨-, -, -, -, -, mvPolynomialEval_44, hXIdentity_5, -, hPull_23⟩ := l.detIdentityZeroLeOne (n + 1) X U hUs
  obtain ⟨c, hPowBound_83, hConstantCoeffEqRescale⟩ := hD.free
  have hValueEqZero_28 : U.LinearIndependentCondition ((c : ℝ) • U.α) := sumMembershipRange l.detIdentityZeroLeOne hUs hXIdentity_5 c
  have hκ : U.IsCoveringMapOnCondition κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hPowBound_83, hValueEqZero_28, (add_sub_cancel_right _ _).symm⟩
  have hHdisc : U.IsCoveringMapOnCondition ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, hConstantCoeffEqRescale, hValueEqZero_28, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.ContinuousOnClosedBallCondition ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (hBSubmodule hHdisc)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have hCombIdentity : U.IsCoveringMapOnCondition (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) := subZero_3 l.detIdentityZeroLeOne hUs hHdisc hκ v
  obtain ⟨hSubtypeMk, hHVspanSizeDim, hSubmoduleIdentity_12, hPull_17⟩ := l.change (n + 1) X U V J hDimKerIdentity hUV
  have hVs : V.MvPolynomialEvalCondition := hSubtypeMk.1
  obtain ⟨-, -, -, -, -, -, hByIdentity_11, -, hPull_21⟩ := l.detIdentityZeroLeOne (n + 1) X V hVs
  obtain ⟨T, I, -, hPowEqPolynomial, hNormLeT_2, -⟩ := coreInProof_3.common (n + 1) X U V V J J hDimKerIdentity hUV hUV
  obtain ⟨-, -, hDerivInProof_2, hPull_13⟩ := l.change (n + 1) X V T I hSubtypeMk hNormLeT_2
  have algebraMapInProof_156 : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).isBoundedAtImInftyGtModularForm ((κ + ((i : ℕ) : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.integralIdentity (κ + ((i : ℕ) : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ hDimKerIdentity hD.bound hD.cocyclesInProof hψ
      (hBHC l.detIdentityZeroLeOne hUs hκ (hBSmulSub l.detIdentityZeroLeOne hUs hCombIdentity i)) η hη
  have branchInProof_26 := charZeroCharZeroOfInjectiveAlgebra_2 n X A U V J κ θ hDimKerIdentity hκ hD.boundary.1 hD.valuationIdentity_19 hD.finite hUV η hη
  obtain ⟨j, hdj, hFilterEventuallyAll⟩ := ((Filter.eventually_all.2 algebraMapInProof_156).and branchInProof_26).exists
  obtain ⟨hEPos, hLogBound_128, -⟩ := logBound_18 X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.ChartMvPolynomialChartAtSourceData π e := hLogBound_128 (n + 1) U
  obtain ⟨hHVmem, -, -, -, hPull_22⟩ := hPull_17 _ π e hcov
  obtain ⟨hHTdim, -, -, -, hTdim⟩ := hPull_13 _ π e hHVmem
  obtain ⟨hWs, hNatDegreeIdentity, -⟩ := l.cover (n + 1) X _ V π e hVs hHVmem
  have heImpl : (0 : ℝ) < e := by exact_mod_cast hEPos
  refine ⟨fun k => (((dim ((V.pull π).countableLeIntermediateField ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨hNeInProof, -, -, -, -, hLineIdentity⟩ := l.line n
    obtain ⟨-, -, -, -, -, hCommuteIdentity, -, -, -⟩ := l.detIdentityZeroLeOne (n + 1) _ (V.pull π) hWs
    have logMax_19 := logLeFinrank.saturationInProof_2 n _ (V.pull π) 0 hWs hCommuteIdentity
    obtain ⟨L, hL1Impl, hL2, hL3⟩ := (logMax_19.and ((hLineIdentity _ (V.pull π) hWs).and hFilterEventuallyAll)).exists
    obtain ⟨hCs, connectedComponentInInProof_2, -⟩ := hL2
    obtain ⟨-, -, -, -, -, hCz, -, -, -⟩ := l.detIdentityZeroLeOne 1 _ ((V.pull π).aevalNeIdeal L) hCs
    have hC0Impl : ((V.pull π).aevalNeIdeal L).transcendentalEqFinrank 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have hPull_9 := hL1Impl k hk
    simp only [zero_add] at hPull_9
    have hCardLeR := logLeFinrank.saturationInProof _ ((V.pull π).aevalNeIdeal L) 0 k hCs hCz hk
    simp only [zero_add] at hCardLeR
    rw [fwdDiffIdentity (fun i => (dim ((V.pull π).countableLeIntermediateField ((i : ℝ) • (V.pull π).α)) : ℤ)), hPull_9,
      Int.cast_natCast, hCardLeR, hC0Impl, connectedComponentInInProof_2, hNatDegreeIdentity, le_div_iff₀ heImpl]
    have hPull_2 := hL3
    push_cast at hPull_2 ⊢
    nlinarith
  · intro k hk
    have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have hPull_6 : V.LinearIndependentCondition U.α := hHVspanSizeDim _ hXIdentity_5
    have hφ : V.ContinuousOnClosedBallCondition (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span hByIdentity_11) (Submodule.smul_mem _ t (Submodule.subset_span hPull_6))
    have hsecImpl := (coreInProof_3.mulNePow n X V hSubtypeMk).2.2 U.α hPull_6 t
    have hhom := (coreInProof_3.diamondInProof n X V _ hSubtypeMk hφ).2.1 k hk0Impl
    have hSubmoduleIdentity_9 := (coreInProof_3.diamondInProof_4 n X V T I _ hSubtypeMk hNormLeT_2 (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have hPull : T.α = U.α := by
      funext x
      simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hPowEqPolynomial]
    have hSubmoduleIdentity_18 : V.ContinuousOnClosedBallCondition ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hByIdentity_11)
    have hlowerEq := coreInProof_3.lowerBound n e X _ T π ((k : ℝ) • V.α) (hNormLeT_2.1) hHTdim (hDerivInProof_2 _ hSubmoduleIdentity_18)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((hPull_21 _ hSubmoduleIdentity_18).1.comp hHVmem.1.continuousOn fun _ hx => hx)
    rw [(hTdim _ hcont).2.2.1] at hlowerEq
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [hPull, smul_add, smul_smul, ht, mul_div_cancel₀ _ hk0Impl.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, hSubmoduleIdentity_9, hhom] at hlowerEq
    have key : (k : ℝ) ^ (n + 1) * (V.asIdealEqP + t * ((n + 1) * V.sSupEvalIdentity U.α)) =
        (k : ℝ) ^ (n + 1) * V.asIdealEqP - (2 * n + 4) * k ^ n * ((n + 1) * V.sSupEvalIdentity U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have hpowImpl : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ heImpl, ← key]
    have := mul_le_mul_of_nonneg_left hsecImpl hpowImpl
    have hdim : (((V.pull π).countableLeIntermediateField (((k : ℝ) • V.α) ∘ π))) = (V.pull π).countableLeIntermediateField ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at hlowerEq
    nlinarith
  · intro k hKLtM
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have hHBSubmoduleIdentity_2 : U.ContinuousOnClosedBallCondition (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) := hBSubmodule hCombIdentity
    have hSubmoduleIdentity_18 : V.ContinuousOnClosedBallCondition ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hByIdentity_11)
    have hβ : V.ContinuousOnClosedBallCondition (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (hSubmoduleIdentity_12 _ hHBSubmoduleIdentity_2) (Submodule.subset_span hByIdentity_11)
    have hmul := (coreInProof_3.diamondInProof_3 (n + 1) X _ V π e ((k : ℝ) • V.α) (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v - V.α) h k hSubtypeMk
      hHVmem hSubmoduleIdentity_18 hβ hh listHeightLog).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((hPull_23 _ (Submodule.smul_mem _ _ hHBSubmoduleIdentity_2)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(hPull_22 _ hcont).2.2.1] at hmul
    have hsub := hD.rangeMemNonunits ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [mulIdentity_1236] at hsub
    obtain ⟨hCover_14, -, -, -, -, hCover_12, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have hByIdentity_42 : U.ContinuousOnClosedBallCondition (κ + (k : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (hBSubmodule hκ) (Submodule.smul_mem _ _ hHBSubmoduleIdentity_2)
    have := ((l.sliceInProof (n + 1) _ (U.pull π) hCover_14).2 _ (hCover_12 _ hByIdentity_42)).2.1
    have hle : dim ((V.pull π).countableLeIntermediateField ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).isBoundedAtImInftyGtModularForm ((κ + (k : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (dimBound_20 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).countableLeIntermediateField ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.integralIdentity (κ + (k : ℝ) • U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ heImpl]
    linarith

end Arithmetic.MilnorWood.Core
