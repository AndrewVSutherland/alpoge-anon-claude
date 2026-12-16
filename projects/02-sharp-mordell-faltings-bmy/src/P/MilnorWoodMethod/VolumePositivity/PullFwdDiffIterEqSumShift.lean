import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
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

private lemma subZero_4 (hM : TopologicalSpaceMvPolynomial) {d : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {y : X → Space d}
    {κ : X → ℝ} (hψ : U.LinearIndependentCondition (maxLeRange y)) (hκ : U.IsCoveringMapOnCondition κ) (v : ℤ × ℤ × ℤ) : U.IsCoveringMapOnCondition (U.gramEqDet y κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.IsCoveringMapOnCondition U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  have hψ' : U.IsCoveringMapOnCondition (maxLeRange y) := ⟨maxLeRange y, 0, hψ, hz, (sub_zero _).symm⟩
  exact hBHC hM hU (hBHC hM hU (hBEqNatOrNeg hM hU hα' _)
    (hBEqNatOrNeg hM hU hψ' _)) (hBEqNatOrNeg hM hU hκ _)

end Weights

private lemma mulIdentity_1336 {X : Type} {n d : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : X → Space d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) (m : ℕ) :
    U.gramEqDet y κ ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) = (m : ℝ) • U.gramEqDet y κ v := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.gramEqDet, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]


private lemma fwdDiffIdentity (f : ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    (fwdDiff 1)^[n] (fun k => (f k : ℝ) / c) m = (((fwdDiff 1)^[n] f m : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dimBound_20 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem coreInProof_39 : PositivityCountCondition := by
  intro l logLeFinrank common diamondInProof_3 diamondInProof diamondInProof_4 mulNePow lowerBound diamondInProof_7 deep charZeroCharZeroOfInjectiveAlgebra_2 n d M X _ U V y κ v
    hD xInProof_13 η hη
  obtain ⟨hDimKerIdentity, hopen, elimInProof_171, ⟨b, hind⟩, hcan⟩ := hD
  obtain ⟨⟨J, hUV⟩, h, hh, listHeightLog⟩ := xInProof_13
  have hUs : U.MvPolynomialEvalCondition := hDimKerIdentity.1
  obtain ⟨-, -, -, -, -, mvPolynomialEval_44, hXIdentity_5, -, hPull_23⟩ := l.detIdentityZeroLeOne (n + 1) X U hUs
  obtain ⟨hψ, -⟩ := diamondInProof_7 (n + 1) d X U y hUs elimInProof_171
  have hκ : U.IsCoveringMapOnCondition κ := by
    obtain ⟨c, hc⟩ := hcan.free
    exact ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hc, sumMembershipRange l.detIdentityZeroLeOne hUs hXIdentity_5 c,
      (add_sub_cancel_right _ _).symm⟩
  have hCombIdentity : U.IsCoveringMapOnCondition (U.gramEqDet y κ v) := subZero_4 l.detIdentityZeroLeOne hUs hψ hκ v
  obtain ⟨hSubtypeMk, hHVspanSizeDim, hSubmoduleIdentity_12, hPull_17⟩ := l.change (n + 1) X U V J hDimKerIdentity hUV
  have hVs : V.MvPolynomialEvalCondition := hSubtypeMk.1
  obtain ⟨-, -, -, -, -, -, hByIdentity_11, -, hPull_21⟩ := l.detIdentityZeroLeOne (n + 1) X V hVs
  obtain ⟨T, I, -, hPowEqPolynomial, hNormLeT_2, -⟩ := common (n + 1) X U V V J J hDimKerIdentity hUV hUV
  obtain ⟨-, -, hDerivInProof_2, hPull_13⟩ := l.change (n + 1) X V T I hSubtypeMk hNormLeT_2
  set g := V.sSupEvalIdentity (aevalIdentity_4 y)
  obtain ⟨X', _, π, e, m', he, hm', hcov, hlift, hroots, algebraMapInProof_156⟩ :=
    deep n d ⌈2 * |g| / η⌉₊ X (Fin (M + 1)) U y b (fun i => κ + ((i : ℕ) : ℝ) • U.gramEqDet y κ v) hDimKerIdentity hopen elimInProof_171
      hind (fun i => hBHC l.detIdentityZeroLeOne hUs hκ (hBSmulSub l.detIdentityZeroLeOne hUs hCombIdentity i)) η hη
  obtain ⟨hHVmem, -, -, -, hPull_22⟩ := hPull_17 X' π e hcov
  obtain ⟨hHTdim, -, -, -, hTdim⟩ := hPull_13 X' π e hHVmem
  obtain ⟨hWs, hNatDegreeIdentity, -⟩ := l.cover (n + 1) X X' V π e hVs hHVmem
  have heImpl : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨fun m => (((dim ((V.pull π).countableLeIntermediateField ((m : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨hNeInProof, -, -, -, -, hLineIdentity⟩ := l.line n
    obtain ⟨-, -, -, -, -, hCommuteIdentity, -, -, -⟩ := l.detIdentityZeroLeOne (n + 1) X' (V.pull π) hWs
    have logMax_19 := logLeFinrank.saturationInProof_2 n X' (V.pull π) 0 hWs hCommuteIdentity
    have branchInProof_26 := charZeroCharZeroOfInjectiveAlgebra_2 n d m' e X X' U V J y κ π hDimKerIdentity elimInProof_171 hκ hcan.finite hUV hcov (by omega) hroots
    obtain ⟨L, hL1Impl, hL2, hL3⟩ := (logMax_19.and ((hLineIdentity X' (V.pull π) hWs).and branchInProof_26)).exists
    obtain ⟨hCs, connectedComponentInInProof_2, -⟩ := hL2
    obtain ⟨-, -, -, -, -, hCz, -, -, -⟩ := l.detIdentityZeroLeOne 1 X' ((V.pull π).aevalNeIdeal L) hCs
    have hC0Impl : ((V.pull π).aevalNeIdeal L).transcendentalEqFinrank 0 = 0 := by
      have := ((l.degree X' _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    have hMulEqBy_224 : 2 * g / m' ≤ η := by
      have hPderivIdentity : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have h1 : 2 * |g| / η < m' := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm')
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ hPderivIdentity]
      nlinarith [le_abs_self g]
    intro m hm
    have hPull_10 := hL1Impl m hm
    simp only [zero_add] at hPull_10
    have hCardLeR := logLeFinrank.saturationInProof X' ((V.pull π).aevalNeIdeal L) 0 m hCs hCz hm
    simp only [zero_add] at hCardLeR
    rw [fwdDiffIdentity (fun k => (dim ((V.pull π).countableLeIntermediateField ((k : ℝ) • (V.pull π).α)) : ℤ)), hPull_10,
      Int.cast_natCast, hCardLeR, hC0Impl, connectedComponentInInProof_2, hNatDegreeIdentity, le_div_iff₀ heImpl]
    have hPull_2 := hL3
    push_cast at hPull_2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hMulEqBy_224 heImpl.le]
  · intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set t : ℝ := -(2 * n + 4) / m with ht
    have hPull_6 : V.LinearIndependentCondition U.α := hHVspanSizeDim _ hXIdentity_5
    have hφ : V.ContinuousOnClosedBallCondition (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span hByIdentity_11) (Submodule.smul_mem _ t (Submodule.subset_span hPull_6))
    have hsecImpl := (mulNePow n X V hSubtypeMk).2.2 U.α hPull_6 t
    have hhom := (diamondInProof n X V _ hSubtypeMk hφ).2.1 m hm0
    have hSubmoduleIdentity_9 := (diamondInProof_4 n X V T I _ hSubtypeMk hNormLeT_2 (Submodule.smul_mem _ (m : ℝ) hφ)).1
    have hPull : T.α = U.α := by
      funext x
      simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hPowEqPolynomial]
    have hHouseEqBy_2 : V.ContinuousOnClosedBallCondition ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hByIdentity_11)
    have hlowerEq := lowerBound n e X X' T π ((m : ℝ) • V.α) (hNormLeT_2.1) hHTdim (hDerivInProof_2 _ hHouseEqBy_2)
    have hcont : ContinuousOn (((m : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((hPull_21 _ hHouseEqBy_2).1.comp hHVmem.1.continuousOn fun _ hx => hx)
    rw [(hTdim _ hcont).2.2.1] at hlowerEq
    have hsplit : (m : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (m : ℝ) • (V.α + t • U.α) := by
      rw [hPull, smul_add, smul_smul, ht, mul_div_cancel₀ _ hm0.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, hSubmoduleIdentity_9, hhom] at hlowerEq
    have key : (m : ℝ) ^ (n + 1) * (V.asIdealEqP + t * ((n + 1) * V.sSupEvalIdentity U.α)) =
        (m : ℝ) ^ (n + 1) * V.asIdealEqP - (2 * n + 4) * m ^ n * ((n + 1) * V.sSupEvalIdentity U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have hpowImpl : (0 : ℝ) ≤ (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ heImpl, ← key]
    have := mul_le_mul_of_nonneg_left hsecImpl hpowImpl
    have hdim : (((V.pull π).countableLeIntermediateField (((m : ℝ) • V.α) ∘ π))) = (V.pull π).countableLeIntermediateField ((m : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at hlowerEq
    nlinarith
  · intro m hmM
    beta_reduce
    have hb := algebraMapInProof_156 ⟨m, by omega⟩
    simp only at hb
    have hHBSubmoduleIdentity_2 : U.ContinuousOnClosedBallCondition (U.gramEqDet y κ v) := hBSubmodule hCombIdentity
    have hHouseEqBy_2 : V.ContinuousOnClosedBallCondition ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hByIdentity_11)
    have hβ : V.ContinuousOnClosedBallCondition (U.gramEqDet y κ v - V.α) :=
      Submodule.sub_mem _ (hSubmoduleIdentity_12 _ hHBSubmoduleIdentity_2) (Submodule.subset_span hByIdentity_11)
    have hmul := (diamondInProof_3 (n + 1) X X' V π e ((m : ℝ) • V.α) (U.gramEqDet y κ v - V.α) h m hSubtypeMk hHVmem hHouseEqBy_2 hβ hh
      listHeightLog).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((m : ℝ) • U.gramEqDet y κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((hPull_23 _ (Submodule.smul_mem _ _ hHBSubmoduleIdentity_2)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(hPull_22 _ hcont).2.2.1] at hmul
    have hsub := hcan.bounded ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) X' π e hcov hlift
    rw [mulIdentity_1336] at hsub
    obtain ⟨hCover_14, -, -, -, -, hCover_12, -⟩ := l.cover (n + 1) X X' U π e hUs hcov
    have hByIdentity_42 : U.ContinuousOnClosedBallCondition (κ + (m : ℝ) • U.gramEqDet y κ v) :=
      Submodule.add_mem _ (hBSubmodule hκ) (Submodule.smul_mem _ _ hHBSubmoduleIdentity_2)
    have := ((l.sliceInProof (n + 1) X' (U.pull π) hCover_14).2 _ (hCover_12 _ hByIdentity_42)).2.1
    have hle : dim ((V.pull π).countableLeIntermediateField ((m : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).isBoundedAtImInftyGtModularForm ((κ + (m : ℝ) • U.gramEqDet y κ v) ∘ π)) :=
      hmul.trans (dimBound_20 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).countableLeIntermediateField ((m : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.integralIdentity (κ + (m : ℝ) • U.gramEqDet y κ v - (1 / 2 : ℝ) • maxLeRange y) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ heImpl]
    linarith

end Arithmetic.MilnorWood.VolumePositivity
