module
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv2
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

namespace IhSumMapToListTheory

theorem matrixBound_198 (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => conePairing z (u i)).sum ≤ conePairing z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [matrixBound z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem matrixBound_117 (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, conePairing z (u i) ≤ conePairing z (boxSum s u) := by
  have h := matrixBound_198 w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem matrixIdentity_754 {n n' : w.W.M.F} (ihInProof_2 : L2Filtration.IsOpposite n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, L2Filtration.PairingsCancelOnSteps n n' (u i)) :
    conePairing n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => conePairing n (u i)).sum ∧
      L2Filtration.PairingsCancelOnSteps n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (ihInProof_2.sEqStep 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [ihInProof_2.matrixIdentity_15 ha ih'.2, ih'.1], ihInProof_2.stepInProof ha ih'.2⟩

theorem matrixIdentity_40 {n n' : w.W.M.F} (ihInProof_2 : L2Filtration.IsOpposite n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps n n' (u i)) : conePairing n (boxSum s u) = ∑ i ∈ s, conePairing n (u i) := by
  have h := (matrixIdentity_754 w ihInProof_2 u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem valueEqZero_295 (n : ℕ) : rangeIoi_2 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [rangeIoi_2]

theorem cardLeOne (sc : UltrafilterTendstoAtTopRepData) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.valuePos
  have hT := sc.tEqLeSelfPowLe
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end IhSumMapToListTheory

open Classical in
theorem matrixInr_2 {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) :
    |conePairing (w.spanUniv_11 inrInProof_2 J γ X) (entropyFiltration w.W X) - PairMemDomUpperData.rangeIoi_11 sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hX (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1)
  have hB' : Setoid.ker X = B.existsArithmeticAbelianHeights := hB
  have logHeightInProof_10 : entropyFiltration w.W X = B.top w.W := by
    unfold entropyFiltration FamElimInrDepNilData.top; rw [hB']
  have ihInProof_2 := FrobeniusPrimeWitnesses.topInProof_6 w.toSubmoduleMaskElimMaskData B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ inrInProof_2 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have hlpImpl : w.spanUniv_11 inrInProof_2 J γ X = boxSum Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ inrInProof_2
    · rw [hy]; simp only [dif_pos h]
      exact FrobeniusPrimeWitnesses.topInProof_7 w.toSubmoduleMaskElimMaskData B (IsFixedByStabilizer.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.SetoidKerCondition X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (ihInProof_2.sEqStep 0).2 (by simp)
  have htermImpl : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |conePairing (B.top w.W) (y τ') - rangeIoi_2 sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ inrInProof_2
    · rw [hy]; simp only [dif_pos h]
      rw [matrixIdentity, ← logHeightInProof_10]
      exact PairMemDomUpperData.AtTopMeasureCondition.matrixInProof_235 w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, matrixEqZero, ha0 _ h, IhSumMapToListTheory.valueEqZero_295, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.valuePos.le) (by linarith [sc.tEqLeSelfPowLe])
  rw [hlpImpl, logHeightInProof_10, matrixIdentity, IhSumMapToListTheory.matrixIdentity_40 w ihInProof_2 _ _ hk, PairMemDomUpperData.rangeIoi_11, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum htermImpl).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (IhSumMapToListTheory.cardLeOne sc _ hg).1.trans ho

open Classical in
theorem subLeMatrix_3 {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) (B : FamElimInrDepNilData) (hB : radius (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -PairMemDomUpperData.rangeIoi_11 sc a γ - o ≤ conePairing (w.spanUniv_11 inrInProof_2 J γ X) (B.existsCharZeroIsAlgClosed w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ inrInProof_2 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have hlpImpl : w.spanUniv_11 inrInProof_2 J γ X = boxSum Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have htermImpl : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -rangeIoi_2 sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ conePairing (B.existsCharZeroIsAlgClosed w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ inrInProof_2
    · rw [hy]; simp only [dif_pos h]
      rw [matrixIdentity]
      exact PairMemDomUpperData.AtTopMeasureCondition.powLeMatrix_3 w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, matrixEqZero, ha0 _ h, IhSumMapToListTheory.valueEqZero_295]
      have := sc.valuePos
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum htermImpl).trans (IhSumMapToListTheory.matrixBound_117 w (B.existsCharZeroIsAlgClosed w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (IhSumMapToListTheory.cardLeOne sc _ hg).2
  rw [hlpImpl, matrixIdentity]
  unfold PairMemDomUpperData.rangeIoi_11
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory
