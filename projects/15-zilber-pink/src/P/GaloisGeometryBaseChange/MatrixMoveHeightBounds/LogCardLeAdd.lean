module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.SubSupportMonomialCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToRealLePrimes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrixIdentity_539 : idealMemAdjoin b ((projLeftMatrix κ κ').map (Int.castRingHom O)) =
    ((projLeftMatrix (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [idealMemAdjoin, projLeftMatrix, hk, hc, Finsupp.single_apply]
  · simp [idealMemAdjoin, projLeftMatrix]

theorem matrixIdentity_732 : idealMemAdjoin b ((projLeftMatrix κ κ').map (Int.castRingHom O)) =
    (projLeftMatrix (κ × D) (κ' × D)).map (Int.castRingHom R) * reindexMatrix R (Equiv.sumProdDistrib κ κ' D) := by
  rw [matrixIdentity_539]
  ext x y
  simp [Matrix.mul_apply, reindexMatrix]

theorem matrixIdentity_571 : idealMemAdjoin b ((inclRightMatrix κ κ').map (Int.castRingHom O)) =
    reindexMatrix R (Equiv.sumProdDistrib κ κ' D).symm * (inclRightMatrix (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [idealMemAdjoin, inclRightMatrix, reindexMatrix]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [idealMemAdjoin, inclRightMatrix, reindexMatrix, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [inclRightMatrix, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem cardStrictBound_4 : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem cardIdentity_112 (n : ℕ) :
    lamBinEntropy (n * Fintype.card h.D) = Fintype.card h.D * (lamBinEntropy n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.cardStrictBound_4
  unfold lamBinEntropy
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem toFEqMatrix_3 {m n : Type} (t : Matrix m n (𝓞 L)) : idealMemAdjoin h.b (toF t) = intMatrixCast ℚ (idealMemAdjoin h.ω t) :=
  toFCast h.ω h.b h.b_eq t

theorem degIdentity_6 (U : h.A.M.Sub κ) (hU : h.A.IsStepGenerated U) : h.onePoint (h.ext κ U) = h.deg.deg U := by
  have hd := h.cardStrictBound_4
  unfold onePoint
  rw [h.zEqW, h.deg.subEqDeg (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem subEqZero_7 : h.onePoint (⊤ : h.W.M.Sub κ) = 0 := by
  unfold onePoint
  rw [map_top, h.deg.degEqZero_2, zero_div]

theorem subEqZero_8 : h.onePoint (⊥ : h.W.M.Sub κ) = 0 := by
  unfold onePoint
  rw [map_bot, h.deg.degEqZero, zero_div]

theorem supportMonomialEqSum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.IsStepGenerated (U j)) :
    h.onePoint (BinaryForms.piSubspace U) = ∑ j, h.onePoint (U j) :=
  OptionEquivSumPUnitIffTrueTheory.supportMonomialEqSum h U hU

theorem matrixLeComapSubmodule (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.IsStepGenerated S) :
    h.onePoint S + h.A.globalImageDefect (idealMemAdjoin h.ω (toidealMvPowerSeries (projLeftMatrix κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.onePoint (S.comap ((inclRightMatrix κ κ').map (Int.castRingHom L))) +
        h.onePoint (S.map ((projLeftMatrix κ κ').map (Int.castRingHom L))) := by
  have hd := h.cardStrictBound_4
  have hw := h.submoduleSystemFinrank S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      reindexMatrix ℚ f * reindexMatrix ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := ArithmeticGaussianGeometry.reindexSubspace σ (h.e (κ ⊕ κ') S) with hTdef
  have hT : h.A.IsStepGenerated T := ArithmeticGaussianGeometry.subInProof_16 _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have isPreconnectedInProof_12 : T = (h.e (κ ⊕ κ') S).comap (reindexMatrix ℚ σ.symm) :=
    SubmoduleSystem.Sub.comapSubmoduleIdentity (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.globalImageDefect (projLeftMatrix (κ × h.D) (κ' × h.D)) T = h.A.globalImageDefect (idealMemAdjoin h.ω (toidealMvPowerSeries (projLeftMatrix κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [matrixIdentity_539 h.ω κ κ', ← WordSumSumSumCommTheory.submatrixIdentity_10 σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have e3Impl : h.e κ' (S.comap ((inclRightMatrix κ κ').map (Int.castRingHom L))) = ArithmeticGaussianGeometry.flat T := by
    rw [h.matrixSub, matrixIdentity_571 h.b κ κ', isPreconnectedInProof_12]
    show _ = SubmoduleSystem.Sub.comap (intMatrixCast ℚ (inclRightMatrix (κ × h.D) (κ' × h.D))) (SubmoduleSystem.Sub.comap (reindexMatrix ℚ σ.symm) _)
    rw [SubmoduleSystem.Sub.comapEqV]
    rfl
  have e4 : h.e κ (S.map ((projLeftMatrix κ κ').map (Int.castRingHom L))) = ArithmeticGaussianGeometry.firstProjection T := by
    rw [h.e_map, matrixIdentity_732 h.b κ κ', hTdef]
    show _ = SubmoduleSystem.Sub.map (intMatrixCast ℚ (projLeftMatrix (κ × h.D) (κ' × h.D))) (SubmoduleSystem.Sub.map (reindexMatrix ℚ σ) _)
    rw [SubmoduleSystem.Sub.hIdentity]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold onePoint
  rw [e3Impl, e4]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem subLeToF (S : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : StepLogCondition_2 (idealMemAdjoin h.b (toF t)) N) :
    h.onePoint S - h.onePoint (S ⊓ (⊥ : h.W.M.Sub κ').comap (toF t)) - h.onePoint (S.map (toF t)) +
        h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e κ S) / Fintype.card h.D ≤
      FiniteMassSubmoduleSystem.rank (S.map (toF t)) * Real.log N + 2 * lamBinEntropy (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.cardStrictBound_4
  have hw := h.submoduleSystemFinrank S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').comap (toF t)) =
      h.e κ S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (idealMemAdjoin h.ω t)) ⊥ := by
    rw [map_inf, h.matrixSub, map_bot, h.toFEqMatrix_3]
  have e2 : h.e κ' (S.map (toF t)) = SubmoduleSystem.Sub.map (intMatrixCast ℚ (idealMemAdjoin h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.toFEqMatrix_3]
  have key := h.deg.logCardLe hw hN ht
  rw [h.toFEqMatrix_3 t, h.deg.integralIdentityIdentity_4 hw] at key
  unfold ArakelovDegree.integralMapDegreeDefect at key
  simp only [ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.restrictedKernel] at key
  rw [← e1, ← e2, h.hCardIdentity, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.cardIdentity_112] at key
  unfold onePoint
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem primesLeAdd (S S' : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') :
    h.onePoint S + h.onePoint S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.onePoint (S ⊔ S') + h.onePoint (S ⊓ S') := by
  have hd := h.cardStrictBound_4
  have key := h.deg.degBoundInProof (h.submoduleSystemFinrank S hS) (h.submoduleSystemFinrank S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold onePoint
  have keyImpl := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := keyImpl
    _ = _ := by rw [add_div]

theorem submoduleBound_9 (submoduleInProof_19 : h.W.M.Sub κ') (lamInProof_78 : h.W.IsStepGenerated submoduleInProof_19) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : StepLogCondition_2 (idealMemAdjoin h.b (toF t)) N) :
    h.onePoint submoduleInProof_19 - (Fintype.card κ' * Real.log N + 3 * lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.onePoint (submoduleInProof_19.comap (toF t)) := by
  have hd := h.cardStrictBound_4
  have hw := h.submoduleSystemFinrank submoduleInProof_19 lamInProof_78
  have ht' : StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω t)) N := by rw [← h.toFEqMatrix_3]; exact ht
  have hc : h.e κ (submoduleInProof_19.comap (toF t)) = (h.e κ' submoduleInProof_19).comap (intMatrixCast ℚ (idealMemAdjoin h.ω t)) := by
    rw [h.matrixSub, h.toFEqMatrix_3]
  have himgImpl := h.deg.nonpos _ (ArithmeticGaussianGeometry.subInProof_16 (intMatrixCast ℚ (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω t)))
    (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (ArithmeticGaussianGeometry.subInProof_24 (A := h.A) (ι := κ × h.D)) hw))
  have hm : lamBinEntropy (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.cardIdentity_112]
  have key := RedDisjointEmptyLeftTheory.evalDistinctLeComapSubmodule (t := idealMemAdjoin h.ω t) (d := h.deg) (ν := ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.trivEqDeg, RedDisjointEmptyLeftTheory.powLeAdd, Finset.sum_empty, ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.directSumSubspace,
    Fintype.card_prod] at key himgImpl
  rw [hm] at key
  push_cast at key
  unfold onePoint
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, himgImpl]

theorem logLeSubmodule_3 (submoduleInProof_19 : h.W.M.Sub κ') (lamInProof_78 : h.W.IsStepGenerated submoduleInProof_19) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : StepLogCondition_2 (idealMemAdjoin h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.localImageDefect ℓ (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω t)) (SubmoduleSystem.Sub.directSum ⊤ (h.e κ' submoduleInProof_19))) /
        Fintype.card h.D ≤
      -h.onePoint submoduleInProof_19 + (Fintype.card κ' * Real.log N + 3 * lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.cardStrictBound_4
  have hw := h.submoduleSystemFinrank submoduleInProof_19 lamInProof_78
  have ht' : StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω t)) N := by rw [← h.toFEqMatrix_3]; exact ht
  have hc : h.e κ (submoduleInProof_19.comap (toF t)) = (h.e κ' submoduleInProof_19).comap (intMatrixCast ℚ (idealMemAdjoin h.ω t)) := by
    rw [h.matrixSub, h.toFEqMatrix_3]
  have himgImpl := h.deg.nonpos _ (ArithmeticGaussianGeometry.subInProof_16 (intMatrixCast ℚ (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω t)))
    (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (ArithmeticGaussianGeometry.subInProof_24 (A := h.A) (ι := κ × h.D)) hw))
  have hm : lamBinEntropy (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.cardIdentity_112]
  have algebraMapInProof_149 := h.deg.nonpos _ (ArithmeticGaussianGeometry.comapSubmoduleSub (intMatrixCast ℚ (idealMemAdjoin h.ω t)) hw)
  have key := RedDisjointEmptyLeftTheory.evalDistinctLeComapSubmodule (t := idealMemAdjoin h.ω t) (d := h.deg) (ν := ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.trivEqDeg, RedDisjointEmptyLeftTheory.powLeAdd, ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.directSumSubspace, Fintype.card_prod] at key himgImpl
  rw [hm] at key
  push_cast at key
  unfold onePoint
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, himgImpl, algebraMapInProof_149]

end Ext

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem logCardLeAdd (S S' : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') (s : Finset (valuationSubringInProof L)) :
    h.onePoint S + h.onePoint S' + ∑ p ∈ s, h.logCard p * ((h.detEqFromCols p).relGrpOver_2 S S').toReal - 4 * Fintype.card κ ≤
      h.onePoint (S ⊔ S') + h.onePoint (S ⊓ S') := by
  have k1Impl := h.toExt.primesLeAdd S S' hS hS'
  have k2Impl := IsoMapToRealSumTheory.toRealLePrimes h S S' hS hS' s
  linarith

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
