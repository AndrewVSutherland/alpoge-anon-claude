module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.CardLeCardPiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem logIdentity_68 {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : MixedSampleSpace → ArtinLSeries.BoxShearEstimates.Box M}
    (hX : IsUniformLocal X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [ArtinLSeries.BoxShearEstimates.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem cardBound_111 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Pl rInProof_4 σ : Type} [Fintype σ] {e : InjectiveElimCondition Pl rInProof_4 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem addLePow_37 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H₀) {Z : MixedSampleSpace → ArtinLSeries.BoxShearEstimates.Box N} (hZImpl : IsUniformLocal Z)
    {X : MixedSampleSpace → ArtinLSeries.BoxShearEstimates.Box Q} (hX : IsUniformLocal X) : H Z + H X ≤ sc.T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have idealAbsNorm_17 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have inlInr : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.hLe_4 α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left isPreconnectedInProof_12 inlInr.le
    exact Real.log_le_log inlInr (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => idealAbsNorm_17 α
  have hc := cardBound_111 hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [logIdentity_68 hZImpl, logIdentity_68 hX]
  linarith

theorem rangeIoiLeMatrix_7 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ) (Z : MixedSampleSpace → ArtinLSeries.BoxShearEstimates.Box N) (hZImpl : IsUniformLocal Z) (B : FamElimInrDepNilData) (hBZ : B.Is Z) {o : ℝ}
    (submoduleArtinLSeries : ∀ B' : MixedSampleSpace → ArtinLSeries.BoxShearEstimates.Box Q, IsUniformLocal (pairVariables B' Z) →
      dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry B')
        ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ o)
    (htop : ∀ B' : MixedSampleSpace → ArtinLSeries.BoxShearEstimates.Box Q, IsUniformLocal B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, rangeIoi_2 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      conePairing ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
  have hSetoidIdentity_2 : Setoid.ker Z = B.existsArithmeticAbelianHeights := hBZ
  obtain ⟨E, I', hd, hE, dependsOnInProof_18⟩ := finsuppIdentity (ArtinLSeries.BoxShearEstimates.Box Q) B.I
  have hZModEqBy_2 : IsUniformLocal (moveVar B.g E) := hE.locInProof B.g
  have hB2 : (⟨B.g, I'⟩ : FamElimInrDepNilData).Is (moveVar B.g E) := by
    have := moveLoc dependsOnInProof_18 B.g
    simpa [FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul] using this
  have sumFinsuppEquivProdFinsuppInProof_4 : Setoid.ker (moveVar B.g E) = (⟨B.g, I'⟩ : FamElimInrDepNilData).existsArithmeticAbelianHeights := hB2
  have isNilpotentInProof_22 : (FamElimInrDepNilData.cardLeMul B.I).Is (moveVar B.g⁻¹ Z) := by
    have := moveLoc hBZ B.g⁻¹
    rwa [moveIdentity_10] at this
  have hind : Indep (moveVar B.g E) Z := by
    have h1 := (indepInProof (dependsOnInProof_2 dependsOnInProof_18) (dependsOnInProof_2 isNilpotentInProof_22) hd.symm).locInProof B.g
    rwa [zIdentity_4] at h1
  have hP : IsUniformLocal (pairVariables (moveVar B.g E) Z) := indepIff.2 ⟨hZModEqBy_2, hZImpl, hind⟩
  have hsplit : (FamElimInrDepNilData.mk B.g (B.I ∪ I')).ArithmeticCondition B ⟨B.g, I'⟩ := LevelLift.arithmeticCondition_8 B.g hd
  set B' := moveVar B.g E with hB'
  set W := w.A.toGaussianGeometry with hW
  set B₀ : FamElimInrDepNilData := FamElimInrDepNilData.mk B.g (B.I ∪ I') with hB₀
  set B₂ : FamElimInrDepNilData := ⟨B.g, I'⟩ with hB₂
  set F := entropyFiltration W B' with hF
  set x := (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z with hx
  set y := (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) with hy
  have shrinkInProof := hsplit.topIdentity (W := W)
  have hlastBoundary : B.top W = entropyFiltration W Z := by
    show W.F (PartitionPath.F B.existsArithmeticAbelianHeights) = W.F (PartitionPath.F (Setoid.ker Z))
    rw [hSetoidIdentity_2]
  have hIntermediateFieldEqTop_8 : B₂.top W = F := by
    show W.F (PartitionPath.F B₂.existsArithmeticAbelianHeights) = W.F (PartitionPath.F (Setoid.ker B'))
    rw [sumFinsuppEquivProdFinsuppInProof_4]
  have hBox_7 : B.existsCharZeroIsAlgClosed W = F ⊞₂ B₀.existsCharZeroIsAlgClosed W := by rw [shrinkInProof.2.2, hIntermediateFieldEqTop_8]
  have pairInProof_27 : B₀.top W = entropyFiltration W (pairVariables B' Z) := by rw [shrinkInProof.1, hlastBoundary, hIntermediateFieldEqTop_8, boxMidIdentityEq, (entropyFiltration_pair_and_orthogonal_of_indep hind).1]
  have hTopEqBy_17 : radius (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [pairInProof_27, radius_sq_entropyFiltration_eq_entropy hP.1]
    have h1 := addBound_24 hZModEqBy_2.1 hZImpl.1
    have h2 := htop B' hZModEqBy_2
    linarith
  have hSubmoduleMatrixIdentity_2 : IsFixedByStabilizer Z x := (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).fix Z hZImpl
  have hxB : B.subringInProof_3 x := IsFixedByStabilizer.on hSubmoduleMatrixIdentity_2 (Eq.symm hSetoidIdentity_2).le
  have hx0 : B₀.subringInProof_3 x := hsplit.on hxB
  have hMap_2 : B₂.subringInProof_3 F := by
    have := (FamElimInrDepNilData.subringTop (W := W) B₂).1
    rwa [hIntermediateFieldEqTop_8] at this
  have hF0 : B₀.subringInProof_3 F := hsplit.symm.on hMap_2
  have ihInProof_2 : B₀.existsCharZeroIsAlgClosed W ⊞₂ B₀.top W = 0 := LevelLift.topEqZero B₀
  have haddImpl : conePairing (B₀.existsCharZeroIsAlgClosed W) (x ⊞₂ F) = conePairing (B₀.existsCharZeroIsAlgClosed W) x + conePairing (B₀.existsCharZeroIsAlgClosed W) F :=
    IdealIndRenameBindData.matrixIdentity_15 ihInProof_2 (LevelLift.topInProof_4 hx0).symm (LevelLift.topInProof_4 hF0).symm
  have sqrtLog_7 : radius (B₀.existsCharZeroIsAlgClosed W) ≤ sc.T := by
    have h1 := (matrixIdentity_21 ihInProof_2).1
    have h2 := valueNonneg (B₀.existsCharZeroIsAlgClosed W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    rw [h1] at hTopEqBy_17
    nlinarith
  have hxF : conePairing x F = 0 := by
    rw [matrixIdentity]
    have := LevelLift.matrixIdentity_27 hind (matrixCondition hZModEqBy_2.1) (submoduleMatrix_3 hZModEqBy_2.1) (submoduleMatrixIsClosed Z).1.zero hSubmoduleMatrixIdentity_2
    simpa using this
  have h1 : conePairing x F + conePairing x (B₀.existsCharZeroIsAlgClosed W) ≤ conePairing x (B.existsCharZeroIsAlgClosed W) := by
    rw [hBox_7]
    exact matrixBound x F _
  have hd' := submoduleArtinLSeries B' hP
  have hlip := matrixLeDist_2 (B₀.existsCharZeroIsAlgClosed W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : radius (B₀.existsCharZeroIsAlgClosed W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul sqrtLog_7 hd' dist_nonneg (by linarith [sc.tEqLeSelfPowLe])
  have h2 : conePairing (B₀.existsCharZeroIsAlgClosed W) y + conePairing (B₀.existsCharZeroIsAlgClosed W) F ≤ conePairing (B₀.existsCharZeroIsAlgClosed W) (y ⊞₂ F) := matrixBound _ _ _
  have hV : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := FamilyOperations.comapGt boxGtZMod _ hP
  have hS : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) :=
    FamilyOperations.comapGt (e.submoduleCondition_3 u) _ hV
  have hcoImpl : ∀ α, IsUniformLocal fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α :=
    ((iffCardSubmoduleIndep (E := fun α o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α with hf
  have hyf : y = boxSum Finset.univ f := rfl
  have h4 : ∑ α, conePairing (B₀.existsCharZeroIsAlgClosed W) (f α) ≤ conePairing (B₀.existsCharZeroIsAlgClosed W) y := by
    rw [hyf]
    exact matrixBound_2 _ Finset.univ f
  have h5 : ∀ α, -rangeIoi_2 sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ conePairing (B₀.existsCharZeroIsAlgClosed W) (f α) := fun α => by
    rw [matrixIdentity]
    exact PairMemDomUpperData.AtTopMeasureCondition.powLeMatrix_3 w (J α) (hcoImpl α) B₀ hTopEqBy_17
  have h6Impl : ∑ α, (-rangeIoi_2 sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, conePairing (B₀.existsCharZeroIsAlgClosed W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-rangeIoi_2 sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, rangeIoi_2 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h8Impl : conePairing x (B₀.existsCharZeroIsAlgClosed W) = conePairing (B₀.existsCharZeroIsAlgClosed W) x := matrixIdentity _ _
  have h9Impl := (abs_le.1 hlip).2
  linarith

end ArtinLSeries.BoxTileEstimates.CardLeCardPiTheory
