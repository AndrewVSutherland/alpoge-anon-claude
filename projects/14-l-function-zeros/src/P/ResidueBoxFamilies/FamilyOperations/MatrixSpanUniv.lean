module
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem matrixSpanUniv {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.AtTopMeasureCondition sc Q a) (ζ : NeZeroFamZModCellData w sc q a) {B : MixedSampleSpace → σ → ZMod Q} {Z : MixedSampleSpace → σ → ZMod q}
    (hBZ : IsUniformLocal fun o => (B o, Z o)) :
    conePairing (w.spanUniv_2 (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
             (entropyFiltration w.A.toGaussianGeometry B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * radius (entropyFiltration w.A.toGaussianGeometry B) := by
  classical
  set F := entropyFiltration w.A.toGaussianGeometry B with hF
  have hpi : IsUniformLocal (fun o α => (B o α, Z o α)) := by
    exact FamilyOperations.comapGt
      (FamilyOperations.uniqueApplySymmApply (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ hBZ
  obtain ⟨hunImpl, hind⟩ := (iffCardSubmoduleIndep (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, hZImpl, hIndepIff_62⟩ := indepIff.1 hBZ
  obtain ⟨hBox_29, hBox_33⟩ := (iffCardSubmoduleIndep (E := fun α o => B o α)).1 hB
  have hX : IsUniformLocal fun o => zMod_2 (B o) (Z o) :=
    FamilyOperations.comapGt BoxTileEstimates.boxGtZMod _ hBZ
  obtain ⟨hZMod_28, -⟩ := (iffCardSubmoduleIndep (E := fun α o => zMod_2 (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry (fun o => B o α) with hf
  have hfaImpl : ∀ α, IsFixedByStabilizer (fun o => (B o α, Z o α)) (a α) ∧ (a α).firstMoment = 0 := fun α =>
    ⟨((J α).fix _ (hZMod_28 α)).mono (ExportDependsOnTheory.dependsOnGt (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (hZMod_28 α)⟩
  have hfb : ∀ α, IsFixedByStabilizer (fun o => (B o α, Z o α)) (b α) ∧ (b α).firstMoment = 0 := fun α =>
    ⟨(ζ.fix _ (ExportDependsOnTheory.submoduleHASubmodule (hunImpl α))).mono (ExportDependsOnTheory.dependsOnGt (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (ExportDependsOnTheory.submoduleHASubmodule (hunImpl α))⟩
  have hff : ∀ α, IsFixedByStabilizer (fun o => (B o α, Z o α)) (f α) ∧ (f α).firstMoment = 0 := fun α =>
    ⟨(submoduleMatrix_3 (hBox_29 α).1).mono (ExportDependsOnTheory.dependsOnGt (fun o => (B o α, Z o α)) Prod.fst),
      FamilyOperations.valueEqZero_63 _ (hBox_29 α).1⟩
  have hFf : boxSum Finset.univ f = F := ZeroFreeHalfPlane.spanIdentity_11 w.A hBox_33 fun α => (hBox_29 α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := ZeroFreeHalfPlane.spanIdentity_49 w.A hind a f hfaImpl hff (1 / 2)
  have hR := ZeroFreeHalfPlane.spanIdentity_49 w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (hunImpl α)
    have he : mvPolynomialPolynomial_2 (fun o => B o α) (lieLeNorm fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [mvPolynomialPolynomial_2, lieLeNorm]
    rw [he] at h
    exact h
  have hfix : ∀ k, IsFixedByStabilizer (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).firstMoment = 0 := fun k =>
    ⟨ENNRealIsDenseTheory.submoduleMatrixGt (hfaImpl k).1 (hff k).1, by rw [L2Filtration.addIdentity, (hfaImpl k).2, (hff k).2, add_zero]⟩
  have hCastToBlocks : ∀ k, IsFixedByStabilizer (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).firstMoment = 0 := fun k =>
    ⟨ENNRealIsDenseTheory.submoduleMatrixGt (hfb k).1 (hff k).1, by rw [L2Filtration.addIdentity, (hfb k).2, (hff k).2, add_zero]⟩
  have hd2Impl := ZeroFreeHalfPlane.distIdentity_25 w.A hind _ _ hfix hCastToBlocks
  have hT : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have algebraMapInProof_150 : dist (boxSum Finset.univ fun k => a k ⊞₂ f k) (boxSum Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (boxSum Finset.univ fun k => a k ⊞₂ f k) (boxSum Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [hd2Impl, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : IsFixedByStabilizer Z (boxSum Finset.univ b) ∧ (boxSum Finset.univ b).firstMoment = 0 :=
    ⟨(FamImpl.productSubmodules fun _ : σ => ζ.toFamImpl).fix Z hZImpl, (FamImpl.productSubmodules fun _ : σ => ζ.toFamImpl).mean Z hZImpl⟩
  have hEvalDistinct_8 : conePairing (boxSum Finset.univ b) F = 0 := by
    have h := LevelLift.matrixIdentity_27 hIndepIff_62.symm (matrixCondition_2 hpz.2) hpz.1 ((submoduleMatrixIsClosed B).1.zero) (submoduleMatrix_3 hB.1)
    rwa [boxEqTop, matrixEqZero_2] at h
  have e1 := ZeroSmulMetricSpaceTheory.matrixIdentity_306 F (boxSum Finset.univ a) 1
  have e2 := ZeroSmulMetricSpaceTheory.matrixIdentity_306 F (boxSum Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := matrixLeDist_3 (boxSum Finset.univ fun k => a k ⊞₂ f k) (boxSum Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [matrixEqZero, matrixEqZero] at hq4
  have hn : dist F 0 = radius F := rfl
  rw [hn] at hq4
  have hAddBound_16 : 0 ≤ radius F := dist_nonneg
  change conePairing (boxSum Finset.univ a) F ≤ _
  rw [matrixIdentity] at hEvalDistinct_8
  rw [matrixIdentity (boxSum Finset.univ fun k => a k ⊞₂ f k) F,
    matrixIdentity (boxSum Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right algebraMapInProof_150 hAddBound_16
  rw [matrixIdentity]
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory
