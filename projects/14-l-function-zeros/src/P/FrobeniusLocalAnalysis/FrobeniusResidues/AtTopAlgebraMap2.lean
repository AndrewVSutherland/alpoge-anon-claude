module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionUpdateTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem polynomialIdentityIdentity_35 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) (g : renamingGroup MixedAlphabetIndex)
    (y : h.W.M.F) : S.polynomialIdentity (g • y) = g • S.polynomialIdentity y := by
  refine L2Filtration.xEqY_3 (D := Set.univ) dense_univ fun a _ => ?_
  show (L2Filtration.mapRankPreserving _ _ _ _).step a = (FiniteMassSubmoduleSystem.mapFiltration (S.elimPos_3.hom g) (S.elimPos_3.logLeNatAbs g Unit) (L2Filtration.mapRankPreserving _ _ _ _)).step a
  rw [L2Filtration.stepIdentity_2, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct, FiniteMassSubmoduleSystem.coneEqApp, L2Filtration.stepIdentity_2]
  exact S.polynomialIdentityEqFinrankBound g (y.step a)

private theorem elimPosUnfoldEq {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) (g : renamingGroup MixedAlphabetIndex)
    (z : S.R.F) : radius (g • z) = radius z := by
  have h0 : g • (0 : S.R.F) = 0 := FiniteMassSubmoduleSystem.coneEqZero (S.elimPos_3.hom g) (S.elimPos_3.logLeNatAbs g Unit)
  unfold radius
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem matrixIdentity_764 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) (g : renamingGroup MixedAlphabetIndex)
    (z z' : S.R.F) : conePairing (g • z) (g • z') = conePairing z z' := by
  unfold conePairing
  rw [elimPosUnfoldEq, elimPosUnfoldEq, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem spanIdentity_105 (A : GaussianGeometry L) {σ : Type} (g : renamingGroup MixedAlphabetIndex) (s : Finset σ) (u : σ → A.M.F) :
    g • boxSum s u = boxSum s fun i => g • u i := by
  unfold boxSum
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.existsFilter]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq_2, ← GaussianGeometry.arithmeticActionLeftMulMatrix, ← GaussianGeometry.arithmeticActionLeftMulMatrix, ih]

open Classical in
theorem atTopAlgebraMap (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.submoduleSubfieldZMod 1 (X x) fun o => (0 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)))) = radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) ∧
      radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)))) = radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) ∧
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)))) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)))) =
        conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ hAdm hJImpl _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, expIdentity_3, expIdentityEqZero, add_zero]
  let b := E.w.linearIndependentMemSubmodule 1
  let Φ : (∀ z, expIdentity E.w.D (q z)) ≃ (∀ z, expIdentity E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + expIdentity_2 b (q x) (u * lieLeNorm b (v y)))
      invFun := fun v => Function.update v x (v x - expIdentity_2 b (q x) (u * lieLeNorm b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, expIdentity_3, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : IsUniformLocal (fun o z => X' z o) := by
    rw [hW]; exact ExportDependsOnTheory.submoduleIndep hJImpl Φ
  obtain ⟨g, hg⟩ := IsUniformLocal.conj hJImpl hJ'
  have hgzImpl : ∀ z, moveVar g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, IsUniformLocal (X z) := (iffCardSubmoduleIndep.1 hJImpl).1
  have hsum : ∀ a : ι → MeasurableBddAboveCarrier L, (∀ z, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a z)) → E.spanUniv a q X' = g • E.spanUniv a q X := by
    intro a ha
    unfold LocalResolutionData.spanUniv
    rw [spanIdentity_105]
    congr 1
    funext z
    rw [← hgzImpl z]
    exact (E.ℛ.eqv (ha z) (hAdm z) g (X z) (hU z)).symm
  have primeFactorsInProof_6 : ∀ f : MvPolynomialSubringCondition L, (∀ τ j, f τ j ≤ m) → lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, IsGaloisNeZeroTheory_2.subringIdealInclusion E hf⟩
  have h1 := hsum (fun z => E.idealInclusion (F (t z).1)) fun z => primeFactorsInProof_6 _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.idealInclusion (F' (t z).2)) fun z => primeFactorsInProof_6 _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, polynomialIdentityIdentity_35, polynomialIdentityIdentity_35, elimPosUnfoldEq, elimPosUnfoldEq, matrixIdentity_764]
  exact ⟨rfl, rfl, rfl⟩

end ArtinLSeries.LocalResolutionData.MulSemiringActionUpdateTheory

end
