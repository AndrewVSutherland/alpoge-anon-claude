module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.BoxLeCard
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.FamilyOperations

theorem toFunInvFunGt_3 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : MixedSampleSpace → ∀ α, Γ α} {X : MixedSampleSpace → ∀ α, Δ α} (h : IsUniformLocal (pairVariables A X)) :
    (∀ α, IsUniformLocal fun o => (A o α, X o α)) ∧ MutuallyIndependent fun α o => (A o α, X o α) := by
  have hu : IsUniformLocal (fun o (α : σ) => (A o α, X o α)) :=
    FamilyOperations.comapGt (f := fun p α => (p.1 α, p.2 α))
      (FamilyOperations.uniqueApplySymmApply
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact iffCardSubmoduleIndep.1 hu

theorem distLeCard_37 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (ζ : ∀ α, NeZeroFamZModCellData w sc (N α) (st α))
    {B : MixedSampleSpace → ∀ α, ZMod (Q α)} {W : MixedSampleSpace → ∀ α, ZMod (N α)} (hBMemW : IsUniformLocal (pairVariables B W)) :
    dist (FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => zMod_2 (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B)
      (FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) W ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := toFunInvFunGt_3 hBMemW
  have hB : IsUniformLocal B := (indepIff.1 hBMemW).1
  have hW : IsUniformLocal W := (indepIff.1 hBMemW).2.1
  have hWs := (iffCardSubmoduleIndep (E := fun α o => W o α)).1 hW
  have hBs := (iffCardSubmoduleIndep (E := fun α o => B o α)).1 hB
  have hF : entropyFiltration w.A.toGaussianGeometry B = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry fun o => B o α :=
    (spanIdentity_11 w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set submoduleExpIdentity_31 : ∀ α, MixedSampleSpace → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with hBoundedDegreeIdentity
  set x : σ → w.A.M.F := fun α => (J α).Y (mvPolynomialPolynomial_2 (fun o => B o α) (lieLeNorm fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry fun o => B o α with hf
  have hS : ∀ α, (fun o => zMod_2 (B o) (W o) α) = mvPolynomialPolynomial_2 (fun o => B o α) (lieLeNorm fun o => W o α) := by
    intro α
    funext o
    simp [zMod_2, mvPolynomialPolynomial_2, lieLeNorm]
  have hJImpl : FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => zMod_2 (B o) (W o)) = boxSum Finset.univ x := by
    unfold FamImpl.spanUniv_5
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have hZImpl : FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) W = boxSum Finset.univ x' := rfl
  rw [hJImpl, hZImpl]
  have hmem : ∀ α, x α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧ x' α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧
      f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := by
    intro α
    have hCells : IsUniformLocal fun o => B o α := hBs.1 α
    have hEvalIdentity_5 : IsUniformLocal fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (lieLeNorm fun o => W o α) :=
      ((indepIff (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lieLeNorm, h])
    have factInProof_2 : IsUniformLocal (mvPolynomialPolynomial_2 (fun o => B o α) (lieLeNorm fun o => W o α)) := ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.indepEquiv hCells hind
    have hSfLeMul : IsDeterminedBy (mvPolynomialPolynomial_2 (fun o => B o α) (lieLeNorm fun o => W o α)) (submoduleExpIdentity_31 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [mvPolynomialPolynomial_2, lieLeNorm]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ factInProof_2).mono hSfLeMul, (J α).mean _ factInProof_2⟩,
      ⟨((ζ α).fix _ hEvalIdentity_5).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ hEvalIdentity_5⟩,
      ⟨(submoduleMatrix_3 hCells.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using FamImpl.valueEqZero_61 (w := w) (1 : ℝ≥0) _ hCells
  have hxf : ∀ α, x α ⊞₂ f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hMvPolynomialIdentity_35 : ∀ α, x' α ⊞₂ f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(distIdentity_18 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (distIdentity_18 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (distIdentity_18 w.A hci hxf hMvPolynomialIdentity_35).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (hLogLePow_11 α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hd2Impl : dist (boxSum Finset.univ fun α => x α ⊞₂ f α) (boxSum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt hd2Impl
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem neZeroLeTow (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (N α) (st α)) (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData →
      ArtinLSeriesCondition_2 e N (|u| * CoprimeSupportSupMatrixToEData) 1 →
      FamilyOperations.CondSuccCondition (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) (famBox e (fun α => (ζ α).toFamImpl) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u _ ζ CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Z hZImpl
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  have hAevalNeZero_4 : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := hsetImpl.hLe_4
  have hPowEqPowBound_6 : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) (hAevalNeZero_4 α)
  have hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (hsetImpl.hLogBound_3 α).trans (by linarith)
  obtain ⟨B', hB', hIndepIdentity_4⟩ := isRatLeSqrt (∀ α, ZMod (Q α)) hZImpl.1
  have hBZ : IsUniformLocal (pairVariables B' Z) := indepIff.2 ⟨hB', hZImpl, hIndepIdentity_4⟩
  obtain ⟨B, hBMemW, hrel, finiteDimensionalInProof_43⟩ := ProdShearSubRightTheory.boxLeCard_2 w e u hMulIdentity_10 hT hMatrixBound hPowEqPowBound_6 B' Z hBZ
  have hB : IsUniformLocal B := (indepIff.1 hBMemW).1
  have disjointSupport : Indep Z B :=
    ((indepIff.1 hBMemW).2.2.mono (fun o o' h => h) (fun o o' h => (e.mvPolynomialDvdAeval u).injective h)).symm
  have hcell : (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z =
      projFixedByStabilizer Z (FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => zMod_2 (B o) (e.mvPolynomialDvdAeval u (Z o))) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B') := by
    rw [subInProof_30, FamImpl.projIdentity_3 _ B' Z hBZ]
    have hptImpl : (fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o))) = fun o => zMod_2 (B o) (e.mvPolynomialDvdAeval u (Z o)) :=
      funext hrel
    show projFixedByStabilizer Z (FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => B' o) = _
    rw [hptImpl]
  have hMatrixConditionIdentity_29 : IsPolarToInvariants ((famBox e (fun α => (ζ α).toFamImpl) u).Y Z) :=
    matrixCondition_2 ((famBox e (fun α => (ζ α).toFamImpl) u).mean Z hZImpl)
  have hcancelImpl : projFixedByStabilizer Z (FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) (fun o => e.mvPolynomialDvdAeval u (Z o)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B) = FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) (fun o => e.mvPolynomialDvdAeval u (Z o)) :=
    ArtinLSeries.MatrixDimDimData.xIdentity_27 w.A.toGaussianGeometry hZImpl.1 hB.1 disjointSupport hMatrixConditionIdentity_29 ((famBox e (fun α => (ζ α).toFamImpl) u).fix Z hZImpl) 1
  show dist ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ((famBox e (fun α => (ζ α).toFamImpl) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) (fun o => e.mvPolynomialDvdAeval u (Z o))) ≤ _
  rw [← hcancelImpl]
  refine (MatrixTranslateIsSymmPhaseCases.distBound_34 Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B') (P ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B) ≤
      dist (entropyFiltration w.A.toGaussianGeometry B') (entropyFiltration w.A.toGaussianGeometry B) := fun P => by
    rw [one_smul, one_smul]
    exact (distBound _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := distLeCard_37 hAevalNeZero_4 hLogLePow_11 J ζ hBMemW
  refine (dist_triangle _ (FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => zMod_2 (B o) (e.mvPolynomialDvdAeval u (Z o))) ⊞₂
    (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) hT0Impl.le
  calc dist (entropyFiltration w.A.toGaussianGeometry B') (entropyFiltration w.A.toGaussianGeometry B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory
