module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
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

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem toFunInvFunGt_4 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : MixedSampleSpace → ∀ α, Γ α} {X : MixedSampleSpace → ∀ α, Δ α} (h : IsUniformLocal (pairVariables A X)) :
    (∀ α, IsUniformLocal fun o => (A o α, X o α)) ∧ MutuallyIndependent fun α o => (A o α, X o α) := by
  have hu : IsUniformLocal (fun o (α : σ) => (A o α, X o α)) :=
    FamilyOperations.comapGt (f := fun p α => (p.1 α, p.2 α))
      (FamilyOperations.uniqueApplySymmApply
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact iffCardSubmoduleIndep.1 hu

theorem restrictGtCard {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (hLogLePow_11 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ α, w.AtTopMeasureCondition sc (Qs α) (as α)) {ζ : ∀ α, NeZeroFamZModCellData w sc (qs α) (as α)} (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α)) :
    CondSuccCondition (restrictImpl 1 qs (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
      (oneInProof sc 1 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, modInProof⟩ := isRatLeSqrt (∀ α, ZMod (Qs α)) hX.1
  have eqvInProof_52 : IsUniformLocal (pairVariables X A) := indepIff.2 ⟨hX, hA, modInProof.symm⟩
  have hIndepIffIdentity_11 : IsUniformLocal (pairVariables A X) := indepIff.2 ⟨hA, hX, modInProof⟩
  obtain ⟨hcu, hci⟩ := toFunInvFunGt_4 hIndepIffIdentity_11
  have hXs := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  have hAs := (iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA
  have hSubmoduleMatrixEqFam_2 : IsFixedByStabilizer X ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) := (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).fix X hX
  have hNMembership : IsPolarToInvariants ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) := matrixCondition_2 ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).mean X hX)
  have hcancelImpl : projFixedByStabilizer X ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A) =
      (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X :=
    ArtinLSeries.MatrixDimDimData.xIdentity_27 w.A.toGaussianGeometry hX.1 hA.1 modInProof.symm hNMembership hSubmoduleMatrixEqFam_2 1
  show dist ((push (famZMod_5 1 qs (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X) _ ≤ _
  rw [pushIdentity _ X A eqvInProof_52, ← hcancelImpl]
  refine (MatrixTranslateIsSymmPhaseCases.distBound_34 X _ _).trans ?_
  show dist (FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => zMod_2 (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A)
    (FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A) ≤ _
  have hF : entropyFiltration w.A.toGaussianGeometry A = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry fun o => A o α :=
    (spanIdentity_11 w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set submoduleExpIdentity_31 : ∀ α, MixedSampleSpace → ZMod (Qs α) × ZMod (qs α) := fun α o => (A o α, X o α) with hBoundedDegreeIdentity
  set x : σ → w.A.M.F := fun α => (J α).Y (mvPolynomialPolynomial_2 (fun o => A o α) (lieLeNorm fun o => X o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry fun o => A o α with hf
  have hS : ∀ α, (fun o => zMod_2 (A o) (X o) α) = mvPolynomialPolynomial_2 (fun o => A o α) (lieLeNorm fun o => X o α) := by
    intro α
    funext o
    simp [zMod_2, mvPolynomialPolynomial_2, lieLeNorm]
  have hJImpl : FamImpl.spanUniv_5 (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun o => zMod_2 (A o) (X o)) = boxSum Finset.univ x := by
    unfold FamImpl.spanUniv_5
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have hZImpl : FamImpl.spanUniv_5 (fun α => (ζ α).toFamImpl) X = boxSum Finset.univ x' := rfl
  rw [hJImpl, hZImpl]
  have hmem : ∀ α, x α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧ x' α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧
      f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := by
    intro α
    have hPowEqDrop : IsUniformLocal fun o => A o α := hAs.1 α
    have hHyx_2 : IsUniformLocal fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (lieLeNorm fun o => X o α) :=
      ((indepIff (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lieLeNorm, h])
    have factInProof_2 : IsUniformLocal (mvPolynomialPolynomial_2 (fun o => A o α) (lieLeNorm fun o => X o α)) := ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.indepEquiv hPowEqDrop hind
    have hSfLeMul : IsDeterminedBy (mvPolynomialPolynomial_2 (fun o => A o α) (lieLeNorm fun o => X o α)) (submoduleExpIdentity_31 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [mvPolynomialPolynomial_2, lieLeNorm]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ factInProof_2).mono hSfLeMul, (J α).mean _ factInProof_2⟩,
      ⟨((ζ α).fix _ hHyx_2).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ hHyx_2⟩,
      ⟨(submoduleMatrix_3 hPowEqDrop.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using FamImpl.valueEqZero_61 (w := w) (1 : ℝ≥0) _ hPowEqDrop
  have hxf : ∀ α, x α ⊞₂ f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hMvPolynomialIdentity_35 : ∀ α, x' α ⊞₂ f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(distIdentity_18 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (distIdentity_18 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (distIdentity_18 w.A hci hxf hMvPolynomialIdentity_35).1
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hAlgebraMapNeMapNeZero_2 : 0 < sc.T := by linarith
  have hLogLePow_16 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h3 := Real.sq_sqrt hAlgebraMapNeMapNeZero_2.le
    have h2 : (2 : ℝ) ≤ √sc.T := by nlinarith [Real.sqrt_nonneg sc.T, sc.tEqLeSelfPowLe]
    nlinarith [Real.sqrt_nonneg sc.T]
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Qs α) (hQ α) ((hLogLePow_11 α).trans hLogLePow_16) (J α) (fun o => A o α) (fun o => X o α) (hcu α)
  have hT : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hd2Impl : dist (boxSum Finset.univ fun α => x α ⊞₂ f α) (boxSum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hd1Impl : dist (boxSum Finset.univ fun α => x α ⊞₂ f α) (boxSum Finset.univ fun α => x' α ⊞₂ f α) ≤
      1 / sc.T * √(Fintype.card σ) := by
    have h := Real.sqrt_le_sqrt hd2Impl
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hErrBound : 1 / sc.T ≤ oneInProof sc 1 := by
    unfold oneInProof
    have h1 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1
  exact hd1Impl.trans (mul_le_mul_of_nonneg_right hErrBound (Real.sqrt_nonneg _))

end ArtinLSeries.ResidueFamilyEstimates
