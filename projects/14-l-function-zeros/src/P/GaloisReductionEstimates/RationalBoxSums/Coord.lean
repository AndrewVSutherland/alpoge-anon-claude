module

public import P.ResidueBoxFamilies.OrderReduction.TopValLt
import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
import P.ResidueBoxFamilies.FamilyOperations.MonomialSplitting
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ValLtAddMulDivLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace SqrtEqZeroAddMulDivLeftTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem projIdentitySmulEq {Γ : Type} (X : MixedSampleSpace → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    projFixedByStabilizer X (K • z) = K • projFixedByStabilizer X z := by
  have hc := submoduleMatrixIsClosed (X := w.A.M.F) X
  have hp := projIdentity hc.1 hc.2 z
  refine DependsOnIndATheory.projEqU hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [matrixIdentity_4, matrixIdentity_4]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [valuationIdentity_3, matrixIdentity_9, show projFixedByStabilizer X z = IsCompleteCAT0.proj {y | IsFixedByStabilizer X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem pushIdentity_26 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : FamImpl w (Γ × Φ)} (X : MixedSampleSpace → Γ)
    (h : ∀ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U) → y.Y (pairVariables X U) = y'.Y (pairVariables X U)) :
    (FamilyOperations.push y).Y X = (FamilyOperations.push y').Y X := by
  show FamilyOperations.submoduleInProof_145 y X = FamilyOperations.submoduleInProof_145 y' X
  unfold FamilyOperations.submoduleInProof_145
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem existsSubmodule_64 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : MixedSampleSpace → Γ}
    (hX : IsUniformLocal X) : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U) := by
  obtain ⟨U, hU, hi⟩ := isRatLeSqrt Φ hX.1
  exact ⟨U, indepIff.2 ⟨hX, hU, hi.symm⟩⟩

theorem zModIdentity_332 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((algebraicIndependentAlgebraic n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [powIdentity_163 hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem powIdentity_697 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (algebraicIndependentAlgebraic n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [powIdentity_163 hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def coordImpl {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : FamImpl w (ZMod (2 ^ j))) :
    FamImpl w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  FamilyOperations.distDistBound ρ Prod.snd
    (FamilyOperations.comapSubmodule _ (FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveInProof_5 hnj))) (FamImpl.smul θ F))

theorem pushCoord {sc : UltrafilterTendstoAtTopRepData} {j : ℕ} (hj : sc.n ≤ j) (F : FamImpl w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : MixedSampleSpace → ZMod (2 ^ j), IsUniformLocal B →
      dist (projFixedByStabilizer (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • entropyFiltration w.A.toGaussianGeometry fun o => (B o).val / 2 ^ sc.n))
        (entropyFiltration w.A.toGaussianGeometry fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    FamilyOperations.CondSuccCondition (FamilyOperations.push (coordImpl hj θ (θ * (sc.T ^ 2).toNNReal) F)) (FamImpl.filterLocal θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := existsSubmodule_64 (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : IsUniformLocal (pairVariables A hex.choose) := hex.choose_spec
  have hpushImpl : (FamilyOperations.push (coordImpl hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      projFixedByStabilizer A ((coordImpl hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (pairVariables A hex.choose)) := by
    show FamilyOperations.submoduleInProof_145 _ A = _
    rw [FamilyOperations.submoduleInProof_145, dif_pos hex]
  have hB : IsUniformLocal fun o => algebraicIndependentAlgebraic sc.n j (A o, hex.choose o) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveInProof_5 hj))) _ hU
  have hlowImpl : (fun o => ((algebraicIndependentAlgebraic sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => zModIdentity_332 hj (A o, hex.choose o)
  have hAddBound_17 : entropyFiltration w.A.toGaussianGeometry (fun o => (algebraicIndependentAlgebraic sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      entropyFiltration w.A.toGaussianGeometry hex.choose := by
    have e : (fun o => (algebraicIndependentAlgebraic sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => powIdentity_697 hj (A o, hex.choose o)
    rw [e]
    exact leAntisymmSetoidBoundEq (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [hlowImpl, hAddBound_17] at h1
  have hY : (coordImpl hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (pairVariables A hex.choose) =
      θ • (F.Y (fun o => algebraicIndependentAlgebraic sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • entropyFiltration w.A.toGaussianGeometry hex.choose) := by
    rw [boxIdentity, ← mul_smul]
    rfl
  rw [hpushImpl, hY, projIdentitySmulEq]
  show dist (θ • _) (θ • entropyFiltration w.A.toGaussianGeometry A) ≤ _
  rw [RadialMetricAction.dist_smul_eq_mul]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def imLmEqReLm {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, FamImpl w (ZMod (2 ^ k i))) :
    ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => coordImpl (hk α.2) θ ρ (F α.2)

theorem sqrtIdentity_20 {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end SqrtEqZeroAddMulDivLeftTheory

theorem pushComapSubmodule {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AtTopMeasureCondition sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : MixedSampleSpace → ZMod (2 ^ k i), IsUniformLocal B →
      dist (projFixedByStabilizer (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • entropyFiltration w.A.toGaussianGeometry fun o => (B o).val / 2 ^ sc.n))
        (entropyFiltration w.A.toGaussianGeometry fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    FamilyOperations.CondSuccCondition
      (FamilyOperations.push (FamilyOperations.add
        (FamilyOperations.comapSubmodule (topInProof_29 (κ := κ) hk) (FamilyOperations.uniqueApplySymmApply (topInProof_29 (κ := κ) hk))
          (FamImpl.smul θ (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (FamilyOperations.distDistBound (θ * (sc.T ^ 2).toNNReal) Prod.snd FamilyOperations.aevalIff)))
      (FamImpl.filterLocal θ) (θ * Real.sqrt (Fintype.card (matrixInProof_2 κ m) * E)) := by
  have hN := FamilyOperations.CondSuccCondition.productSubmodules (F := fun α => FamilyOperations.push (SqrtEqZeroAddMulDivLeftTheory.imLmEqReLm (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl) α))
    (F' := fun _ : matrixInProof_2 κ m => FamImpl.filterLocal (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => SqrtEqZeroAddMulDivLeftTheory.pushCoord (hk α.2) _ θ (htop α.2)
  rw [SqrtEqZeroAddMulDivLeftTheory.sqrtIdentity_20] at hN
  intro X hX
  obtain ⟨hHyx_2, singleInProof_50⟩ := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  have hR : (FamImpl.filterLocal (w := w) θ).Y X =
      (FamImpl.productSubmodules fun _ : matrixInProof_2 κ m => FamImpl.filterLocal (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • entropyFiltration w.A.toGaussianGeometry X = boxSum Finset.univ fun α => θ • entropyFiltration w.A.toGaussianGeometry fun o => X o α
    rw [← ResidueGeometry.spanIdentity_3, ZeroFreeHalfPlane.spanIdentity_11 w.A singleInProof_50 fun α => (hHyx_2 α).1]
  rw [SqrtEqZeroAddMulDivLeftTheory.pushIdentity_26 (y' := FamilyOperations.comapSubmodule FamilyOperations.equivArrowProdEquivProdArrow (FamilyOperations.uniqueApplySymmApply FamilyOperations.equivArrowProdEquivProdArrow)
      (FamImpl.productSubmodules (SqrtEqZeroAddMulDivLeftTheory.imLmEqReLm (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl))) X ?_,
    FamilyOperations.pushEqFam _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : IsUniformLocal fun o => FamilyOperations.equivArrowProdEquivProdArrow (pairVariables X U o) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply FamilyOperations.equivArrowProdEquivProdArrow) _ hU
  have hUuImpl : IsUniformLocal U := (indepIff.1 hU).2.1
  obtain ⟨-, hIndepEqAlgebraicIndependent⟩ := (iffCardSubmoduleIndep (E := fun α o => U o α)).1 hUuImpl
  have hP := MeanFixTheory.famIdentity_20
    (fun α : matrixInProof_2 κ m => FamilyOperations.comapSubmodule _ (FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveInProof_5 (hk α.2))))
      (FamImpl.smul θ (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV hIndepEqAlgebraicIndependent
  refine Eq.trans ?_ hP.symm
  change (θ • FamImpl.spanUniv_5 _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • entropyFiltration w.A.toGaussianGeometry _) = _
  rw [xIdentity]
  unfold FamImpl.spanUniv_5
  rw [ResidueGeometry.spanIdentity_3]
  rfl

end ArtinLSeries.Filter.ValLtAddMulDivLeftTheory
