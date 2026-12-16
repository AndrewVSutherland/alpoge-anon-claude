module

public import P.WittLinearExtension.WittFrames.SubmoduleZModCondition
public import P.WittLinearExtension.WittFrames.Matrix
public import P.WittLinearExtension.WittFrames.HruleHbase
public import P.WittLinearExtension.WittFrames.Matrix2
public import P.WittLinearExtension.WittFrames.RuleEventuallyAll
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (CondSuccCondition subgroupSub MatrixZModCondition)

namespace SubmoduleZModCondition_14

variable {p : ℕ} [Fact p.Prime]

open ArithmeticAllDegreesFormCondition_4

theorem matrixEqOne_51 {σ : Type} [DecidableEq σ] (α γ : σ) : matrixInProof_266 α γ (0 : WittVectorSubfieldCarrier p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixInProof_266, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixInProof_266, Matrix.updateRow_ne hk]

theorem matrixIdentity_472 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))) *
        matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixInProof_266, h, mul_comm]
    · simp [matrixInProof_266, Pi.single_apply, hl, h]
  · simp [matrixInProof_266, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem matrixIdentity_433 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixInProof_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixInProof_266, Pi.single_apply]
  · simp [matrixInProof_266, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem matrixEqUpdate_3 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixInProof_266 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixInProof_266, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixInProof_266, Matrix.one_apply, hk]

theorem updateGt_4 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → MixedSampleSpace → ZMod q}
    (hE : IsUniformLocal fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    IsUniformLocal fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (ResidueGeometry.uniqueApplySymmApply f)

end SubmoduleZModCondition_14

open SubmoduleZModCondition_14 ArithmeticAllDegreesFormCondition_4 in
theorem limMatrix : SubmoduleZModCondition_14 := by
  intro lim primeCondition_23 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hNeInProof hE hlev
  show ξ E (matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittVectorSubfieldCarrier p, OrthonormalCondition (matrixInProof_266 α γ c) := fun c =>
    MatrixIsUnitCondition.isUnitWittVector _ (by rw [matrixEqOne_27 hNeInProof]; exact isUnit_one)
  have hU := updateGt_4 hE hNeInProof ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := matrixEqUpdate_3 (p := p) hNeInProof i E
  have int : ξ E (matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → MixedSampleSpace → ZMod (p ^ n) => IsUniformLocal fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixInProof_266 α γ ((p : ℤ) ^ i)) 1 a hE hU' (MatrixIsUnitCondition.isUnitWittVector 1 (by simp))
    have e : 1 * (matrixInProof_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
      rw [Matrix.one_mul, matrixIdentity_433]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.mvPolynomialDvdAeval E a α γ i 1 hNeInProof hE hlev)
  by_cases ht : t = 0
  · subst ht
    have e : matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, matrixEqOne_51]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (ResidueGeometry.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  have submoduleInProof_36 : WittVector.teichmuller p t = WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p) := rfl
  have diag : ∀ E' : σ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p)))) a = ζ E' a := by
    intro E' hEImpl
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) γ u) hEImpl
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) γ u k : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := primeCondition_23 lim p W n ζ ξ κ hn hp hex hR hT _ a (SubfieldMatrixCondition.isUnitMatrix γ u) diag E _ hE
    (frame ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p))) *
      matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p)) =
      matrixInProof_90 γ u (matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) := by
    rw [← matrixIdentity_472 hNeInProof i u, SubfieldMatrixCondition.matrixIdentity_202]
  obtain ⟨N, keep, tor⟩ := hR.submoduleLeSum E γ hE
  have h := tor (matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [submoduleInProof_36]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| SubmoduleZModCondition_6.yIdentity_6 lim N (keep a) _ h

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
