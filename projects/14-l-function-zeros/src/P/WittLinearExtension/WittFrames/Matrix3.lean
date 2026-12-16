module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.ModuleRealization.SuccWittVector
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ExistsLift
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SubmoduleZModCondition_9

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section htsInProof_4
variable [Fact p.Prime]

def matrixInProof_247 (α γ : σ) (y : WittVectorSubfieldCarrier p) : Matrix σ σ (WittVectorSubfieldCarrier p) := 1 + Matrix.single α γ y

theorem matrixIdentity_485 [Fintype σ] {α γ : σ} (hNeInProof : α ≠ γ) (x y : WittVectorSubfieldCarrier p) : matrixInProof_247 α γ x * matrixInProof_247 α γ y = matrixInProof_247 α γ (x + y) := by
  simp only [matrixInProof_247, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hNeInProof.symm, add_zero,
    Matrix.single_add]
  abel

theorem isUnitMatrix_4 [Fintype σ] {α γ : σ} (hNeInProof : α ≠ γ) (y : WittVectorSubfieldCarrier p) : IsUnit (matrixInProof_247 α γ y) :=
  IsUnit.of_mul_eq_one (matrixInProof_247 α γ (-y)) (by rw [matrixIdentity_485 hNeInProof, add_neg_cancel, matrixInProof_247, Matrix.single_zero, add_zero])

theorem wittVectorConstantCoeff_3 [Fintype σ] {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (h : IsUnit w) : OrthonormalCondition w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold OrthonormalCondition
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem updateRowEqMatrix {α γ : σ} (hNeInProof : α ≠ γ) (y : WittVectorSubfieldCarrier p) :
    (1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α (Pi.single α (1 : WittVectorSubfieldCarrier p) + y • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)) =
      matrixInProof_247 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [matrixInProof_247, Matrix.updateRow_apply, hNeInProof.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [matrixInProof_247, Matrix.updateRow_apply, hc, Matrix.one_apply_ne hNeInProof]
      · simp [matrixInProof_247, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [matrixInProof_247, Matrix.updateRow_apply, hr, Ne.symm hr]


def matrixInProof_444 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem matrixIdentity_436 (α γ : σ) (c : ℤ) :
    (matrixInProof_444 α γ c).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_247 α γ (c : WittVectorSubfieldCarrier p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixInProof_444, matrixInProof_247, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem matrixEqUpdate_2 [Fintype σ] {n : ℕ} (E : σ → MixedSampleSpace → ZMod (p ^ n)) {α γ : σ} (hNeInProof : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixInProof_444 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixInProof_444, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixInProof_444, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem subMembershipBound_4 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : subMembership b l' ≤ subMembership b l := by
  unfold subMembership
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def matrixInProof_274 (γ : σ) (s : WittVectorSubfieldCarrier p) (w : Matrix σ σ (WittVectorSubfieldCarrier p)) : Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnitMatrix_3 [Fintype σ] (γ : σ) {s : WittVectorSubfieldCarrier p} (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (hw : IsUnit w) :
    IsUnit (matrixInProof_274 γ s w) := by
  have e : matrixInProof_274 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [matrixInProof_274, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem matrixIdentity_421 {α γ : σ} (hNeInProof : α ≠ γ) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) (z : WittVectorSubfieldCarrier p) :
    matrixInProof_90 γ t (matrixInProof_274 γ (WittVector.teichmuller p ((t⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p)) (matrixInProof_247 α γ z)) =
      matrixInProof_247 α γ (z * WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)) := by
  have ht : WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p) * WittVector.teichmuller p ((t⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, hNeInProof,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hEvalEqZero_3 : r = α
      · subst hEvalEqZero_3; simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hr, mul_comm]
      · simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hr, Ne.symm hEvalEqZero_3, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem matrixIdentity_513 (γ : σ) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_90 γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) = matrixInProof_274 γ (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [matrixInProof_90, matrixInProof_274]
    · simp [matrixInProof_90, matrixInProof_274, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [matrixInProof_90, matrixInProof_274, hc]
    · simp [matrixInProof_90, matrixInProof_274, hc, Matrix.one_apply_ne hr]

end htsInProof_4

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n}

theorem matrixIdentity_457 (hU : SubmoduleZModCondition_10 ξ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : WittVectorSubfieldCarrier p}
    (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (hE : IsUniformLocal fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (matrixInProof_274 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (wittVectorConstantCoeff_3 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem zModIdentity_109 (lim : PrimeSubfieldCondition_2) (hξ : BaseSubmoduleZModRuleData ζ ξ) (hU : SubmoduleZModCondition_10 ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (hNeInProof : α ≠ γ) (i : ℕ) (hlev : ∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → MixedSampleSpace → ZMod (p ^ n)) (χ : WittVectorSubfieldCarrier p), (IsUniformLocal fun ω β => E β ω) →
      ξ E (matrixInProof_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeInProof _)) ?_, hξ.base E a hE]
    intro r c
    have e : matrixInProof_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) r c =
        Matrix.single α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ) r c := by
      simp [matrixInProof_247]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := succWittVector p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : WittVectorSubfieldCarrier p) ^ (i + j) * χ = (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (ResidueGeometry.PrimeFieldClosure p)ˣ := Units.mk0 (t 0) h0
    set s : WittVectorSubfieldCarrier p := WittVector.teichmuller p ((u⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p)
    have htsImpl : WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact htsImpl)
    set z : WittVectorSubfieldCarrier p := (p : WittVectorSubfieldCarrier p) ^ (i + j) + (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p) = (p : WittVectorSubfieldCarrier p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := htsImpl
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * χ') * hts'
    have hF := matrixEqUpdate_2 (p := p) E hNeInProof (i + j)
    have hEImpl : IsUniformLocal fun ω β => ∑ δ, ((matrixInProof_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixInProof_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert CombToNNRealTheory.updateGt hE hNeInProof isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hInsert : ∀ m, subMembership (fun l => a (α, l)) (m + (i + j)) ≤ subMembership (fun l => a (γ, l)) m := fun m =>
      (subMembershipBound_4 _ (by omega)).trans (hlev m)
    have hmid : ξ E (matrixInProof_247 α γ z) a = ζ E a := by
      have e : matrixInProof_247 α γ z = matrixInProof_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixInProof_444 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
        have hz' : (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : WittVectorSubfieldCarrier p) = z := by
          simp only [z]; push_cast; ring
        rw [matrixIdentity_436, matrixIdentity_485 hNeInProof, hz']
      rw [e, ← hξ.pull E _ _ a hE hEImpl (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeInProof _)),
        ih (j + 1) (by omega) _ (χ' * s) hEImpl, hF, hξ.mvPolynomialDvdAeval E a α γ (i + j) 1 hNeInProof hE hInsert]
    obtain ⟨N, -, hN⟩ := hξ.submoduleLeSum E γ hE
    have hA := hN (matrixInProof_274 γ s (matrixInProof_247 α γ z)) a u (wittVectorConstantCoeff_3 (isUnitMatrix_3 γ hs (isUnitMatrix_4 hNeInProof z)))
    beta_reduce at hA
    rw [matrixIdentity_421 hNeInProof, hz, matrixIdentity_457 hU E a γ hs hE (isUnitMatrix_4 hNeInProof z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) a u (wittVectorConstantCoeff_3 isUnit_one)
    beta_reduce at hB
    rw [matrixIdentity_513, matrixIdentity_457 hU E a γ (IsUnit.of_mul_eq_one _ htsImpl) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end SubmoduleZModCondition_9

open SubmoduleZModCondition_9 in
theorem limInProof : SubmoduleZModCondition_9 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNeInProof hE hlev
  rw [updateRowEqMatrix hNeInProof]
  simpa using zModIdentity_109 lim hξ hU a hNeInProof i hlev n 0 (by omega) E χ hE


end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
