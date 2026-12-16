import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition6
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ExistsLift
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition4
import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SubmoduleZModCondition_9

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section htsInProof_4
variable [Fact p.Prime]

def matrixInProof_247 (α γ : σ) (y : WittVectorSubfieldCarrier p) : Matrix σ σ (WittVectorSubfieldCarrier p) := 1 + Matrix.single α γ y

theorem matrixIdentity_485 [Fintype σ] {α γ : σ} (hNeInProof : α ≠ γ) (x y : WittVectorSubfieldCarrier p) : matrixInProof_247 α γ x * matrixInProof_247 α γ y =
    matrixInProof_247 α γ (x + y) := by
  simp only [matrixInProof_247, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hNeInProof.symm, add_zero,
    Matrix.single_add]
  abel

theorem isUnitMatrix_4 [Fintype σ] {α γ : σ} (hNeInProof : α ≠ γ) (y : WittVectorSubfieldCarrier p) : IsUnit (matrixInProof_247 α γ y) :=
  IsUnit.of_mul_eq_one (matrixInProof_247 α γ (-y)) (by
      rw [matrixIdentity_485 hNeInProof, add_neg_cancel, matrixInProof_247, Matrix.single_zero, add_zero])

theorem wittVectorConstantCoeff_3 [Fintype σ] {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (h : IsUnit w) : OrthonormalCondition w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold OrthonormalCondition
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem updateRowEqMatrix {α γ : σ} (hNeInProof : α ≠ γ) (y : WittVectorSubfieldCarrier p) :
    (1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α
        (Pi.single α (1 : WittVectorSubfieldCarrier p) + y • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)) =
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
  simp only [matrixInProof_444, matrixInProof_247, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem matrixEqUpdate_2 [Fintype σ] {n : ℕ} (E : σ → MixedSampleSpace → ZMod (p ^ n)) {α γ : σ} (hNeInProof : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixInProof_444 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixInProof_444, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [matrixInProof_444, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem subMembershipBound_4 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : subMembership b l' ≤ subMembership b l := by
  unfold subMembership
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def matrixInProof_274 (γ : σ) (s : WittVectorSubfieldCarrier p) (w : Matrix σ σ (WittVectorSubfieldCarrier p)) : Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnitMatrix_3 [Fintype σ] (γ : σ) {s : WittVectorSubfieldCarrier p} (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)}
    (hw : IsUnit w) :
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
    matrixInProof_90 γ t (matrixInProof_274 γ (WittVector.teichmuller p
        ((t⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p)) (matrixInProof_247 α γ z)) =
      matrixInProof_247 α γ (z * WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)) := by
  have ht : WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p) * WittVector.teichmuller p
      ((t⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, hNeInProof,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hEvalEqZero_3 : r = α
      · subst hEvalEqZero_3; simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hr, mul_comm]
      · simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hr, Ne.symm hEvalEqZero_3,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [matrixInProof_90, matrixInProof_274, matrixInProof_247, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem matrixIdentity_513 (γ : σ) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_90 γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) =
        matrixInProof_274 γ (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)) 1 := by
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

theorem matrixIdentity_457 (hU : SubmoduleZModCondition_10 ξ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : WittVectorSubfieldCarrier p}
    (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (hE : IsUniformLocal fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (matrixInProof_274 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (wittVectorConstantCoeff_3 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem zModIdentity_109 (lim : PrimeSubfieldCondition_2) (hξ : BaseSubmoduleZModRuleData ζ ξ) (hU : SubmoduleZModCondition_10 ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (hNeInProof : α ≠ γ) (i : ℕ) (hlev : ∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m)
    (k : ℕ) :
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
    have hEImpl : IsUniformLocal fun ω β => ∑ δ, ((matrixInProof_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixInProof_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert CombToNNRealTheory.updateGt hE hNeInProof isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hInsert : ∀ m, subMembership (fun l => a (α, l)) (m + (i + j)) ≤ subMembership (fun l => a (γ, l)) m := fun m =>
      (subMembershipBound_4 _ (by omega)).trans (hlev m)
    have hmid : ξ E (matrixInProof_247 α γ z) a = ζ E a := by
      have e : matrixInProof_247 α γ z = matrixInProof_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixInProof_444 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
        have hz' : (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : WittVectorSubfieldCarrier p) = z := by
          simp only [z]; push_cast; ring
        rw [matrixIdentity_436, matrixIdentity_485 hNeInProof, hz']
      rw [e, ← hξ.pull E _ _ a hE hEImpl (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeInProof _)),
        ih (j + 1) (by omega) _ (χ' * s) hEImpl, hF, hξ.mvPolynomialDvdAeval E a α γ (i + j) 1 hNeInProof hE hInsert]
    obtain ⟨N, -, hN⟩ := hξ.submoduleLeSum E γ hE
    have hA := hN (matrixInProof_274 γ s (matrixInProof_247 α γ z)) a u
        (wittVectorConstantCoeff_3 (isUnitMatrix_3 γ hs (isUnitMatrix_4 hNeInProof z)))
    beta_reduce at hA
    rw [matrixIdentity_421 hNeInProof, hz, matrixIdentity_457 hU E a γ hs hE (isUnitMatrix_4 hNeInProof z),
        hmid] at hA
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

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SubmoduleZModCondition_22

variable {p : ℕ} [Fact p.Prime]

theorem distIdentity_101 {L : Type*} [CompleteRankLattice L] (e : ArithmeticProofFramework.PrimePowerModules.subgroupInProof_17 L) (x y : L2Filtration L) :
    dist (e • x) (e • y) = dist x y :=
  L2Filtration.distIdentity_50 _ _ _ (ArithmeticProofFramework.PrimePowerModules.subgroupInProof_17.matrixIdentity_9 e x y)

def matrixInProof_420 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem matrixEqInr_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixInProof_420 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixInProof_420, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem inrGt_11 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → MixedSampleSpace → ZMod q} (hY : IsUniformLocal fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    IsUniformLocal fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem zModToFunGt_5 {q : ℕ} [NeZero q] {E : MixedSampleSpace → ZMod q} (hE : IsUniformLocal E) : IsUniformLocal fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem matrixGt_28 {C : Type} (w : Matrix Unit C (WittVectorSubfieldCarrier p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    OrthonormalCondition w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem inrIdentity_30 {W : ResidueGeometry.ResidueGaussianGeometry p} [NeZero p] {n : ℕ} {ζ : BotStepLinesCases W n}
    {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (rule : BaseSubmoduleZModBotData ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → MixedSampleSpace → ZMod (p ^ n)} (hY : IsUniformLocal fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixInProof_420 b l d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zModToFunGt_5 (inrGt_11 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixInProof_420 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => matrixEqInr_3 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixInProof_420 b l d) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) a hY
    (by simpa only [matrixEqInr_3] using hU)
    (matrixGt_28 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem subLeLog_6 {q : ℕ} {U X X' : MixedSampleSpace → ZMod q} (hX : ResidueGeometry.Loc X) (hX' : ResidueGeometry.Loc X')
    (d : ℤ) :
    ResidueGeometry.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ ResidueGeometry.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact ResidueGeometry.logIdentityCardBoundLe ((hX.evalEqZero hX').rootSharpMordellConjecture fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem singleLeMul_2 {W : ResidueGeometry.ResidueGaussianGeometry p} [NeZero p] {n : ℕ} {ζ : BotStepLinesCases W n}
    {ξ : SubmoduleZModCarrier W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : BaseSubmoduleZModBotData ζ ξ κ) (hz : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → MixedSampleSpace → ZMod (p ^ n)} {V : B → MixedSampleSpace → ZMod (p ^ n)}
    (hY : IsUniformLocal fun ω α => Sum.elim Z V α ω) (hY' : IsUniformLocal fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((matrixInProof_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixInProof_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(ResidueGeometry.H fun ω => Z k ω - Z' k ω) := by
  rw [inrIdentity_30 rule hY, inrIdentity_30 rule hY']
  refine (hz.mod _ _ _ (inrGt_11 hY b k d) (inrGt_11 hY' b k d)).trans ?_
  have hZImpl : ResidueGeometry.Loc fun ω => Z k ω := hY.1.rootSharpMordellConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : ResidueGeometry.Loc fun ω => Z' k ω := hY'.1.rootSharpMordellConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hH := subLeLog_6 (U := V b) hZImpl hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem matrixSubfield_2 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixInProof_184 b k c (0 : ResidueGeometry.PrimeFieldClosure p) = (matrixInProof_420 b k 0).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
  ext u x
  rcases x with x | x <;> simp [matrixInProof_184, matrixInProof_420, Pi.single_apply]

theorem inrMatrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_90 (Sum.inr b) t (matrixInProof_184 b k c (t : ResidueGeometry.PrimeFieldClosure p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p) * (matrixInProof_420 b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → WittVectorSubfieldCarrier p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixInProof_184, matrixInProof_420, matrixInProof_90, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

end SubmoduleZModCondition_22

open SubmoduleZModCondition_22 SubfieldMatrixCondition in
theorem ruleHY : SubmoduleZModCondition_22 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hdescInProof b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [matrixSubfield_2]
    exact singleLeMul_2 rule hz hY hY' b k 0 j
  set submoduleInProof_36 : (ResidueGeometry.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set r := (matrixInProof_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hdescInProof b
  have coreInProof_95 : OrthonormalCondition (matrixInProof_184 b k c t) := matrixGt_28 _ (Sum.inr b) (by simp [matrixInProof_184])
  have mulLeAdd : OrthonormalCondition r := matrixGt_28 _ (Sum.inr b) (by simp [r, matrixInProof_420])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => submoduleInProof_36.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → MixedSampleSpace → ZMod (p ^ n)}, (IsUniformLocal fun ω α => Y α ω) →
      ξ Y (matrixInProof_90 (Sum.inr b) submoduleInProof_36 (matrixInProof_184 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (submoduleInProof_36 : ResidueGeometry.PrimeFieldClosure p) from rfl, inrMatrix]
    exact rule.unit _ _ _ _ hY mulLeAdd hu
  set T := fun D => ArithmeticProofFramework.PrimePowerModules.subgroupSub (N.tor p D (adjoinRoot D submoduleInProof_36))
  have tendstoGtEval : ∀ {Y : A ⊕ B → MixedSampleSpace → ZMod (p ^ n)}, (IsUniformLocal fun ω α => Y α ω) →
      MatrixSubfieldCondition ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, CondSuccCondition (T D • ξ Y (matrixInProof_184 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixInProof_184 b k c t) a submoduleInProof_36 coreInProof_95
  obtain ⟨c₁, h₁⟩ := tendstoGtEval hY hN
  obtain ⟨c₂, h₂⟩ := tendstoGtEval hY' hN'
  have hDistIdentity_18 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → CondSuccCondition y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hNlt p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hPowBound_73, hPowBound_75, hValueNonnegIdentity, hComputable_16⟩ := (h₁.and
      (h₂.and ((powBoundInProof_241 (p := p) c₁ (half_pos hε)).and
    (powBoundInProof_241 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistIdentity_18 _ _ _ (half_pos hε).le (hPowBound_73.mono hValueNonnegIdentity)
  have d₂ := hDistIdentity_18 _ _ _ (half_pos hε).le (hPowBound_75.mono hComputable_16)
  have bound := singleLeMul_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← distIdentity_101 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixInProof_184 b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixInProof_184 b k c t) a)]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end
