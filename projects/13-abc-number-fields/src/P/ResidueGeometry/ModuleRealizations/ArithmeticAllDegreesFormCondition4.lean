import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition
import P.ResidueGeometry.ModuleRealizations.Matrix4
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition6
import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (CondSuccCondition subgroupSub MatrixZModCondition)

namespace SubmoduleZModCondition_14

variable {p : ℕ} [Fact p.Prime]

open ArithmeticAllDegreesFormCondition_4

theorem matrixEqOne_51 {σ : Type} [DecidableEq σ] (α γ : σ) :
    matrixInProof_266 α γ (0 : WittVectorSubfieldCarrier p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixInProof_266, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixInProof_266, Matrix.updateRow_ne hk]

theorem matrixIdentity_472 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))) =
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
    (matrixInProof_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) =
        matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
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

theorem updateGt_4 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → MixedSampleSpace → ZMod q}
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
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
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
    have pull := hR.pull E (matrixInProof_266 α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (MatrixIsUnitCondition.isUnitWittVector 1 (by simp))
    have e : 1 * (matrixInProof_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) =
        matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
      rw [Matrix.one_mul, matrixIdentity_433]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.mvPolynomialDvdAeval E a α γ i 1 hNeInProof hE hlev)
  by_cases ht : t = 0
  · subst ht
    have e : matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, matrixEqOne_51]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (ResidueGeometry.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  have submoduleInProof_36 : WittVector.teichmuller p t = WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p) := rfl
  have diag : ∀ E' : σ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p))))
          a = ζ E' a := by
    intro E' hEImpl
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) γ u) hEImpl
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) γ u k : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
            ResidueGeometry.PrimeFieldClosure p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResidueGeometry.PrimeFieldClosure p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := primeCondition_23 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (SubfieldMatrixCondition.isUnitMatrix γ u) diag E _ hE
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
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| SubmoduleZModCondition_6.yIdentity_6
      lim N (keep a) _ h

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework Arithmetic.AllDegreesForm

namespace ArithmeticAllDegreesFormCondition_3

variable {p : ℕ} [Fact p.Prime]

theorem zDivisibility {x : WittVectorSubfieldCarrier p} (hx : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  have hkerImpl : x ∈ RingHom.ker (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hkerImpl

def subfieldInProof_84 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (ResidueGeometry.PrimeFieldClosure p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p)).unit

theorem subfieldEqCoeff {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (subfieldInProof_84 hu : ResidueGeometry.PrimeFieldClosure p) =
    u.coeff 0 := by
  simp [subfieldInProof_84, WittVector.constantCoeff_apply]

def wittVectorTeichmuller_4 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : WittVectorSubfieldCarrier p :=
  WittVector.teichmuller p (((subfieldInProof_84 hu)⁻¹ : (ResidueGeometry.PrimeFieldClosure p)ˣ) : ResidueGeometry.PrimeFieldClosure p) * u

theorem wittVectorEqU {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) :
    WittVector.teichmuller p (subfieldInProof_84 hu : ResidueGeometry.PrimeFieldClosure p) * wittVectorTeichmuller_4 hu = u := by
  rw [wittVectorTeichmuller_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem coeffEqOne_8 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (wittVectorTeichmuller_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittVectorTeichmuller_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← subfieldEqCoeff hu,
        Units.inv_mul]

theorem subDivisibility_6 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (p : WittVectorSubfieldCarrier p) ∣ wittVectorTeichmuller_4 hu - 1 := by
  apply zDivisibility
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      coeffEqOne_8, sub_self]

theorem isUnitInProof_36 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : IsUnit (wittVectorTeichmuller_4 hu) :=
  ((subfieldInProof_84 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrixDiagonal_2 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittVectorSubfieldCarrier p}
    (hvImpl : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) :
             OrthonormalCondition (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, hvImpl, one_mul,
      WittVector.constantCoeff_apply]
  unfold OrthonormalCondition
  rw [hrows]
  exact hw

end ArithmeticAllDegreesFormCondition_3

open ArithmeticAllDegreesFormCondition_3 in
theorem subfieldMatrix : ArithmeticAllDegreesFormCondition_3 := by
  intro hNlt lamInProof_84 constantCoeffApply hOne p _ _ W n ζ ξ κ hn hp2 hex hdescInProof hT A σ _ _ _ Z w a u hZImpl hw hu
  classical
  set t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => subfieldInProof_84 (hu α)
  set v : σ → WittVectorSubfieldCarrier p := fun α => wittVectorTeichmuller_4 (hu α)
  have hmat : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        wittVectorEqU]
  have matrixInProof_964 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hIsUnitEqBy_2 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnitInProof_36 (hu α)
  rw [hmat, lamInProof_84 hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT _ a matrixInProof_964
      (fun E hE => constantCoeffApply hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT E a t hE) Z _ hZImpl
      (matrixDiagonal_2 (fun α => coeffEqOne_8 (hu α)) hw),
    lamInProof_84 hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT _ a hIsUnitEqBy_2
      (fun E hE => hOne hNlt p W n ζ ξ κ hn hp2 hex hdescInProof hT E a v hE fun α =>
          subDivisibility_6 (hu α)) Z w hZImpl hw]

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

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

def matrixInProof_460 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r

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

def ArithmeticAllDegreesFormCondition_60 : Prop := PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → ∀ l, SubmoduleZModCondition_20 ξ l →
    SubmoduleZModCondition_21 ξ l

def SubmoduleZModCondition_22 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ →
  ∀ κ₁ l, SubmoduleZModSmulOnePointData ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)) (V : B → MixedSampleSpace → ZMod (p ^ n)),
    IsUniformLocal (fun ω α => Sum.elim Z V α ω) → IsUniformLocal (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, MatrixSubfieldCondition ζ ξ (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCondition ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : ResidueGeometry.PrimeFieldClosure p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (matrixInProof_184 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixInProof_184 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(ResidueGeometry.H fun ω => Z k ω - Z' k ω)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework.Ultralimits Arithmetic.AllDegreesForm

def ArithmeticAllDegreesFormCondition_55 : Prop := PrimeSubfieldCondition_2 → PrimeSubfieldCondition_4 → PrimeNeZeroCondition_41 → SubmoduleZModCondition_22 →
  PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → ∀ κ₁ l, SubmoduleZModSmulOnePointData ζ κ κ₁ l → SubmoduleZModCondition_20 ξ l

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open Arithmetic.AllDegreesForm

theorem limRule_5 (digits : PrimeSubfieldCondition_4) (meanInProof : PrimeNeZeroCondition_41) (leaf : SubmoduleZModCondition_22)
    (matrixInProof_460 : ArithmeticAllDegreesFormCondition_55) (reduce : ArithmeticAllDegreesFormCondition_60) : LamCondition_9 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixInProof_460 lim digits meanInProof leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace ArithmeticAllDegreesFormCondition_60

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem distLeSum_11 (rule : BaseSubmoduleZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmoduleZModCondition_20 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n))
        (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (hZ' : IsUniformLocal fun ω α => Z' α ω) (hw : OrthonormalCondition w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have valuationCondition_11 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hNeInProof : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hNeInProof 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : OrthonormalCondition (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hZImpl hw valuationCondition_11, rule.sub Z' w i _ hZ' hw valuationCondition_11, restrict]
  exact one Z Z' _ x.2 hZImpl hZ' frame

theorem matrixIdentityEqOne_2 (rule : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hY : IsUniformLocal fun ω α => Y α ω)
    (hw : OrthonormalCondition w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem filterLeDist (rule : BaseSubmoduleZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmoduleZModCondition_20 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
        (a : σ × Fin n → ℝ≥0)
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (hZ' : IsUniformLocal fun ω α => Z' α ω) (hw : OrthonormalCondition w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(ResidueGeometry.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, matrixIdentityEqOne_2 rule Z w hZImpl hw, matrixIdentityEqOne_2 rule Z' w hZ' hw, RadialMetricAction.distIdentity]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hZImpl hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hZImpl hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [RadialMetricAction.distIdentity]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (distLeSum_11 rule one Z Z' w hZImpl hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end ArithmeticAllDegreesFormCondition_60

theorem ruleHZ : ArithmeticAllDegreesFormCondition_60 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hZImpl hZ' hw
  exact ArithmeticAllDegreesFormCondition_60.filterLeDist rule one Z Z' w a hZImpl hZ' hw

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end
