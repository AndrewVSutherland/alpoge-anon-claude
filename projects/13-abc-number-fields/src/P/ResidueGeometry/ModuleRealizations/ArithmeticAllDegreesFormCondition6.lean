import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

def SubmoduleZModCondition_11 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def SubmoduleZModCondition_12 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (t • a) = t • ξ Z w a

def SubmoduleZModCondition_13 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    conePairing (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y

def SubmoduleZModCondition_17 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def SubmoduleZModCondition_7 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → SubMatrixLowRelEqCases (ξ Z w a)

def SubmoduleZModCondition_10 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def SubmoduleZModCondition_19 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) →
        OrthonormalCondition w →
    (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a

def SubmoduleZModCondition_20 (ξ : SubmoduleZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n))
      (v : Matrix Unit A (WittVectorSubfieldCarrier p)) (j : Fin n),
    IsUniformLocal (fun ω α => Z α ω) → IsUniformLocal (fun ω α => Z' α ω) → OrthonormalCondition v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω)

def matrixInProof_184 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : ResidueGeometry.PrimeFieldClosure p) :
    Matrix Unit (A ⊕ B) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t else 0

def MatrixAlgCondition (ξ : SubmoduleZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → MixedSampleSpace → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittVectorSubfieldCarrier p)) (a : ∀ i, τ i × Fin n → ℝ≥0), IsUniformLocal (fun ω α => Z α ω) →
        (∀ i, OrthonormalCondition (L i)) →
    ∃ E : B → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (hΨ : FiniteMassSubmoduleSystem.SubAppCondition Ψ),
        (∀ y, isHomogeneousInProof hΦ (isHomogeneousInProof hΨ y) = y) ∧ ∀ i,
            CondSuccCondition (isHomogeneousInProof hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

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

def MatrixCondition_24 : Prop := PrimeNeZeroCondition_5 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  MatrixAlgCondition ξ (1 : Matrix B B (WittVectorSubfieldCarrier _)) ∧ ∀ g h : Matrix B B (WittVectorSubfieldCarrier _), MatrixAlgCondition ξ g → MatrixAlgCondition ξ h →
      MatrixAlgCondition ξ (g * h)

def MatrixCondition_21 : Prop := PrimeNeZeroCondition_5 fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittVectorSubfieldCarrier p)), (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → MatrixAlgCondition ξ g → MatrixAlgCondition ξ h

def MatrixTransvectionCondition : Prop := PrimeNeZeroCondition_5 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → MatrixAlgCondition ξ (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))

def SubfieldMatrixCondition : Prop := PrimeNeZeroCondition_5 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ), MatrixAlgCondition ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))))

def MatrixDetCondition_9 : Prop := PrimeMatrixCondition_7 → PrimeNeZeroCondition_5 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)), g.det = 1 → MatrixAlgCondition ξ g) →
      SubmoduleZModCondition_4 ξ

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

def ArithmeticAllDegreesFormCondition_11 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_11 ξ ∧ SubmoduleZModCondition_12 ξ

def ArithmeticAllDegreesFormCondition_10 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ κ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_13 ξ κ

def ArithmeticAllDegreesFormCondition_2 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_17 ξ

def SystemLeadCondition_2 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_7 ξ

def MatrixIsUnitCondition : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)),
      IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z (M * w) a = ξ Z w a

def SubmoduleZModCondition_6 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a
      (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ),
    IsUniformLocal (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p)) a = ζ E a

def SubmoduleZModCondition_18 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    IsUniformLocal (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def ArithmeticAllDegreesFormCondition_3 : Prop := PrimeSubfieldCondition_2 → MatrixIsUnitCondition → SubmoduleZModCondition_6 → SubmoduleZModCondition_18 →
  PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_10 ξ

def SubmoduleZModCondition_9 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
    SubmoduleZModCondition_10 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : WittVectorSubfieldCarrier p), α ≠ γ →
    IsUniformLocal (fun ω α => E α ω) → (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * χ) •
        (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p))) a = ζ E a

def ArithmeticAllDegreesFormCondition_4 : Prop := PrimeSubfieldCondition_2 → MatrixIsUnitCondition → SubmoduleZModCondition_9 → PrimeNeZeroCondition_5 fun _ ξ _ =>
    SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_10 ξ →
  SubmoduleZModCondition_19 ξ

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open Arithmetic.AllDegreesForm

theorem frameRule (mul : MatrixCondition_24) (congr : MatrixCondition_21) (fderivEqAdd : MatrixTransvectionCondition)
    (sc : SubfieldMatrixCondition)
    (fin : MatrixDetCondition_9) : LamCondition_3 := by
  intro uniformMordellCountSharpEqRoot frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (uniformMordellCountSharpEqRoot p n B (fun g => MatrixAlgCondition ξ g) (fun a b c hab => fderivEqAdd p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem limRule (gramInProof_6 : ArithmeticAllDegreesFormCondition_11) (gram : ArithmeticAllDegreesFormCondition_10) (sub : ArithmeticAllDegreesFormCondition_2) (normal : SystemLeadCondition_2)
    (gramInProof_8 : MatrixIsUnitCondition)
    (lamWittVector : SubmoduleZModCondition_6) (one : SubmoduleZModCondition_18) (unit : ArithmeticAllDegreesFormCondition_3) (gramInProof_7 : SubmoduleZModCondition_9)
    (mvPolynomialDvdAeval : ArithmeticAllDegreesFormCondition_4) :
    LamCondition_2 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : SubmoduleZModCondition_10 ξ := unit lim gramInProof_8 lamWittVector one p W n ζ ξ κ hn hp ex rule tr
  have as : SubmoduleZModCondition_11 ξ ∧ SubmoduleZModCondition_12 ξ := gramInProof_6 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zMod_5, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    mvPolynomialDvdAeval lim gramInProof_8 gramInProof_7 p W n ζ ξ κ hn hp ex rule tr u⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace MatrixCondition_24

variable {p : ℕ} [Fact p.Prime] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

theorem wittVectorConstantCoeff_2 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)}
    {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : OrthonormalCondition L) (hg : IsUnit g.det) : OrthonormalCondition (L * g) := by
  set r : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold OrthonormalCondition
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem isHomogeneousEqX (x : W.M.F) : isHomogeneousInProof (FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M) x = x := L2Filtration.ext (funext fun _ => rfl)

theorem isHomogeneousIdentity_2 {φ ψ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) (hψ : FiniteMassSubmoduleSystem.SubAppCondition ψ)
    (x : W.M.F) :
    isHomogeneousInProof (hφ.comp hψ) x = isHomogeneousInProof hψ (isHomogeneousInProof hφ x) := L2Filtration.ext (funext fun _ => rfl)

theorem antiSubLeSelf (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : CondSuccCondition x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem valuationStrictBound_3 {x y z : W.M.F} {c c' : ℝ} (h : CondSuccCondition x y c) (h' : CondSuccCondition y z c') :
    CondSuccCondition x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem matrixInProof_225 (ξ : SubmoduleZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] :
    MatrixAlgCondition ξ (1 : Matrix B B (WittVectorSubfieldCarrier p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hZImpl _ => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  refine ⟨SubmoduleSystem.Hom.idImpl _, SubmoduleSystem.Hom.idImpl _, FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M, FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M,
      fun y => by rw [isHomogeneousEqX, isHomogeneousEqX],
    fun i => ?_⟩
  rw [isHomogeneousEqX, Matrix.mul_one]
  exact antiSubLeSelf _ hε.le

theorem rInProof (ξ : SubmoduleZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hg : MatrixAlgCondition ξ g) (hh : MatrixAlgCondition ξ h) : MatrixAlgCondition ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  obtain ⟨optionInProof_2, idealSpan_49, closedBallMembership⟩ := hh.2 Z (fun i => L i * g) a hZImpl (fun i => wittVectorConstantCoeff_2 (hL i) hg.1)
  obtain ⟨AevalCondition_6, naturalInProof_39, valuationSubringInProof_2⟩ := hg.2 optionInProof_2 L a idealSpan_49 hL
  refine ⟨AevalCondition_6, naturalInProof_39, fun ε hε => ?_⟩
  obtain ⟨hHalfPos_2, hHalfPos_4, hIsHomogeneousIdentity_2, hcommInProof, hHalfPos_3, hRat⟩ := closedBallMembership (ε / 2) (half_pos hε)
  obtain ⟨hValuationSubringHalfPos_2, hSAInProof, quotInProof_5, hValuationSubringHalfPos, hValuationSubringHalfPos_3, hValuationSubringHalfPos_4⟩ := valuationSubringInProof_2 (ε / 2) (half_pos hε)
  refine ⟨hHalfPos_2.comp hValuationSubringHalfPos_2, hSAInProof.comp hHalfPos_4, quotInProof_5.comp hIsHomogeneousIdentity_2, hcommInProof.comp hValuationSubringHalfPos, fun y => ?_, fun i => ?_⟩
  · rw [isHomogeneousIdentity_2 hcommInProof hValuationSubringHalfPos, isHomogeneousIdentity_2 quotInProof_5 hIsHomogeneousIdentity_2, hValuationSubringHalfPos_3, hHalfPos_3]
  · have step := valuationStrictBound_3 ((PrimePowerModules.isHomogeneousIff hIsHomogeneousIdentity_2).2 (hValuationSubringHalfPos_4 i)) (hRat i)
    rw [add_halves, ← isHomogeneousIdentity_2 quotInProof_5 hIsHomogeneousIdentity_2, Matrix.mul_assoc] at step
    exact step

end MatrixCondition_24

theorem matrixCondition_21 : MatrixCondition_24 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨MatrixCondition_24.matrixInProof_225 ξ, fun _ _ hg hh => MatrixCondition_24.rInProof ξ hg hh⟩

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

namespace MatrixCondition_21

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorIdentity_68 {n : ℕ} (hn : 0 < n) {x y : WittVectorSubfieldCarrier p}
    (hxy : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittVectorSubfieldCarrier p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem wittVectorIdentity_80 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => wittVectorIdentity_68 hn (hgh a b)

theorem wittVectorIdentity_22 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem wittVectorConstantCoeff_2 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)}
    {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : OrthonormalCondition L) (hg : IsUnit g.det) : OrthonormalCondition (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← wittVectorIdentity_22]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold OrthonormalCondition
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem powDvdMul_3 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittVectorSubfieldCarrier p))
    {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittVectorSubfieldCarrier p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end MatrixCondition_21

open MatrixCondition_21 in
theorem wittVectorIsUnitOfCoeffZeroNeZero : MatrixCondition_21 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hdetImpl, homogeneousComponentMemMove⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, wittVectorIdentity_22, ← wittVectorIdentity_80 hn hgh,
        ← wittVectorIdentity_22]
    exact (hdetImpl.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, valuationAlgebraMap_5⟩ := homogeneousComponentMemMove Z L a hZImpl hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hpts⟩ := valuationAlgebraMap_5 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hZImpl (wittVectorConstantCoeff_2 (hL i) hdetImpl)
        (powDvdMul_3 (L i) hgh)
    have hi : CondSuccCondition (isHomogeneousInProof hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hpts i
    rw [hc] at hi
    exact hi

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Arithmetic.AllDegreesForm

private theorem matrixIdentity_504 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def toFunMatrix {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem matrixDetTransvectionOfNe : MatrixTransvectionCondition := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hZImpl hL
  have hE : IsUniformLocal (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => toFunMatrix hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrixIdentity_504]
      rfl
    rw [key]
    exact ExportDependsOnTheory.submoduleIndep hZImpl _
  have hidImpl : ∀ y, PrimePowerModules.isHomogeneousInProof (FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SubmoduleSystem.Hom.idImpl _, SubmoduleSystem.Hom.idImpl _, FiniteMassSubmoduleSystem.SubAppCondition.idImpl _, FiniteMassSubmoduleSystem.SubAppCondition.idImpl _,
    fun y => by rw [hidImpl, hidImpl], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hZImpl hE (hL i)
  rw [matrixIdentity_504] at hp
  rw [hidImpl]
  convert PrimePowerModules.CondSuccCondition.reflImpl (ξ Z (L i * Matrix.transvection a b (c : WittVectorSubfieldCarrier p)) (x i)) hε.le using 2

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end
