import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition6

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SubfieldMatrixCondition

variable {p : ℕ} [Fact p.Prime]

theorem isUnitMatrix {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem matrixIdentity_202 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (ResidueGeometry.PrimeFieldClosure p)ˣ)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))) =
        matrixInProof_90 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, matrixInProof_90, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem isHomogeneousIdentity_3 {W : ResidueGeometry.ResidueGaussianGeometry p} (u : (ArithmeticProofFramework.PrimePowerModules.mvPolynomialMatrix W.M)ˣ) :
    ∃ (Φ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ), ∀ x, isHomogeneousInProof hΦ x =
        ArithmeticProofFramework.PrimePowerModules.subgroupSub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FiniteMassSubmoduleSystem.appIdentity_12 u
  exact ⟨Φ, hΦ, fun x => L2Filtration.ext (funext
      fun s => by rw [ArithmeticProofFramework.PrimePowerModules.isHomogeneousEqApp, ArithmeticProofFramework.PrimePowerModules.subgroupSubEqStep, app])⟩

theorem powBoundInProof_241 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end SubfieldMatrixCondition

open SubfieldMatrixCondition in
theorem ruleEventuallyAll : SubfieldMatrixCondition := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnitMatrix l t, fun Z I τ _ _ L a hZImpl hL => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendstoGtEval⟩ := rule.submoduleLeSum Z l hZImpl
  choose c hc using fun i => tendstoGtEval (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => powBoundInProof_241 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, polynomialAeval_27⟩ := isHomogeneousIdentity_3 (N.tor p D (adjoinRoot D t))
  obtain ⟨Ψ, hΨ, hSingleIdentity_3⟩ := isHomogeneousIdentity_3 (N.tor p D (adjoinRoot D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hSingleIdentity_3, polynomialAeval_27, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [polynomialAeval_27, matrixIdentity_202]
    exact (hD.1 i).mono (hD.2 i)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)
open ArithmeticProofFramework.ResidueGeometry (IsUniformLocal cardEqFintypeCardCardSubtype)

namespace MatrixDetCondition_9

def matrixInProof_505 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem matrixEqInl_6 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixInProof_505 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixInProof_505]

theorem inlIdentity_47 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixInProof_505 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixInProof_505]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixInProof_505, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem matrixCast_7 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) :
        OrthonormalCondition (M * (matrixInProof_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixInProof_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, inlIdentity_47]
  rw [h]
  exact hM

theorem wittVectorConstantCoeff_2 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittVectorSubfieldCarrier p)} {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hL : OrthonormalCondition L) (hw : OrthonormalCondition w) : OrthonormalCondition (L * w) := by
  let f : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end MatrixDetCondition_9

open MatrixDetCondition_9 in
theorem ruleEquiv : MatrixDetCondition_9 := by
  intro traceEqZero p _ _ W n ζ ξ κ _ _ _ rule atTopAlgebraMap A σ I τ _ _ _ _ _ _ Z w L a hZImpl hw hL
  classical
  obtain ⟨i, g, hdetImpl, hg⟩ := traceEqZero p A σ w hw
  obtain ⟨V, hZV, -, -⟩ := rule.indepFunGt (B := Unit) Z Z hZImpl hZImpl
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittVectorSubfieldCarrier p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittVectorSubfieldCarrier p) := (matrixInProof_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let Q : Matrix A (A ⊕ Unit) (WittVectorSubfieldCarrier p) :=
      (matrixInProof_505 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdetImpl]
  have boundedDegree_141 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, inlIdentity_47]
      simp [g', e, P, Matrix.mul_apply, matrixInProof_505, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixInProof_505, (hg α).1]
  obtain ⟨-, algebraMapInProof_147⟩ := atTopAlgebraMap g' hdet'
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := algebraMapInProof_147 (Sum.elim Z V) (fun j => L j * P) a hZV fun j =>
      matrixCast_7 i (hL j)
  have hsub : IsUniformLocal fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := valuationAlgebraMap_5 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEImpl : (fun α ω => ∑ β, ((matrixInProof_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((matrixInProof_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixInProof_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hZImpl_2 : (fun ω l => ∑ β, ((matrixInProof_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixInProof_505 i) (L j) (a j) hE (by rw [hE'']; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixInProof_505 (Function.Embedding.refl A)) (L j * w) (a j) hZV
    (by rw [hZImpl_2]; exact hZImpl) (wittVectorConstantCoeff_2 (hL j) hw)
  rw [hEImpl] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← boundedDegree_141, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def SubmoduleZModCondition_14 : Prop := PrimeSubfieldCondition_2 → MatrixIsUnitCondition → SubmoduleZModCondition_6 →
    PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ =>
  SubmoduleZModCondition_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : ResidueGeometry.PrimeFieldClosure p), α ≠ γ → IsUniformLocal (fun ω α => E α ω) →
        (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α
      (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)))
      a = ζ E a

def SubmoduleZModCondition_5 : Prop := PrimeSubfieldCondition_2 → ArithmeticAllDegreesFormCondition_11 → ArithmeticAllDegreesFormCondition_2 → ArithmeticAllDegreesFormCondition_10 → MatrixIsUnitCondition → SubmoduleZModCondition_6 →
    SubmoduleZModCondition_14 →
  PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    IsUniformLocal (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open Arithmetic.AllDegreesForm

theorem limGram (gramInProof_6 : ArithmeticAllDegreesFormCondition_11) (gram : ArithmeticAllDegreesFormCondition_10) (sub : ArithmeticAllDegreesFormCondition_2) (gramInProof_8 : MatrixIsUnitCondition)
    (lamWittVector : SubmoduleZModCondition_6) (gramInProof_9 : SubmoduleZModCondition_14) (one : SubmoduleZModCondition_5) :
        SubmoduleZModCondition_18 :=
  fun lim => one lim gramInProof_6 sub gram gramInProof_8 lamWittVector gramInProof_9

theorem gramNormal (gramInProof_6 : ArithmeticAllDegreesFormCondition_11) (gram : ArithmeticAllDegreesFormCondition_10) (sub : ArithmeticAllDegreesFormCondition_2) (normal : SystemLeadCondition_2)
    (gramInProof_8 : MatrixIsUnitCondition)
    (lamWittVector : SubmoduleZModCondition_6) (gramInProof_9 : SubmoduleZModCondition_14) (one : SubmoduleZModCondition_5)
    (unit : ArithmeticAllDegreesFormCondition_3)
    (gramInProof_7 : SubmoduleZModCondition_9) (mvPolynomialDvdAeval : ArithmeticAllDegreesFormCondition_4) : LamCondition_2 :=
  limRule gramInProof_6 gram sub normal gramInProof_8 lamWittVector
    (limGram gramInProof_6 gram sub gramInProof_8 lamWittVector gramInProof_9 one) unit gramInProof_7 mvPolynomialDvdAeval

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

private theorem xEqY_2 (lim : PrimeSubfieldCondition_2) {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, CondSuccCondition x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => CondSuccCondition.reflImpl x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem subfieldGe {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : CondSuccCondition x y c) : CondSuccCondition (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3]
    exact CondSuccCondition.reflImpl _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [L2Filtration.stepBoundInProof ht, L2Filtration.stepBoundInProof ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrixInProof_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    OrthonormalCondition (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α =>
      Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold OrthonormalCondition
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem limRule_2 : ArithmeticAllDegreesFormCondition_11 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hZImpl hw => ?_, fun {A σ} _ _ _ Z w t a hZImpl hw => ?_⟩
  · obtain ⟨E, hE, isOpenMemTarget⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hZImpl hw
      fun _ => matrixInProof_136
    refine xEqY_2 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := isOpenMemTarget ε hε
    have n0 := hN 0
    have n1 := hN 1
    have n2Impl := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 n2Impl
    rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity] at n2Impl
    have := n2Impl.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, isOpenMemTarget⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hZImpl hw
      fun _ => matrixInProof_136
    refine xEqY_2 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := isOpenMemTarget ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity_2] at n1
    have := n1.symm.trans (subfieldGe t n0)
    exact this.mono (by nlinarith)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end
