module

public import P.WittLinearExtension.WittFrames.MatrixDetCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)
open ArithmeticProofFramework.ResidueGeometry (IsUniformLocal cardEqFintypeCardCardSubtype)

namespace MatrixDetCondition_9

def matrixInProof_505 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem matrixEqInl_6 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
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
    {M : Matrix τ σ (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) : OrthonormalCondition (M * (matrixInProof_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixInProof_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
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
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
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
  let Q : Matrix A (A ⊕ Unit) (WittVectorSubfieldCarrier p) := (matrixInProof_505 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdetImpl]
  have boundedDegree_141 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, inlIdentity_47]
      simp [g', e, P, Matrix.mul_apply, matrixInProof_505, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixInProof_505, (hg α).1]
  obtain ⟨-, algebraMapInProof_147⟩ := atTopAlgebraMap g' hdet'
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := algebraMapInProof_147 (Sum.elim Z V) (fun j => L j * P) a hZV fun j => matrixCast_7 i (hL j)
  have hsub : IsUniformLocal fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := valuationAlgebraMap_5 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEImpl : (fun α ω => ∑ β, ((matrixInProof_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((matrixInProof_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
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

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
