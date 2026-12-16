module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace ArithmeticAllDegreesFormCondition_2

variable {p : ℕ} [Fact p.Prime]

theorem xEqY_2 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : ∀ ε > 0, CondSuccCondition x y ε) : x = y := by
  have le : ∀ {x y : L2Filtration L}, (∀ ε > 0, CondSuccCondition x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact L2Filtration.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem zModToFunGt_2 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → MixedSampleSpace → ZMod q}
    (hE : IsUniformLocal fun ω α => E α ω) (i : τ ↪ σ) : IsUniformLocal fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem coeffBasisFun {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (WittVectorSubfieldCarrier p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : OrthonormalCondition M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold OrthonormalCondition
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end ArithmeticAllDegreesFormCondition_2

open ArithmeticAllDegreesFormCondition_2 in
theorem ruleZeta : ArithmeticAllDegreesFormCondition_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZImpl hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let submoduleInProof_51 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittVectorSubfieldCarrier p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittVectorSubfieldCarrier p))
    | true => S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have isTranscendenceBasisElim_2 : OrthonormalCondition (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := coeffBasisFun i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have singleEqOne : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], OrthonormalCondition (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)) := fun {ρ} _ _ =>
    coeffBasisFun (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, isOpenMemTarget⟩ := tr Z w L b hZImpl hw fun b => by cases b; exacts [singleEqOne, isTranscendenceBasisElim_2]
  have hEi : IsUniformLocal fun ω k => E (i k) ω := zModToFunGt_2 hE i
  have evalEqZero_3 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : IsUniformLocal fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hEi using 3 with ω k
    exact congrFun (congrFun evalEqZero_3 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittVectorSubfieldCarrier p)) a' hE hU singleEqOne
  rw [evalEqZero_3, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine xEqY_2 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := isOpenMemTarget (ε / 2) (half_pos hε)
  have h0 : CondSuccCondition (isHomogeneousInProof hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : CondSuccCondition (isHomogeneousInProof hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
