import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def matrixDep_13 (u c : ι → ZMod N) : (matrixInProof_2 dep → ZMod N) →+ (matrixInProof_2 dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.FamElimInrDepNilData.submatrixIdentity β) * v (β, true)
    | (β, true) => u (G.FamElimInrDepNilData.submatrixIdentity β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem surjectiveMatrixDep (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (matrixDep_13 (dep := dep) u c) := by
  intro w
  let x : FamElimInrDepNilData dep → ZMod N := fun β => ((hu (G.FamElimInrDepNilData.submatrixIdentity β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.FamElimInrDepNilData.submatrixIdentity β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.FamElimInrDepNilData.submatrixIdentity β) * x β + c (G.FamElimInrDepNilData.submatrixIdentity β) * x β = w (β, false)
    ring
  · show u (G.FamElimInrDepNilData.submatrixIdentity β) * (((hu (G.FamElimInrDepNilData.submatrixIdentity β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.FamElimInrDepNilData.submatrixIdentity β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem matrixDepIdentity_8 (q : ℕ) (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ) (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) (ω : MixedSampleSpace) :
    (fun α => valuationEqAeval_2 q PrimrecConstCondition z E α ω) =
      matrixDep_13 (fun l => (q : ZMod N) ^ PrimrecConstCondition l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem depZMod : DepConditionLiouvilleCondition_5 := by
  intro _ ι _ _ dep N q _ PrimrecConstCondition z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := surjectiveMatrixDep (dep := dep) (fun l => (q : ZMod N) ^ PrimrecConstCondition l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype _ hs)
    convert this using 1
    funext ω
    exact matrixDepIdentity_8 q PrimrecConstCondition z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.FamElimInrDepNilData.submatrixIdentity β) : ZMod N) * E (β, true) ω +
          y (G.FamElimInrDepNilData.submatrixIdentity β) * ((q : ZMod N) ^ PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity β) * E (β, true) ω) =
        E (β, false) ω + (z (G.FamElimInrDepNilData.submatrixIdentity β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end Arithmetic.E.RuleSystemTransfer
