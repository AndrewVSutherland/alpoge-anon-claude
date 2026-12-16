import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.GaussianGeometryMethod.DependencyMatrices.MatrixDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem locIdentity_19 {Γ : Type} (g h : subgroupEquiv) (X : MixedSampleSpace → Γ) : moveVar (g * h * g⁻¹) (moveVar g X) = moveVar g (moveVar h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem varArithmeticDep_10 : DepConditionCondition_32 := by
  intro varArithmetic A d n ι _ _ S dep F z g y e p p' m hloc hoff hsh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, hVarArithmeticVar, hVarArithmeticVar_2, -⟩ := varArithmetic.var
  obtain ⟨B, hB, hP⟩ := hsh
  refine ⟨B, hB, fun P hPW logHeightInProof_8 E hE => ?_⟩
  have hgEImpl := resInProof_22 _ (submoduleInProof_21 g F) (G.finrankIdentity dep z F) _ p p' (hVarArithmeticVar _ F E p hE hloc g) hoff
  let Φ := matrixDep_13 (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := surjectiveMatrixDep _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.finrankIdentity dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.FamElimInrDepNilData.submatrixIdentity β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPW logHeightInProof_8 _ (hVarArithmeticVar_2 _ (G.finrankIdentity dep z F) (fun α => moveVar g (E α)) (p + p') F Φ hgEImpl hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => moveVar g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((locIdentity_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y from ArithmeticGaussianGeometry.resIdentity_5 P g⁻¹ y, _root_.dist_smul]
    exact hd

end Arithmetic.E.RuleSystemTransfer
