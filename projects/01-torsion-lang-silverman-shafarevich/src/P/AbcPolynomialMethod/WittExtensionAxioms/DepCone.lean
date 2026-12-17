import P.AbcPolynomialMethod.WittExtensionAxioms.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm RadialMetricAction

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def matrixDep_17 (n : ℕ) (β : WittCoordinatePolynomials.elimInr dep) : G.matrixInProof_2 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem depInProof_108 (n : ℕ) :
    G.wt dep (n := n) (aevalIdentity_3 (∅ : Finset (WittCoordinatePolynomials.elimInr dep))) 0 = 0 := by
  funext q
  simp [G.wt, aevalIdentity_3]

private theorem depInProof_101 (n : ℕ) {β : WittCoordinatePolynomials.elimInr dep} {T : Finset (WittCoordinatePolynomials.elimInr dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (aevalIdentity_3 (insert β T)) 0 = matrixDep_17 n β + G.wt dep (aevalIdentity_3 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, aevalIdentity_3, matrixDep_17, hβ, G.FamElimInrDepNilData.matrixDep]
  · cases b <;> simp [G.wt, aevalIdentity_3, matrixDep_17, hγ, G.FamElimInrDepNilData.matrixDep]

private theorem matrixIdentity_1202 {p : ℕ} [Fact p.Prime] (y : ι → WittVectorSubfieldCarrier p) (β : WittCoordinatePolynomials.elimInr dep) :
    (Matrix.of (G.finrankIdentity dep y fun α : G.matrixInProof_2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixInProof_177 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.finrankIdentity, matrixInProof_177, G.FamElimInrDepNilData.submatrixIdentity]
  · cases b <;> simp [G.finrankIdentity, matrixInProof_177, G.FamElimInrDepNilData.submatrixIdentity, hγ]

private theorem matrixDepEqSingle (n : ℕ) (β : WittCoordinatePolynomials.elimInr dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => matrixDep_17 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [matrixDep_17, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem depCone : PrimeNeZeroCondition_78 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj matrixNeZero hE hw
  have cone : ∀ T, matrixFinrankIdentity ξ E y T =
      ξ E (Matrix.of (G.finrankIdentity dep y fun α : G.matrixInProof_2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))) (G.wt dep (aevalIdentity_3 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, depInProof_108]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.matrixInProof_2 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [matrixNeZero.smul E _ 0 0 hE hw, RadialMetricAction.valueEqZero_3]
  · rw [cone, cone, depInProof_101 n hβ, matrixNeZero.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.matrixInProof_2 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [matrixNeZero.sub E _ i _ hE hw]
    · rw [← matrixIdentity_1202 y β, ← matrixDepEqSingle n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [matrixDep_17]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
