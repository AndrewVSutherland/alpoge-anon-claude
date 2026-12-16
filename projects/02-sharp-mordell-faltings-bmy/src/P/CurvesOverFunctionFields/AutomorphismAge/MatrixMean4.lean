import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem matrixMean : LiftEtaleCoordinatesCondition := by
  intro hA L Ω V _ _ _ _ _ t hb ν W f ψ hν hf hψ hle
  have matrixInProof_89 := hA.mean L Ω t hb
  have hon : ∀ b : FieldPointAbsoluteValueStrictData L t, UnivSupCondition b.1 (fun c : Ω => b.1 c) (fun _ : Fin 1 => (1 : Ω)) := fun b a => by simp
  have hspImpl : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Ω)) = ⊤ := by simp
  have sumBound : SubmoduleSpanCondition_2 (fun (b : FieldPointAbsoluteValueStrictData L t) (c : Ω) => b.1 c) ⊤ :=
    ⟨fun b => ⟨1, _, hspImpl, hon b⟩, GenElimCondition.numberFieldEqOne, 1, _, hspImpl, fun γ b b' h a => by simpa using h (a 0),
      1, one_ne_zero, fun b _ => hon b⟩
  have hl : (fun b => logLeNatAbs ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) = (-1 : ℝ) • ψ := by
    funext b
    change -Real.log (Real.exp (ψ b)) = -1 * ψ b
    rw [Real.log_exp, neg_one_mul]
  have h := (hA.degree L Ω t hb V Ω Ω).map_le ν (fun b c => b.1 c) f W
    (fun b => ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) hν (hf ▸ sumBound) (fun b => Real.exp_pos _)
    (hl ▸ matrixInProof_89.map₂ (fun u _ => -1 * u) ψ ψ (by simp) hψ hψ) fun b v hvImpl => hle b v hvImpl
  have h1 := ((hA.degree L Ω t hb Ω Ω Ω).line _ ⊤ 1 sumBound trivial one_ne_zero).2
  have h2 : arithmeticInProof_9 (fun (b : FieldPointAbsoluteValueStrictData L t) (c : Ω) => b.1 c) 1 = 0 := (matrixInProof_89.product 1 one_ne_zero).2
  rw [show (Ω ∙ (1 : Ω)) = ⊤ by simp, h2] at h1
  rw [hf, h1, hl, matrixInProof_89.vInProof.smul _ _ hψ] at h
  simp only [finrank_top, finrank_self, Nat.cast_one] at h
  linarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
