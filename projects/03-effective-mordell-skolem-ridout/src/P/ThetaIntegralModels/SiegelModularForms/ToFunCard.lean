module
public import P.ThetaIntegralModels.SiegelModularForms.HasSumFintypeSubfield

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def arithmeticAbelianHeights_79 (g : ℕ) (p : arithmeticAbelianHeights g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def elimExp (v : ℝ × (arithmeticAbelianHeights g → ℝ)) : arithmeticAbelianHeights_4 g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + arithmeticAbelianHeights_79 g p * I

theorem elimExpMembership (v : ℝ × (arithmeticAbelianHeights g → ℝ)) : elimExp v ∈ opensInProof g := by
  change SiegelImpl (matrixInProof_117 fun p => elimExp v (some p))
  refine ⟨matrixIsSymm_4 _, ?_⟩
  have h1 : (matrixInProof_117 fun p => elimExp v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, matrixEqAdd_10]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [elimExp, arithmeticAbelianHeights_79, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, elimExp, arithmeticAbelianHeights_79, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [elimExp, arithmeticAbelianHeights_79, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def subalgebraElimExp (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) (F : subalgebraOpens g) (v : ℝ × (arithmeticAbelianHeights g → ℝ)) : ℂ :=
  subalgebraInProof_12.castSuccEqLast F (elimExp v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2))

private theorem continuousInProof_94 (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) (F : subalgebraOpens g) :
    Continuous (subalgebraElimExp M d m F) := by
  have hP : Continuous (elimExp (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => subalgebraInProof_12.castSuccEqLast F (elimExp v) :=
    (subalgebraInProof_12.contDiffOnSubalgebra F).continuousOn.comp_continuous hP elimExpMembership
  unfold subalgebraElimExp
  fun_prop

private theorem addIdentity_968 (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) (F G : subalgebraOpens g) (v) :
    subalgebraElimExp M d m (F + G) v = subalgebraElimExp M d m F v + subalgebraElimExp M d m G v := by
  have h := subalgebraInProof_12.subalgebraIdentity (F + G) ⟨elimExp v, elimExpMembership v⟩
  simp only [subalgebraElimExp, h, subalgebraInProof_12.subalgebraIdentity F ⟨elimExp v, elimExpMembership v⟩,
    subalgebraInProof_12.subalgebraIdentity G ⟨elimExp v, elimExpMembership v⟩]
  change ((F : opensInProof g → ℂ) _ + (G : opensInProof g → ℂ) _) * _ * _ = _
  ring

private theorem mulIdentity_1292 (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) (c : ℂ) (F : subalgebraOpens g) (v) :
    subalgebraElimExp M d m (c • F) v = c * subalgebraElimExp M d m F v := by
  have h := subalgebraInProof_12.subalgebraIdentity (c • F) ⟨elimExp v, elimExpMembership v⟩
  simp only [subalgebraElimExp, h, subalgebraInProof_12.subalgebraIdentity F ⟨elimExp v, elimExpMembership v⟩]
  change (c * (F : opensInProof g → ℂ) _) * _ * _ = _
  ring

def toFunCard (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) : subalgebraOpens g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (arithmeticAbelianHeights g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : arithmeticAbelianHeights g → ℝ) (fun _ => (M : ℝ) ^ 2),
      subalgebraElimExp M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : arithmeticAbelianHeights g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [addIdentity_968]
    rw [MeasureTheory.integral_add ((continuousInProof_94 M d m F).continuousOn.integrableOn_compact hK)
      ((continuousInProof_94 M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [mulIdentity_1292, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end Arithmetic.AbelianHeights
