module

public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

open Classical in
def onePoint_19 (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem onePointEqZero_3 (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (homogeneousCoords (onePoint_19 g)).1 + g 0 1 * (homogeneousCoords (onePoint_19 g)).2 = 0 := by
  unfold onePoint_19
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [homogeneousCoords, h]
  · rw [if_neg h]
    simp only [homogeneousCoords, OnePoint.elim_some]
    field_simp
    ring

private theorem valueNeZero_4 (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [homogeneousCoords]
  | coe a => simp [homogeneousCoords]

theorem matrixIdentity_927 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, toZeroMatrix (onePoint_19 g) 0 = a • g 0 := by
  unfold onePoint_19
  by_cases h : g 0 0 = 0
  · have h01Impl : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [toZeroMatrix, h, h01Impl]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [toZeroMatrix, h] <;> field_simp

theorem injectiveGtOnePoint_3 {k : ℕ} (D : Data M k) : Function.Injective fun v => onePoint_19 (D.g v) := by
  intro v w hvw
  by_contra hNeInProof
  apply D.pairwise_point_ne hNeInProof
  have h1 := onePointEqZero_3 (D.g v)
  have h2 := onePointEqZero_3 (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have hptImpl := valueNeZero_4 (onePoint_19 (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (homogeneousCoords (onePoint_19 (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (homogeneousCoords (onePoint_19 (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (homogeneousCoords (onePoint_19 (D.g v))).1 = 0
  · have hp2 : (homogeneousCoords (onePoint_19 (D.g v))).2 ≠ 0 := fun h => hptImpl (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem matrixIdentity_544 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.isIntegralToSubring (toZeroMatrix (onePoint_19 g)) z = c.isIntegralToSubring g z := by
  obtain ⟨a, ha⟩ := matrixIdentity_927 hg
  have hg' : (toZeroMatrix (onePoint_19 g)).det ≠ 0 := by
    rw [matrixEqOne_2]
    exact one_ne_zero
  have hstepImpl : ∀ t, (c.step t).isIntegralToSubring (toZeroMatrix (onePoint_19 g)) z = (c.step t).isIntegralToSubring g z := fun t =>
    SaturatedFamily.addIdentityHgEq hg (c.step t) hg' ha z
  simp only [SaturatedFiltration.isIntegralToSubring, hstepImpl]

theorem sIdentity_9 (Λ : Frobenius K) (s : OnePoint K) : Λ.down 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem cIdentity_21 {c c' : SaturatedFiltration M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end ZeroFreeHalfPlane
