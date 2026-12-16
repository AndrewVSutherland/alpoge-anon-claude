module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.GenFrRootJacData_2

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem repIdentity_13 : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem repIdentity_4 (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def dimInProof_4 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem dimIff {s t : OnePoint K} : dimInProof_4 (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [dimInProof_4, sub_eq_zero]

theorem dimIdentity_9 (r : K) (x y : Fin 2 → K) : dimInProof_4 (r • x) y = r * dimInProof_4 x y := by
  simp only [dimInProof_4, Pi.smul_apply, smul_eq_mul]; ring

theorem dimEqDet (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    dimInProof_4 (M *ᵥ x) (M *ᵥ y) = M.det * dimInProof_4 x y := by
  simp [dimInProof_4, det_fin_two]; ring

private theorem repNeZero (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem repNeZero_3 (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (repNeZero c)

variable [DecidableEq K]

private theorem onePointEqProjectivization_2 (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (repNeZero c) := by
  cases c <;> rfl

private theorem onePointEqProjectivization (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (repNeZero_3 γ c) := by
  rw [OnePoint.equivProjectivization_smul, onePointEqProjectivization_2, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem rNeRep (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (onePointEqProjectivization γ c).symm.trans (onePointEqProjectivization_2 (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => repNeZero_3 γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem dIdentity_7 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [onePointEqProjectivization, onePointEqProjectivization_2, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem onePointIdentity_44 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : dimInProof_4 x y ≠ 0 := fun h => h₁ (dimIff.1 h)
  set a := dimInProof_4 (rep u) y / dimInProof_4 x y; set b := dimInProof_4 x (rep u) / dimInProof_4 x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * dimInProof_4 x y by simp [M, det_fin_two, dimInProof_4]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (dimIff.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (dimIff.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [dimInProof_4] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, dIdentity_7 (r := a) ?_,
    dIdentity_7 (r := b) ?_, dIdentity_7 (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem addEqCoprime {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := onePointIdentity_44 h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := onePointIdentity_44 h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end ArithmeticProofFramework.ResidueGeometry.GenFrRootJacData_2
