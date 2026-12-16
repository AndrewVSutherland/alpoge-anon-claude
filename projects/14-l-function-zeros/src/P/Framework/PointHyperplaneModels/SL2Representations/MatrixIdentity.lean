module
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.SL2Representations.StabGeIffLe

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem onePointInfty_7 : (specialLinearGroup_4 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem onePointIdentity_45 (a : K) : (specialLinearGroup_4 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem onePointInfty_6 : specialLinearGroup_4 (K := K) OnePoint.infty = addLeMax_2 specialLinearGroup_3 specialLinearGroup 1 := by
  apply Subtype.ext
  rw [onePointInfty_7]
  change _ = (specialLinearGroup_3 (1 : K)).1 * (specialLinearGroup (-1⁻¹ : K)).1 * (specialLinearGroup_3 (1 : K)).1
  simp [specialLinearGroup_3, specialLinearGroup]

theorem matrixIdentityEqZero (g : SpecialLinearGroup (Fin 2) K) : ((specialLinearGroup_4 (matrixIdentity_3 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show matrixIdentity_3 (g 0 0) (g 1 0) = OnePoint.infty by simp [matrixIdentity_3, h]]
    simp [onePointInfty_7, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show matrixIdentity_3 (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [matrixIdentity_3, h]]
    simp [onePointIdentity_45, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem matrixIdentityIdentity_7 {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, matrixIdentity_3 (g 0 0) (g 1 0) = s ∧ matrixIdentity_3 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [matrixIdentity_3], by simp [matrixIdentity_3]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨specialLinearGroup_3 a, by simp [matrixIdentity_3, specialLinearGroup_3], by simp [matrixIdentity_3, specialLinearGroup_3]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [matrixIdentity_3]
      · simp [matrixIdentity_3, hab]
        field_simp

theorem valueEqZero_562 (u : M.toSubmoduleSystem.subalgebraEndˣ) : subalgebraEndStep u (0 : M.F) = 0 := FiniteMassSubmoduleSystem.coneEqZero _ _

theorem xIdentityExactsEq {u : M.toSubmoduleSystem.subalgebraEndˣ} {T : M.Sub Unit} (h : Stab u.1 T) : subalgebraEndStep u (L2Filtration.ofLatticeElement T) = L2Filtration.ofLatticeElement T :=
  xIdentity_29 fun a => by
    rw [L2Filtration.stepEqBot_2]
    split_ifs
    exacts [le_top, h, (SubmoduleSystem.Sub.subEqBot_5 _).le]

theorem stabInProof_18 (u : M.toSubmoduleSystem.subalgebraEndˣ) {x x' : M.F} (h : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (subalgebraEndStep u x) (subalgebraEndStep u x') := by
  unfold L2Filtration.IsOpposite at h ⊢
  rw [← subalgebraEndMatrixEq_2, h, valueEqZero_562]

theorem matrixIdentity_358 {u : M.toSubmoduleSystem.subalgebraEndˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : L2Filtration.PairingsCancelAt x x' T) : L2Filtration.PairingsCancelAt (subalgebraEndStep u x) (subalgebraEndStep u x') T := by
  unfold L2Filtration.PairingsCancelAt at h ⊢
  rw [← xIdentityExactsEq hT, matrixIdentity_219, matrixIdentity_219]
  exact h
end ArithmeticProofFramework.ResidueGeometry
