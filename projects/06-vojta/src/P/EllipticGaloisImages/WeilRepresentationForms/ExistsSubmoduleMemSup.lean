module
public import P.EllipticGaloisImages.WeilRepresentationForms.SubmoduleMatrixIff

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem detIdentity_65 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem modularGroupIdentity_2 (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ModularGroup.S * ModularGroup.S = -1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_mul_S_eq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
  rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]

theorem ModularGroupCondition.zeroAddZeroSubEq (hL : PrimeMatrixCondition_3) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : ModularGroupCondition F)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) : F (-X) τ = F X τ := by
  symm
  calc F X τ = F X (ModularGroup.S • (ModularGroup.S • τ)) := by rw [modularGroupIdentity_2]
    _ = ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (zMod_12 X Y) * ZMod.stdAddChar (zMod_12 Y Z) * F Z τ := by
        simp only [hF.2, zModStdAddChar_3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
        ring
    _ = F (-X) τ := (hL p).1 (fun Z => F Z τ) X

theorem CorollariesCondition_17.zModEqDet_3 (hL : PrimeMatrixCondition_3) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} (hF : ModularGroupCondition F) (hP : CorollariesCondition_17 F P) :
    (∀ m X, P (m, -X) = P (m, X)) ∧ ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det := by
  obtain ⟨A, c, hc, hPc⟩ := hP
  have hneg : ∀ X, F (-X) = F X := fun X => funext fun τ => hF.zeroAddZeroSubEq hL X τ
  have hc' : ZModDetCondition_2 F A (fun m X => c m (-X)) := by
    intro X
    obtain ⟨h1, h2, h3⟩ := hc (-X)
    refine ⟨by simpa only [hneg] using h1, h2, fun m hm => h3 m ?_⟩
    rwa [detIdentity_65]
  have hcc := hc.coeffIdentity_5 hc'
  refine ⟨fun m X => ?_, fun m X realInProof_58 => ?_⟩
  · have h := congrFun (congrFun hcc (-(m : ℤ))) X
    exact_mod_cast (hPc m (-X)).symm.trans (h.symm.trans (hPc m X))
  · have hNeInProof : c (-(m : ℤ)) X ≠ 0 := by
      rw [hPc]
      exact_mod_cast realInProof_58
    by_contra h
    refine hNeInProof ((hc X).2.2 _ ?_)
    push_cast
    exact fun h' => h (neg_injective h')

private theorem addEqZero_23 {R : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hR : R ∈ submoduleMatrix_27 p) {m : ℕ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = X.det) : R (m, X) + R (m, -X) = 0 := by
  let l : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.lapply (m, X) + Finsupp.lapply (m, -X)
  suffices h : submoduleMatrix_27 p ≤ LinearMap.ker l from LinearMap.mem_ker.1 (h hR)
  refine Submodule.span_le.2 ?_
  rintro _ (⟨m', X', hm', rfl⟩ | ⟨m', X', rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.single_apply, Prod.mk.injEq]
    have h1 : ¬(m' = m ∧ X' = X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' hm
    have h2 : ¬(m' = m ∧ X' = -X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' (hm.trans (detIdentity_65 X).symm)
    simp [h1, h2]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg]
    ring

theorem existsSubmoduleMemSup (hL : PrimeMatrixCondition_3) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (heven : ∀ m X, P (m, -X) = P (m, X)) (hcongrImpl : ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det)
    (hP : P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p) :
    ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨F, hF, hAevalEqDerivation⟩ := submoduleMatrixIff_3.1 hQ
  obtain ⟨hQe, hQc⟩ := hAevalEqDerivation.zModEqDet_3 hL hF.1
  have hEvalGt : ∀ m X, R (m, -X) = R (m, X) := fun m X => by
    have h := heven m X
    rw [Finsupp.add_apply, Finsupp.add_apply, hQe] at h
    exact add_left_cancel h
  have houseCoeff : ∀ m X, R (m, X) ≠ 0 → (m : ZMod p) = X.det := fun m X h => by
    by_cases hq : Q (m, X) = 0
    · exact hcongrImpl m X (by rwa [Finsupp.add_apply, hq, zero_add])
    · exact hQc m X hq
  have hR0Impl : R = 0 := by
    refine Finsupp.ext fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra h
    have h2 := addEqZero_23 hR (houseCoeff m X h)
    rw [hEvalGt] at h2
    exact h (add_self_eq_zero.1 h2)
  subst hR0Impl
  exact ⟨F, hF, by rwa [add_zero]⟩

end Corollaries
