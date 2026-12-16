module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MatrixMulApplyGt
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace NestShrinkNestData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticActionEqSum, projLeftMatrix, intMatrixCast]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (z : κ → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [arithmeticActionEqSum, inclRightMatrix, intMatrixCast]

theorem matrixEqOne_67 [DecidableEq κ] : (inclRightMatrix ι κ).transpose * inclRightMatrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inclRightMatrix, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem matrixEqEvalDistinct (S : A.M.Sub (ι ⊕ κ)) : restrictedKernel (projLeftMatrix ι κ) S = rationalImage (inclRightMatrix ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, Submodule.mem_bot, SubmoduleSystem.Sub.specIffTop, arithmeticActionEqInl,
    arithmeticActionCastRingHom]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [arithmeticActionEqInl] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [arithmeticActionEqInl]; rfl)⟩

theorem tIdentity_21 {T T' : A.M.Sub κ} (h : rationalImage (inclRightMatrix ι κ) T = rationalImage (inclRightMatrix ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : rationalImage (inclRightMatrix ι κ).transpose (rationalImage (inclRightMatrix ι κ) T) = T := by
    rw [mulIdentity_204, matrixEqOne_67, rationalImage, matrixEqOne_10, SubmoduleSystem.Sub.matrixEqS]
  rw [← key T, h, key]

theorem elimIdentity_55 (S : A.M.Sub (ι ⊕ κ)) :
    FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank (firstProjection S) + FiniteMassSubmoduleSystem.rank (flat S) := by
  classical
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (projLeftMatrix ι κ)) S]
  change _ + FiniteMassSubmoduleSystem.rank (restrictedKernel (projLeftMatrix ι κ) S) = _
  rw [matrixEqEvalDistinct, rationalImage, addZero (s := intMatrixCast ℚ (inclRightMatrix ι κ).transpose)
    (by rw [← mulIdentity_45, matrixEqOne_67, matrixEqOne_10])]

theorem evalDistinctIdentity_12 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    restrictedKernel s (rationalImage t S) = rationalImage t (restrictedKernel (s * t) S) := by
  dsimp only [restrictedKernel, rationalImage]
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]

section flatInProof_18
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : projLeftMatrix ι κ' * p = projLeftMatrix ι κ) (h₂ : p * inclRightMatrix ι κ = inclRightMatrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem elimIdentity_62 : firstProjection (rationalImage p S) = firstProjection S := by
  show rationalImage _ (rationalImage p S) = rationalImage _ S
  rw [mulIdentity_204, h₁]

include h₂

theorem flatEqEvalDistinct : flat (rationalImage p S) = rationalImage q (flat S) := by
  apply tIdentity_21 (ι := ι)
  rw [← matrixEqEvalDistinct, evalDistinctIdentity_12, h₁, matrixEqEvalDistinct, mulIdentity_204, h₂, mulIdentity_204]

theorem evalDistinctEqFlat :
    FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (rationalImage p S) = FiniteMassSubmoduleSystem.rank (flat S) - FiniteMassSubmoduleSystem.rank (rationalImage q (flat S)) := by
  rw [elimIdentity_55 S, elimIdentity_55 (rationalImage p S), elimIdentity_62 h₁, flatEqEvalDistinct h₁ h₂]
  ring

theorem matrixBound_196 (ℓ : Nat.Primes) :
    A.localImageDefectENNReal ℓ (projLeftMatrix ι κ) S + A.localImageDefectENNReal ℓ q (flat S) ≤
      A.localImageDefectENNReal ℓ (projLeftMatrix ι κ') (rationalImage p S) + A.localImageDefectENNReal ℓ p S := by
  classical
  have e := relEqEvalDistinct ℓ (projLeftMatrix ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [matrixEqEvalDistinct, matrixEqEvalDistinct, flatEqEvalDistinct h₁ h₂, grpOverIdentity_3 ℓ matrixEqOne_67,
    grpOverIdentity_3 ℓ matrixEqOne_67, SubmoduleSystem.Sub.hIdentity, h₂, ← SubmoduleSystem.Sub.hIdentity,
    (A.pl ℓ).T.relIdentity_10 matrixEqOne_67]
  rfl

theorem primesENNRealBound_2 :
    A.globalImageDefectENNReal (projLeftMatrix ι κ) S + A.globalImageDefectENNReal q (flat S) ≤ A.globalImageDefectENNReal (projLeftMatrix ι κ') (rationalImage p S) + A.globalImageDefectENNReal p S := by
  exact primesBound fun ℓ => matrixBound_196 h₁ h₂ S ℓ

end flatInProof_18

def toFunElim_4 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem matrixIdentity_520 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    projLeftMatrix ι κ' * matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v) = projLeftMatrix ι κ := by
  classical
  ext i (i' | k)
  · simp [Matrix.mul_apply, projLeftMatrix, matrixInProof_280, toFunElim_4, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, projLeftMatrix, matrixInProof_280, toFunElim_4]

theorem elimEqMatrix_5 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v) * inclRightMatrix ι κ = inclRightMatrix ι κ' * matrixInProof_280 e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, inclRightMatrix, matrixInProof_280, toFunElim_4]

theorem primesENNRealLeX {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.SubNilIsEmptyNilCases κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.SubNilIsEmptyNilCases ι (firstProjection S) a c X y) :
    ∃ X'', X' + A.globalImageDefectENNReal (projLeftMatrix ι κ) S + X ≤ X'' ∧
      A.SubNilIsEmptyNilCases (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := matrixMulApplyGt (Equiv.sumEmpty ι κ).symm (t := projLeftMatrix ι κ)
      (by
        ext i (j | j)
        · simp only [projLeftMatrix, reindexMatrix]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' hvImpl _ ih =>
    subst hT
    have h₁ := matrixIdentity_520 (ι := ι) e v
    have h₂ := elimEqMatrix_5 (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (flatEqEvalDistinct h₁ h₂ S).symm (by rwa [elimIdentity_62 h₁])
    have key := SubNilIsEmptyNilCases.step (toFunElim_4 ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, hvImpl k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [toFunElim_4] <;> congr)
    have hn : toFunElim_4 ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, evalDistinctEqFlat h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.globalImageDefectENNReal (projLeftMatrix ι _) S + A.globalImageDefectENNReal (matrixInProof_280 e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (primesENNRealBound_2 h₁ h₂ S) le_rfl
      _ = _ + (X' + A.globalImageDefectENNReal (projLeftMatrix ι _) (rationalImage (matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end NestShrinkNestData
end ArithmeticProofFramework
