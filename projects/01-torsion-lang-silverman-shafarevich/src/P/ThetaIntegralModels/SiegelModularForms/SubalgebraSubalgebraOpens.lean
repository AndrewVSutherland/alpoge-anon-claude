module
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def subalgebraSubalgebraOpens_2 (g M : ℕ) : Subalgebra ℚ (subalgebraOpens g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) (insert (subalgebraOpens_8 g)
    (Set.range fun p : Multiset (Fin g) × CharZeroDerivationRankGermData g M => subalgebraOpens_9 p.1 M p.2)))

private def elimInProof_139 (t : arithmeticAbelianHeights_4 g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def derivationSubalgebraOpens_3 (t : arithmeticAbelianHeights_4 g) : Derivation ℂ (subalgebraOpens g) (subalgebraOpens g) :=
  elimInProof_139 t • subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1)

private theorem detMemO {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (subalgebraOpens g)}
    (A : Matrix n n (subalgebraOpens g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem subalgebraOpensMembership_9 (M : ℕ) : subalgebraOpens_8 g ∈ subalgebraSubalgebraOpens_2 g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem subalgebraOpensMembership_7 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_9 s M c ∈ subalgebraSubalgebraOpens_2 g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem adjoinInductionMemMem_3 {M : ℕ} (t : arithmeticAbelianHeights_4 g) {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens_2 g M) :
    derivationSubalgebraOpens_3 t F ∈ subalgebraSubalgebraOpens_2 g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [derivationSubalgebraOpens_3, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [derivationSubalgebraOpens_3, Derivation.smul_apply, subalgebraIdentity_5]
      split_ifs with ht
      · subst ht
        rw [elimInProof_139, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [derivationSubalgebraOpens_3, Derivation.smul_apply, subalgebraEqZero, smul_zero]
        exact zero_mem _
      | some p =>
        rw [derivationSubalgebraOpens_3, Derivation.smul_apply, subalgebraEqSubalgebraOpens, smul_smul, elimInProof_139,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact subalgebraOpensMembership_7 _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (subalgebraOpens g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem subalgebraOpensIdentity_11 (G : arithmeticAbelianHeights_4 g → subalgebraOpens g) :
    subalgebraOpens_5 G = subalgebraOpens_8 g ^ (2 * g + 3) * (Matrix.of fun s t => derivationSubalgebraOpens_3 t (G s)).det := by
  have hB : (Matrix.of fun s t => derivationSubalgebraOpens_3 t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (subalgebraOpens g) (elimInProof_139 t)) t *
        (Matrix.of fun s t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, derivationSubalgebraOpens_3, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, subalgebraOpens_5, subalgebraInProof_12.matrixDependent]
  simp only [elimInProof_139, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem sInfLeSubsetAdjoinLe (g M : ℕ) : subalgebraSubalgebraOpens g M ≤ subalgebraSubalgebraOpens_2 g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (subalgebraOpensMembership_9 M) (subalgebraOpensMembership_7 0 M c)
  · exact mul_mem (pow_mem (subalgebraOpensMembership_9 M) _)
      (detMemO _ fun i j => subalgebraOpensMembership_7 {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => expInProof_5 M (f s)) i F s ∈ subalgebraSubalgebraOpens_2 g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (subalgebraOpensMembership_9 M) (subalgebraOpensMembership_7 0 M (f s))
    rw [subalgebraOpensIdentity_11]
    exact mul_mem (pow_mem (subalgebraOpensMembership_9 M) _)
      (detMemO _ fun s t => adjoinInductionMemMem_3 t (hG s))

end Arithmetic.AbelianHeights
