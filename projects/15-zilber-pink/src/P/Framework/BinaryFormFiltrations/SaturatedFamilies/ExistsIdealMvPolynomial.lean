module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ConstSubSub
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace DetFinTwoValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {U : ℕ → M.Sub Unit}

def maximalIdealMembership (U : ℕ → M.Sub Unit) : GradedFamily M := fun e => piSubspace fun j : Fin e => U j

theorem sumArithmeticActionLe (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (maximalIdealMembership U e).map T ≤ maximalIdealMembership U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun i => ?_
  rw [show (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [arithmeticAction]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((iffEquivIdentity _ x).1 hx j))

theorem truncBound (hU : Monotone U) (q e : ℕ) : (maximalIdealMembership U e).map (trunc K q e) ≤ maximalIdealMembership U q := 
  sumArithmeticActionLe hU fun _ _ h => by simp [trunc, h.ne]

theorem matrixInProof_623 (hU : Monotone U) : (maximalIdealMembership U).FamIsSaturatedCondition := fun _ _ _ =>
  sumArithmeticActionLe hU fun i j h => by simp [linearMulMatrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem comapSubmoduleIdentity_78 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (maximalIdealMembership U (e + 1)).comap (linearMulMatrix α β e) = maximalIdealMembership U e := by
  refine le_antisymm (fun x hx => ?_) (comapSubmoduleIff.1 (matrixInProof_623 hU α β e))
  refine (comapSubmoduleIdentity_27 (T := .of fun i j : Fin e => linearMulMatrix α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [linearMulMatrix, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [linearMulMatrix, hβ]).le <| (iffEquivIdentity _ _).2 fun i => (iffEquivIdentity _ _).1 hx i.castSucc

theorem comapSubmoduleIdentity_74 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    maximalIdealMembership U e = (maximalIdealMembership U q).comap (trunc K q e) := by
  refine le_antisymm (comapSubmoduleIff.1 (truncBound hU q e)) fun x hx => (iffEquivIdentity _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [arithmeticActionEqSum, trunc, Fin.val_inj] using (iffEquivIdentity _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem comapSubmoduleIdentity_98 {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.comap F⁻¹ := comapSubmoduleIdentity (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def existsIdealMvPolynomial (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : GradedFamily M := fun e => (maximalIdealMembership U e).map (symPowMatrix g e)

theorem comapSubmoduleIdentity_28 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    existsIdealMvPolynomial g U e = (maximalIdealMembership U q).comap (matrixInProof_66 g q e) := by
  dsimp only [existsIdealMvPolynomial]
  rw [comapSubmoduleIdentity_98 (isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)), comapSubmoduleIdentity_74 hU hq e, comapEqV]; rfl

theorem matrixIdentity_458 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : linearMulMatrix α β e * symPowMatrix g e = symPowMatrix g (e + 1) *
    linearMulMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = rowPolynomial g 0 * C a + rowPolynomial g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [rowPolynomial, map_add, map_mul]
    ring
  ext i j
  rw [matrixIdentity_30, show symPowMatrix g e = detNeZero_2 _ e from rfl, mulIdentity_126 _ (natDegreeLtE g)]
  have hm (k : Fin (e + 1)) : linearMulMatrix a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [linearMulMatrix, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, detNeZero_2, symPowMatrix]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem hIdentityMatrixIdentity (hg : g.det ≠ 0) (hU : Monotone U) : (existsIdealMvPolynomial g U).FamIsSaturatedCondition := fun α β e => by
  rw [existsIdealMvPolynomial, existsIdealMvPolynomial, hIdentity, matrixIdentity_458 hg, ← hIdentity]
  exact monoIdentity _ (matrixInProof_623 hU _ _ e)

theorem comapSubmoduleIdentity_23 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (existsIdealMvPolynomial g U (e + 1)).comap (linearMulMatrix α β e) = existsIdealMvPolynomial g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (matrixNeZero_2 hg n)
  dsimp only [existsIdealMvPolynomial]
  rw [comapSubmoduleIdentity_98 (hu _), comapSubmoduleIdentity_98 (hu _), comapEqV,
    ← Matrix.mul_nonsing_inv_cancel_right _ (linearMulMatrix α β e) (hu e), matrixIdentity_458 hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← comapEqV, comapSubmoduleIdentity_78 hU _ (div_ne_zero h hg)]

end DetFinTwoValSuccTheory
end BinaryForms
end ArithmeticProofFramework
