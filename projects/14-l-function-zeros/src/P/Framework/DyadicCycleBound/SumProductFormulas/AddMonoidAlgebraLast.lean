module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def primrecGtRange (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def AddMonoidAlgebraCondition (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  primrecGtRange vr (fun (_ : G) _ => D) j < H 0 + primrecGtRange vr n j ∧ H 0 + primrecGtRange vr n j ≤ H j + primrecGtRange vr (fun (_ : G) _ => D) j

def expBound (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if AddMonoidAlgebraCondition H D vr n then 2 ^ (primrecGtRange vr (fun (_ : G) _ => D) (.last r) - primrecGtRange vr n (.last r)) else 0

lemma cardBound_72 (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    primrecGtRange vr n j ≤ card G * (card C * m) := by
  unfold primrecGtRange
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def eeInProof (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : matrixInProof_7 :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma rangeEqAdd_12 (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), eeInProof h D vr n k = h + primrecGtRange vr n j - primrecGtRange vr (fun (_ : G) _ => D) j := by
  simp only [eeInProof, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, primrecGtRange, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma lastIdentity_6 (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    supportLeUniv (eeInProof h D vr n) = h + primrecGtRange vr n (.last r) - primrecGtRange vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (eeInProof h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [eeInProof, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [supportLeUniv, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using rangeEqAdd_12 (D := D) h vr n (.last r)

lemma iffAddMonoidAlgebra (vr : C → Fin r) (n : G → C → ℕ) : RangeSubmoduleCondition H r (eeInProof (H 0) D vr n) ↔ AddMonoidAlgebraCondition H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [rangeEqAdd_12] at this; omega
  · have := hw ⟨j, hj⟩; rw [rangeEqAdd_12 (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma finsuppEqExpBound (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * comapBoundZeroLeOneLe H (r + 1) (normEqCastGt (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * expBound H D vr n : ℤ) : ℚ) := by
  have hprodImpl : normEqCastGt (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (eeInProof (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, normEqCastGt, AddMonoidAlgebra.single_mul_single, one_mul, eeInProof]
  rw [hprodImpl, comapBoundZeroLeOneLe, coeffSumEqPow, lastIdentity_6, expBound]
  by_cases hw : AddMonoidAlgebraCondition H D vr n
  · have hle : primrecGtRange vr n (.last r) ≤ primrecGtRange vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(iffAddMonoidAlgebra vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (iffAddMonoidAlgebra vr n).1 hw, hw]

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
