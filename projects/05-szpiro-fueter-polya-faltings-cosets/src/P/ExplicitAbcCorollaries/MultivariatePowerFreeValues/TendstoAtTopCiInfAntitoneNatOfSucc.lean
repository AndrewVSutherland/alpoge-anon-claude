module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

public section

noncomputable section

namespace Corollaries

open Finset Filter Topology

variable {n : ℕ}

private lemma subEqPow_6 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma powBoundInProof_941 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    mvRootCountMod F q ≤ q ^ n := by
  unfold mvRootCountMod
  rw [← subEqPow_6 q]
  exact card_filter_le _ _

private lemma oneBound_298 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    powerFreeLocalFactor F k p ≤ 1 := by
  unfold powerFreeLocalFactor
  have : 0 ≤ (mvRootCountMod F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma valueNonneg_256 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ powerFreeLocalFactor F k p := by
  unfold powerFreeLocalFactor
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (mvRootCountMod F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := powBoundInProof_941 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma rangeFilterNonneg_2 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ powerFreePartialProduct F k z :=
  prod_nonneg fun _ hp => valueNonneg_256 F k (mem_filter.1 hp).2

private lemma rangeFilterBound_6 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    powerFreePartialProduct F k (z + 1) ≤ powerFreePartialProduct F k z := by
  unfold powerFreePartialProduct
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (rangeFilterNonneg_2 F k z)
      (oneBound_298 F k _)
  · exact le_rfl

theorem tendstoAtTopCiInfAntitoneNatOfSucc : MvPolynomialTendstoCondition := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (rangeFilterBound_6 F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact rangeFilterNonneg_2 F k z⟩

end Corollaries
