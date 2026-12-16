import P.AbcPolynomialMethod.SubspaceTheoremHeights.ComputableConditionCondition
import P.AbcPolynomialMethod.SubspaceTheoremHeights.SubmoduleZModArithmeticRoth
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem valueNeZero_238 (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : NoVanishingSubsum x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have hNeInProof : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) hNeInProof

omit [NumberField K] in
private theorem succNeZero_3 (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : NoVanishingSubsum x) (r : Fin (n + 1)) :
    succInProof n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : succInProof (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [succInProof, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (valueNeZero_238 hn hx 0)
  | succ k =>
    have e : succInProof (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [succInProof, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact valueNeZero_238 hn hx _

private theorem succGt_5 :
    IsIntegralHouseCondition (fun r j => ((1 : ℕ) : K) * succInProof (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight (succInProof (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold succInProof
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem succInProof_2 : ComputableConditionCondition_2 := by
  intro G C₃ C₇ naturalInProof_49 hMin hMk dualNumber_36 hSP argumentInProof_4 hSub n d t hn K _ _ hd x hs hValuationLeOne hA T infinitePlaceInProof_42 submoduleZMod_2 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    valueNeZero_238 hn hValuationLeOne (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases affineHeightBound_7 G C₃ C₇ (fun _ _ _ => 0) naturalInProof_49 hMin hMk dualNumber_36 hSP argumentInProof_4 hn hd
      (succInProof n) (fun _ => 1) (fun _ => Nat.one_pos) succGt_5 (fun _ => by simp)
      T infinitePlaceInProof_42 submoduleZMod_2 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (succNeZero_3 hn hs hValuationLeOne r)
  · exact absurd hValuationLeOne (hSub n K U hU x hs hyU)
  · exact h

end ExplicitBounds.SubspaceTheorem
