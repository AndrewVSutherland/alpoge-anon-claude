module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

namespace ArithmeticProofFramework.BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem sumEqMatrix_2 (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
  ext; simp [arithmeticActionEqSum, Finset.sum_apply]

theorem arithmeticActionSubmoduleLe (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (piSubspace U).map T ≤ piSubspace U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity U _).2 fun i => ?_
  rw [sumEqMatrix_2]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((iffEquivIdentity U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem comapSubmoduleIdentity_27 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (piSubspace U).comap T = piSubspace U := by
  refine le_antisymm (fun x hx => (iffEquivIdentity U x).2 fun i => ?_)
    fun x hx => arithmeticActionSubmoduleLe hU hT ⟨x, hx, rfl⟩
  have hy := (iffEquivIdentity U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [sumEqMatrix_2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit => x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end ArithmeticProofFramework.BinaryForms
