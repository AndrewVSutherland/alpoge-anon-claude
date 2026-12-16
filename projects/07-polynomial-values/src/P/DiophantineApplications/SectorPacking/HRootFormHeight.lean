module
public import P.DiophantineApplications.SectorPacking.SectorPacking2

@[expose] public section

namespace Arithmetic.Deduction.SectorPacking
open MvPolynomial Arithmetic.Deduction.BinaryValues

private lemma totalDegreeInProof_5 (f : BinaryPolynomial) (hf : f ≠ 0) : PosTopCardEventuallyCurryIffData f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem hRootFormHeight : FilterConditionCondition_10 := by
  intro onePointInfty_2 hRoot leMaxRight hOdd formHeightImpl hEven f a hdegImpl ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  have htop := totalDegreeInProof_5 f hf
  rcases Nat.eq_zero_or_pos (finInf f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (onePointInfty_2 f a hdegImpl ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, hminImpl⟩ | ⟨-, hμ, hk, hminImpl⟩ | ⟨hμ, -⟩
  · exact Or.inl (leMaxRight f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := finInf f 1 f.totalDegree a with hLogHeight_12
    rw [hμ] at htop hLogHeight_12
    exact Or.inl (hOdd f k a htop ha hirr hminImpl hpos hLogHeight_12.symm)
  · set k := finInf f 1 f.totalDegree a with hLogHeight_12
    rw [hμ] at htop hLogHeight_12
    rcases formHeightImpl f k a htop hminImpl hk hLogHeight_12.symm with consValFinOne | ⟨b, hb⟩
    · exact Or.inr consValFinOne
    · exact Or.inl (hEven f k a b hirr hminImpl hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end Arithmetic.Deduction.SectorPacking
