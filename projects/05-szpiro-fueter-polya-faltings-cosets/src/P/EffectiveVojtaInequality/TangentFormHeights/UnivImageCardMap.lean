import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition3

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

namespace UnivImageDegreeCondition

theorem univImageIffDegree_3 (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ univImage q D ↔ μ.degree = D := by
  rw [univImage, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem castSuccGt_2 (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v hvImpl w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at hvImpl hw
  have hinit : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => hinit i
  funext i
  refine Fin.lastCases ?_ (fun j => hinit j) i
  omega

theorem antidiagonalTupleLePow (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (castSuccGt_2 q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v hvImpl
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at hvImpl
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end UnivImageDegreeCondition

open UnivImageDegreeCondition in
theorem univImageCardMap : UnivImageDegreeCondition := by
  intro q D
  refine ⟨univImageIffDegree_3 q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [univImage, Finset.card_map, Nat.add_sub_cancel]
  exact antidiagonalTupleLePow q' D

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData
