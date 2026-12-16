module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

namespace HxyHsurjTheory

theorem zIdentity_88 {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticAbelianHeights_3) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have hq1Impl : (0 : ℚ) ≤ z.1 := h.1
  have hq2Impl : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast hq1Impl
  have h2 : 0 ≤ z.2 := by exact_mod_cast hq2Impl
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem hxyMem (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ arithmeticAbelianHeights_3 := by
  simp [arithmeticAbelianHeights_3]

end HxyHsurjTheory

open HxyHsurjTheory in
theorem totalDegreeInjOn_2 : QuantitativeEvalConditionCondition := by
  intro hSupportHouseLeDegree evenIffTwoDvd mapsToInProof hxyInProof hPowIdentity_14 naturalInProof_44 f ⟨e, he⟩
  by_contra hdegImpl
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticAbelianHeights_3} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := zIdentity_88 hz
    obtain ⟨x', y', rfl⟩ := zIdentity_88 hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases hSupportHouseLeDegree f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := evenIffTwoDvd f arithmeticAbelianHeights_3 (Or.inl rfl) hS fun n =>
      ⟨_, hxyMem _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := mapsToInProof (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, hvalImpl, hNormStrictBound⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := zIdentity_88 hz
      rw [he] at hvalImpl
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast hvalImpl)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using hNormStrictBound)
  · exact hxyInProof f arithmeticAbelianHeights_3 hL hinj
  · obtain ⟨n, hn⟩ := naturalInProof_44 f (hPowIdentity_14 f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := zIdentity_88 hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end Arithmetic.Deduction.BinaryValues
