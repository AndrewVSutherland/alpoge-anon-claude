import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.FinrankLeMax

namespace Arithmetic.FunctionFieldCurves.Pair

open Module RankKerCompTheory

theorem hmarkedConstantH : FinrankConditionCutOutInWeight_8 := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U hJImpl c hc hmarkedImpl hPowEqLeTrans_2
  obtain ⟨constantHImpl, hConstantHGenus⟩ := hJImpl.genusImpl
  have hUf : FiniteDimensional k U := finiteDimensionalInProof_15 hL hJImpl
  have hWfImpl : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := finrankIdentity_29 (LinearMap.fst k F F') V
    have h2 := finrankIdentity_29 (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact hJImpl.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact hJImpl.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨extInProof, hU2Impl⟩ := hinj U le_rfl
  have hle1 : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (hJImpl.le hu).1
  have hle2 : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (hJImpl.le hu).2
  obtain ⟨E, hE, hRealBound_6, hLamBoundIdentity⟩ := hB k F X (U.map (LinearMap.fst k F F')) c hle1
    (by rw [constantHImpl, extInProof]; omega) (by rw [constantHImpl]; omega)
  obtain ⟨E', hEImpl, hHELinearMap, hHELinearMap_2⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c hle2
    (by rw [hConstantHGenus, hU2Impl]; omega) (by rw [hConstantHGenus]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E hle1 le_rfl
    (by rw [constantHImpl, extInProof]; omega) (by rw [constantHImpl]; omega) hE (by rw [extInProof]; omega) hRealBound_6 hLamBoundIdentity
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [linearMapIdentity_24, ← pow_add], constantHImpl] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, hCoeffMemExpBound, hSizeBoundHE, hFinrankIdentity_14⟩ := sizeBound hS a U ((2 : ℤ) • X.K + 0) E' hJImpl ha hle1 hEImpl
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' hle2
    (Submodule.map_mono hVU) (by rw [hConstantHGenus, hU2Impl]; omega) (by rw [hConstantHGenus]; omega) hFinrankIdentity_14
    (by rw [hV2]; omega) hHELinearMap hHELinearMap_2
  rw [← linearMapIdentity_18, ← linearMapIdentity_18, ← linearMapIdentity_17, hConstantHGenus] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      pImpl k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [linearMapIdentity_16, linearMapIdentity_24, linearMapIdentity_24]
    refine (mul_le_mul' ?_ ?_).trans (mulLeAdd_25 hL _ _)
    · exact (pow_le_pow_left' hSizeBoundHE 95).trans (nPowBound hL E₁ 95)
    · exact (pow_le_pow_left' hle1 5).trans (nPowBound hL _ 5)
  have : FiniteDimensional k (pImpl k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.ratFunc_5 k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := finrankLeMax hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have h6Impl := finrankBound_73 (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : EqnLocallyOpensToBaseData k F).asIdealEqP = 0 := Finsupp.sum_zero_index
  simp only [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, h0, hL.ratFunc_7 k F X, constantHImpl, le_max_iff] at h5 hCoeffMemExpBound
  push_cast at *
  omega

end Arithmetic.FunctionFieldCurves.Pair
