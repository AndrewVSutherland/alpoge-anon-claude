import P.FunctionFieldValuations.LaurentExpansions.ProdGt

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module WithZero SupportMulSubsetFinrankAddFinrankTheory
open scoped Classical LaurentSeries

theorem prodGtDual (h : ValuationSubringData_23) : LaurentExpansions.CharZeroSchemeCondition := by
  intro K L _ _ _ _ _ _ x u J hJImpl d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.valuationSubringInProof_20 K L x u
  have hu := e1.2 ⟨J, hJImpl⟩
  have e := fun z => (e2 J hJImpl z).1
  let T : pImpl (k • mvPolynomialEqAeval x) →ₗ[K] (Fin k → K) := .pi fun i => prodGt J 1 _ (-i - 1)
  let S : pImpl C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (prodGt J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, prodGtEqDep]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, prodGtEqDep, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : pImpl (k • mvPolynomialEqAeval x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : pImpl C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((expIff hd hC hu φ 0).2 (by simpa using φ.2 x))
  have k1Impl : finrank K T.ker ≤ canonicalHeights_2 (0 : Dv K L) := finrankBound_9 _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using withZeroIff.1 z.2 P
  have k2Impl : finrank K S.ker ≤ canonicalHeights_2 (C - k • mvPolynomialEqAeval x) := finrankBound_9 _ fun φ hφ => withZeroIff.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (expIff hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using withZeroIff.1 φ.2 P
  have c := hC.canonInProof hd
  obtain ⟨z, hz⟩ := rangeIffPresheaf T S (fun z φ => by
    have := h.valuationSubringInProof_70 K L x u J hJImpl d C hd hC (z * φ) fun P ne => by
      simpa [ne] using withZeroIff.1 (mulMemAdd_2 z.2 φ.2) P
    rw [mul_div_assoc, map_mul, coeffIdentity_39 k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • mvPolynomialEqAeval x)
      have c2 := c.asIdealEqP.2
      have c3Impl : (k • mvPolynomialEqAeval x).degree = k := by simp
      rw [canonicalHeightsEqOne_2] at k1Impl
      rw [finrank_fin_fun]
      change _ ≤ canonicalHeights_2 (k • mvPolynomialEqAeval x) + canonicalHeights_2 C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions
