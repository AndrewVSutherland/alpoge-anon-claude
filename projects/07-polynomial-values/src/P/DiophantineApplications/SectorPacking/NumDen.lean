module
public import P.DiophantineApplications.SectorPacking.SectorPacking2

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.SectorPacking
open MvPolynomial Arithmetic.Deduction.BinaryValues

private theorem aevalLeTotalDegree_20 (L : Fin 2 → BinaryPolynomial) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : BinaryPolynomial) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def mvPolynomialDvdAeval (a b : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def binaryPolynomial_52 (a b : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem binaryPolynomialEqAlgHom_2 {a b : ℚ} (ha : a ≠ 0) :
    (binaryPolynomial_52 a b).comp (mvPolynomialDvdAeval a b) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [mvPolynomialDvdAeval, binaryPolynomial_52, ← C_mul, ← mul_assoc, ha]
  · simp [mvPolynomialDvdAeval, binaryPolynomial_52]

private theorem binaryPolynomialEqAlgHom_3 {a b : ℚ} (ha : a ≠ 0) :
    (mvPolynomialDvdAeval a b).comp (binaryPolynomial_52 a b) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [mvPolynomialDvdAeval, binaryPolynomial_52]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [mvPolynomialDvdAeval, binaryPolynomial_52]

private theorem binaryPolynomialLeOne (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : BinaryPolynomial).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem numDen_5 : MatrixConditionQuantitativeCondition_2 := by
  intro hT hM f q hq hdegImpl
  set a : ℚ := (q.num : ℚ) with mvPowerSeriesSlice
  set b : ℚ := (q.den : ℚ) with hcposInProof_3
  have ha : 0 < a := by rw [mvPowerSeriesSlice]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [hcposInProof_3]; exact_mod_cast q.den_pos
  have hQEqNumDivDen : q = a / b := (Rat.num_div_den q).symm
  let σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := AlgEquiv.ofAlgHom (mvPolynomialDvdAeval a b) (binaryPolynomial_52 a b)
    (binaryPolynomialEqAlgHom_3 ha.ne') (binaryPolynomialEqAlgHom_2 ha.ne')
  have hplImpl : ∀ z, finsuppEqAdd σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, finsuppEqAdd, ev, mvPolynomialDvdAeval]
  have h0 : finsuppEqAdd σ 0 = 0 := by rw [hplImpl]; simp
  have hpre : finsuppEqAdd σ ⁻¹' arithmeticDeduction q = arithmeticAbelianHeights_3 := by
    ext z
    simp only [Set.mem_preimage, hplImpl, arithmeticDeduction, arithmeticAbelianHeights_3, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, hQEqNumDivDen]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (finsuppEqAdd σ) := (hT σ f arithmeticAbelianHeights_3 h0).2.1.2
  have himgImpl : finsuppEqAdd σ '' arithmeticAbelianHeights_3 = arithmeticDeduction q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      finsuppEqAdd σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [hplImpl]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, mvPowerSeriesSlice, hcposInProof_3]
      field_simp
      ring
    · rfl
  have coeffInProof_54 : 3 ≤ (σ f).totalDegree := by
    refine hdegImpl.trans ?_
    calc f.totalDegree = (binaryPolynomial_52 a b (mvPolynomialDvdAeval a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, binaryPolynomialEqAlgHom_2 ha.ne', AlgHom.id_apply]
      _ ≤ (mvPolynomialDvdAeval a b f).totalDegree :=
          aevalLeTotalDegree_20 _ (binaryPolynomialLeOne a b) _
  rcases hM (σ f) coeffInProof_54 with h | h
  · left
    rw [← himgImpl]
    exact (hT σ f arithmeticAbelianHeights_3 h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (arithmeticDeduction q) h0).2.2.2.2.2.1 (by rwa [hpre])

end Arithmetic.Deduction.SectorPacking
