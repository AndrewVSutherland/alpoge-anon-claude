import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights.FinsetImageAddOfNonemptyNonemptyTheory

open Module IntermediateField DynamicalSetting

theorem oneBound_12 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (hvImpl : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, hqyImpl⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    hvImpl.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at hqyImpl
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hqyImpl
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hqyImpl
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← hqyImpl]
    simp
  obtain ⟨i, hi, hle⟩ := hvImpl.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
    (Finset.nonempty_range_iff.mpr hn)
  have hi' : i ≤ q.natDegree - 1 := by simp at hi; omega
  have h1 : v y ^ q.natDegree ≤ v y ^ (q.natDegree - 1) := by
    rw [← map_pow, key, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i : L) * v y ^ i ≤ 1 * v y ^ (q.natDegree - 1) := by
          gcongr
          · exact hint _
          · exact h.le
      _ = v y ^ (q.natDegree - 1) := one_mul _
  have h2 : v y ^ (q.natDegree - 1) < v y ^ q.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

end Arithmetic.Parshin.SpecialisationHeights.FinsetImageAddOfNonemptyNonemptyTheory

namespace Arithmetic.Parshin.SpecialisationHeights

open Module IntermediateField DynamicalSetting Arithmetic.Parshin.SpecialisationHeights.FinsetImageAddOfNonemptyNonemptyTheory

theorem isIntegralIsAlgebraic : AvoidsCentersCondition_4 := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have hdegImpl : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have htower : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have hupImpl : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, hM0Impl, hMle, hIsIntegralEqBy_11⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hMPos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0Impl
  have differentiableOnEqExp : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log hMPos hMle
  have nonnegativeLeMax := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have hfunImpl : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using hupImpl
  rw [hfunImpl] at nonnegativeLeMax
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, hM0Impl, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [htower, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ hdegImpl
    calc Real.log M ≤ Height.logHeight₁ x := differentiableOnEqExp
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using nonnegativeLeMax
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v hvImpl
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      hIsIntegralEqBy_11.map (algebraMap F⟮c⟯ AlgebraicClosureCarrier).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : AlgebraicClosureCarrier) * c := by
      show algebraMap F⟮c⟯ AlgebraicClosureCarrier ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ hupImpl
    rw [he] at hI
    rw [← map_mul]
    exact oneBound_12 v hvImpl hI

end Arithmetic.Parshin.SpecialisationHeights
