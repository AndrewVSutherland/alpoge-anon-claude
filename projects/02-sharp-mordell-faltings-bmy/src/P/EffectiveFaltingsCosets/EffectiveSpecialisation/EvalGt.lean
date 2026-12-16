module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Sized
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.PderivEqPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
open MvPolynomial Arithmetic.V.EffectiveForm

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {arithmeticInProof_3 : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem sizedMvPowerSeries {derivOfComplex : ℕ} (hD : ∀ t l, Bounded derivOfComplex (arithmeticInProof_3 t l))
    (hDw : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmeticInProof_3 t l)) (t : T) (l : ι) :
    SizedImpl w J 1 derivOfComplex (MvPowerSeries.pderiv t (w l)) :=
  ⟨arithmeticInProof_3 t l, hD t l, by rw [pow_one, mul_comm]; exact hDw t l⟩

theorem SizedImpl.evalGt_2 {m N b rangeInProof_5 derivOfComplex : ℕ} (hcard : Fintype.card ι ≤ m) (hJImpl : Bounded rangeInProof_5 J)
    (hD : ∀ t l, Bounded derivOfComplex (arithmeticInProof_3 t l))
    (hDw : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmeticInProof_3 t l))
    {f : MvPowerSeries T F} (h : SizedImpl w J N b f) (t : T) :
    SizedImpl w J (N + 2) (N + 2 * b + 2 * rangeInProof_5 + derivOfComplex + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * arithmeticInProof_3 t l) := by
    intro P
    rw [AevalMvPowerSeriesTheory.pderivEqPolynomial, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← hDw t l]
    ring
  have hpowImpl : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * hpowImpl
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * arithmeticInProof_3 t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * arithmeticInProof_3 t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), Bounded g P →
        Bounded (2 * g + derivOfComplex + m) (∑ l, MvPolynomial.pderiv l P * arithmeticInProof_3 t l) := fun P hP =>
      Bounded.mono (by rw [Finset.card_univ]; omega)
        (Bounded.mprInProof Finset.univ _ fun l _ =>
          Bounded.mul (Bounded.evalGt_2 l hP) (hD t l))
    have hN : Bounded N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      boundedDegreeMvPolynomial_4 _ (by simpa using Nat.lt_two_pow_self.le)
    exact Bounded.intermediateFieldGt
      (Bounded.mono (by omega) (Bounded.mul hJImpl (hsum A hA)))
      (Bounded.mono (by omega)
        (Bounded.mul (Bounded.mul hN hA) (hsum J hJImpl)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
