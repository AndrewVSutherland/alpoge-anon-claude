module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationMvPolynomialCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.ArithmeticConditionCondition_5

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ}

theorem linearIndependentGtKaehler_2 (hB : CharZeroMatrixCondition) {T : Fin g → F} (h : AlgebraicIndependent AlgebraicClosureCarrier T) :
    LinearIndependent F fun i => KaehlerDifferential.D AlgebraicClosureCarrier F (T i) := by
  by_contra hn
  apply ((hB AlgebraicClosureCarrier F g T).2.1.1 h)
  simp only [natDegreeIdentity, one_smul]
  exact (exteriorPower.ιMulti F g).map_linearDependent _ hn

public theorem basisCoeffInProof : ValuationDerivationCondition_2 := by
  intro F _ _ s v g T hB hvImpl hT
  obtain ⟨-, -, D, hD⟩ := (hB AlgebraicClosureCarrier F g T).2.2 hT.basis
  have hli := linearIndependentGtKaehler_2 hB hT.basis.1
  have coeff : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D AlgebraicClosureCarrier F f = ∑ j, a j • KaehlerDifferential.D AlgebraicClosureCarrier F (T j) → ∀ j, D j f = a j := by
    intro f a ha j
    have := Fintype.linearIndependent_iff.1 hli (fun j => D j f - a j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← ha, sub_self])
    exact sub_eq_zero.1 (this j)
  have hint : ∀ j f, v f ≤ 1 → v (D j f) ≤ 1 := by
    intro j f hf
    obtain ⟨a, ha, hda⟩ := hT.span f hf
    rw [coeff f a hda j]
    exact ha j
  refine ⟨D, fun i j =>
    coeff (T i) (fun j => if i = j then 1 else 0) (by simp [ite_smul, Finset.sum_ite_eq]) j, hint, fun j f hf => ?_⟩
  by_cases rEqZero : f = 0
  · simp [rEqZero]
  obtain ⟨K, π, hSK, -, hValueNeZero, primrecSuccPolynomial, hvalImpl⟩ := hvImpl.level {f}
  obtain ⟨n, hn⟩ := hvalImpl f (hSK (by simp)) rEqZero
  have hq0Impl : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hValueNeZero)
  have hn1 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ hq0Impl primrecSuccPolynomial).1 (hn ▸ hf)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn1.le
  rw [zpow_natCast] at hn
  have hm : m ≠ 0 := by omega
  have hc : π ^ m ≠ 0 := pow_ne_zero _ hValueNeZero
  have hvc : v (algebraMap AlgebraicClosureCarrier F (π ^ m)) = s.v π ^ m := by rw [hvImpl.const, map_pow]
  obtain ⟨u, hu⟩ : ∃ u, u = (algebraMap AlgebraicClosureCarrier F (π ^ m))⁻¹ * f := ⟨_, rfl⟩
  have hfu : f = π ^ m • u := by
    rw [Algebra.smul_def, hu, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc), one_mul]
  have hu1 : v u ≤ 1 := by
    rw [hu, map_mul, map_inv₀, hvc, hn, inv_mul_cancel₀ (pow_ne_zero _ hq0Impl.ne')]
  rw [hfu, (D j).map_smul, Algebra.smul_def, map_mul, hvc]
  calc s.v π ^ m * v (D j u) ≤ s.v π ^ m * 1 := mul_le_mul_of_nonneg_left (hint j u hu1) zero_le
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ hq0Impl.le primrecSuccPolynomial hm

end Arithmetic.AbelianHeights.Dual.ArithmeticConditionCondition_5
