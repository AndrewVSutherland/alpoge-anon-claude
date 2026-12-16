import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem applyNatCastLeOneNotGe : ArithmeticSubmoduleMatrixCondition_12 := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m hvImpl hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.valuationInProof_4 AlgebraicClosureCarrier v fun n => hvImpl.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, prodEqMul⟩ := T.valuationInProof_12 AlgebraicClosureCarrier K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, l2Impl⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have expLeNorm := (l2Impl m φ).1 (hL _ l1)
  rw [valuationLtIsAlgebraic] at prodEqMul
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (asIdealEqP X),
    algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have g0Impl : ∀ p, v (p.eval (Q.val X.x)) ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly AlgebraicClosureCarrier β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (g0Impl _)) _
  have k := (h1 v e (fun i => (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (asIdealEqP X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (g0Impl _)) t0 (by positivity)] at this
    exact (g0Impl _).trans (mod_cast this)).2 hvImpl
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have k1Impl : v N.factorial ≤ v (asIdealEqP X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hvImpl.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (logHeightLeFinrank_2 β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at prodEqMul
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ prodEqMul) (by positivity)) expLeNorm
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right k1Impl (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end Arithmetic.Parshin.PluricanonicalDegree
