module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.IntegralSubmoduleSystems.IntegralModelReduction.PadicValNat

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

def matrixInProof_522 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j => (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

theorem matrixIdentity_1187 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) :
    matrixInProof_522 P u q e = toidealMvPowerSeries (matrixInProof_375 P 0 q e) * symPowMatrix !![(1 : O), u; 0, 1] e := by
  ext i j
  have h := congrFun (congrFun (matrixIdentity_38 (A := O) !![(1 : O), u; 0, 1]
    ((P : O) * ((i : ℕ) : O), 1) e) ()) j
  simp only [monomialRow, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    one_mul, zero_mul, zero_add] at h
  change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
    ∑ k, ((matrixInProof_375 P 0 q e i k : ℤ) : O) * symPowMatrix !![(1 : O), u; 0, 1] e k j
  rw [add_comm, ← h]
  simp [matrixInProof_375]

theorem matrixEqFactorial_3 {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) (u : O) {q : ℕ} (hq : 1 ≤ q)
    (e : ℕ) :
    ∃ (EvalDegreeCondition : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      matrixInProof_522 P u q e = toidealMvPowerSeries V * EvalDegreeCondition ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ EvalDegreeCondition i j -
        (toidealMvPowerSeries (trunc ℤ q e) * symPowMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨hTrunc_2, V, L, h1, h2, h3, h4⟩ := ZeroFreeHalfPlane.matrixEqFactorial P hP 0 hq e
  refine ⟨toidealMvPowerSeries hTrunc_2 * symPowMatrix !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [matrixIdentity_1187, h1]
    have hm : toidealMvPowerSeries (V * hTrunc_2) = (toidealMvPowerSeries V : Matrix (Fin q) (Fin q) O) * toidealMvPowerSeries hTrunc_2 :=
      Matrix.map_mul (f := Int.castRingHom O)
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, toidealMvPowerSeries hTrunc_2 i k * symPowMatrix !![(1 : O), u; 0, 1] e k j) -
      ∑ k, toidealMvPowerSeries (trunc ℤ q e) i k * symPowMatrix !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : symPowMatrix !![(1 : ℤ), 0; 0, 1] e = 1 := by
      rw [← Matrix.one_fin_two]
      exact matrixEqOne_3 e
    have h3Impl : (P : ℤ) ∣ hTrunc_2 i k - trunc ℤ q e i k := by
      have h5 := h3 i k
      rw [hF] at h5
      have h6Impl : (trunc ℤ q e * (1 : Matrix (Fin e) (Fin e) ℤ)) = trunc ℤ q e := Matrix.mul_one _
      rwa [h6Impl] at h5
    obtain ⟨c, hc⟩ := h3Impl
    refine ⟨(c : O), ?_⟩
    simp only [toidealMvPowerSeries, Matrix.map_apply, Int.coe_castRingHom]
    rw [← Int.cast_sub, hc]
    push_cast
    ring

end ZeroFreeHalfPlane.Field
