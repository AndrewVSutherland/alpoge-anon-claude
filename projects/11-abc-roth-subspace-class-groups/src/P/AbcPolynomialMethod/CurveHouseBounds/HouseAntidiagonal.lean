import P.AbcPolynomialMethod.CurveHouseBounds.MvPolynomialAeval
import P.AbcPolynomialMethod.CurveHouseBounds.Matrix2
import P.AbcPolynomialMethod.CurveHouseBounds.SupportHouse

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section
variable {F : Type} [Field F] [NumberField F]

def HouseFilterRangeCondition_2 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((filterRange P e : 𝓞 F) : F)
    ≤ B

private theorem HouseFilterRangeCondition_2.valueNonneg_3 {P : (𝓞 F)[X][X]} {B : ℝ} (h : HouseFilterRangeCondition_2 P B) :
    0 ≤ B :=
  (houseNonneg_2 _).trans (h (0, 0))

private theorem houseLeMul_4 {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (houseBound_8 _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, houseEqN, mul_comm]
  gcongr

private theorem houseLeAdd_2 {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (houseLeCard_2 _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem HouseFilterRangeCondition_2.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : HouseFilterRangeCondition_2 P B) (hB : B ≤ B') :
    HouseFilterRangeCondition_2 P B' :=
  fun e => (h e).trans hB

theorem HouseFilterRangeCondition_2.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : HouseFilterRangeCondition_2 P B) (hQ :
    HouseFilterRangeCondition_2 Q C) :
    HouseFilterRangeCondition_2 (P + Q) (B + C) := fun e => by
  rw [filterRangeIdentity]
  exact (houseBound_10 _ _).trans (add_le_add (hP e) (hQ e))

theorem HouseFilterRangeCondition_2.existsCharZeroIsAlgClosed {P : (𝓞 F)[X][X]} {B : ℝ} (hP : HouseFilterRangeCondition_2 P B) : HouseFilterRangeCondition_2
    (-P) B := fun e => by
  rw [filterRangeIdentity_2, houseIdentity_2]
  exact hP e

theorem HouseFilterRangeCondition_2.intermediateFieldGt {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : HouseFilterRangeCondition_2 P B) (hQ :
    HouseFilterRangeCondition_2 Q C) :
    HouseFilterRangeCondition_2 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.existsCharZeroIsAlgClosed

theorem HouseFilterRangeCondition_2.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (prodMulDistribHprod : NatDegreeCoeffCondition_5 A T P) (hP :
    HouseFilterRangeCondition_2 P B)
    (hQ : HouseFilterRangeCondition_2 Q C) : HouseFilterRangeCondition_2 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.valueNonneg_3 hQ.valueNonneg_3
  simp only [filterRange, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine houseLeAdd_2 (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (prodMulDistribHprod.1.trans_lt hx)]) fun x _ => ?_
  refine houseLeAdd_2 hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((prodMulDistribHprod.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (houseBound_8 _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (houseNonneg_2 _) hP.valueNonneg_3)

theorem HouseFilterRangeCondition_2.derivPowerSeries {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prodMulDistribHprod : NatDegreeCoeffCondition_5 A T P) (hP
    : HouseFilterRangeCondition_2 P B) :
    HouseFilterRangeCondition_2 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [filterRange, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (houseLeMul_4 _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.valueNonneg_3)
  · simp [coeff_eq_zero_of_natDegree_lt (prodMulDistribHprod.1.trans_lt hi), houseEqZero,
      mul_nonneg (Nat.cast_nonneg A) hP.valueNonneg_3]

theorem HouseFilterRangeCondition_2.supportMonomial_13 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prodMulDistribHprod : NatDegreeCoeffCondition_5 A T P)
    (hP : HouseFilterRangeCondition_2 P B) :
    HouseFilterRangeCondition_2 (supportMonomial_13 P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [filterRange, supportMonomialEqDerivative, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (houseLeMul_4 _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.valueNonneg_3)
  · simp [coeff_eq_zero_of_natDegree_lt ((prodMulDistribHprod.2 i).trans_lt hj), houseEqZero,
      mul_nonneg (Nat.cast_nonneg T) hP.valueNonneg_3]

private theorem explicitBoundsCurves_15 (e : ℕ × ℕ) :
    HouseFilterRangeCondition_2 (arithmeticPolynomial e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [filterRangeIdentity_6]
  split_ifs <;> simp [houseEqOne, houseEqZero]

private theorem expInProof_130 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    HouseFilterRangeCondition_2 (mvPolynomialAeval_29 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [filterRangeEqCoeff, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (addEqMul_25 hG hm.1).2
    have h' := (addEqMul_25 hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (houseLeCard_2 _ _ fun m _ => xLeExp_3 (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem powBoundInProof_1028 {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem addLePow_176 {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def arithmeticInProof_36 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem logBound_347 :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod → (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((matrixInProof_494 a N (mvPolynomialAeval_29 matrixSubmoduleZMod) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (arithmeticInProof_36 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((matrixInProof_423 a N (mvPolynomialAeval_29 matrixSubmoduleZMod) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N)) := by
  intro a N F _ _ matrixSubmoduleZMod Λ hΛ hG hcoefImpl
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (arithmeticInProof_36 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [arithmeticInProof_36, n, m]
  have differentiableOnEqExp : ∀ x : 𝓞 F, house (x : F) ≤ arithmeticInProof_36 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ arithmeticInProof_36 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [arithmeticInProof_36])
    refine logLeB_2 (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have prodMulDistribHprod := natDegreeMapLeNatDegreeEq hG
  have hG0Impl := expInProof_130 hG hcoefImpl
  have hg := hG0Impl.derivPowerSeries prodMulDistribHprod
  have ht := hG0Impl.supportMonomial_13 prodMulDistribHprod
  have hAntidiagonal := prodMulDistribHprod.derivPowerSeries
  have hAntidiagonal_2 := prodMulDistribHprod.supportMonomial_13
  have hk : ∀ k, NatDegreeCoeffCondition_5 N (a * N) (arithmeticPolynomial (finsuppEquivFunOnFinite (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (leRflAbsurd _).mono ((nBound_15 k).1.trans (Nat.sub_le _ _))
      (nBound_15 k).2
  have hu := fun k => explicitBoundsCurves_15 (F := F) (finsuppEquivFunOnFinite (N - 1) (a * N) k)
  have hlinImpl : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      HouseFilterRangeCondition_2 P ((n + 1) * (m + 1) * (c * E)) →
      HouseFilterRangeCondition_2 P (arithmeticInProof_36 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ addLePow_176 hn hm hc hE)
  refine ⟨fun o c => differentiableOnEqExp _ ?_, fun o c => differentiableOnEqExp _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [matrixInProof_494, Fin.addCases_left, derivativeInProof_4, derivationMvPolynomial_2]
      have hIsUnitIdentity_3 := (hg.mul hAntidiagonal ((hu c).supportMonomial_13 (hk c))).intermediateFieldGt
        (ht.mul hAntidiagonal_2 ((hu c).derivPowerSeries (hk c)))
      have hMulBound_32 := (hg.mul hAntidiagonal (hg.supportMonomial_13 hAntidiagonal)).intermediateFieldGt (ht.mul hAntidiagonal_2 (hg.derivPowerSeries hAntidiagonal))
      refine ((hg.mul hAntidiagonal hIsUnitIdentity_3).intermediateFieldGt ((hu c).mul (hk c) hMulBound_32)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (powBoundInProof_1028 hn hm E)
    | right c =>
      simp only [matrixInProof_494, Fin.addCases_right]
      exact hlinImpl (c := 1) (by linarith)
        ((hG0Impl.mul prodMulDistribHprod (explicitBoundsCurves_15 _)).existsCharZeroIsAlgClosed.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [matrixInProof_423, Fin.addCases_left]
      exact hlinImpl (c := 1) (by linarith) (((hu c).mul (hk c) hG0Impl).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [matrixInProof_423, Fin.addCases_right]
      exact hlinImpl (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end ExplicitBounds.CurvesImpl
