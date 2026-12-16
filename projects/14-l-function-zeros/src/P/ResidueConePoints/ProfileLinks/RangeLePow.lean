module

public import P.ResidueConePoints.ProfileLinks.ConeToNNReal
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddEqRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IntegralFinsetSumNatCastEqNatCastTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

open Classical in
theorem onePointIdentity (hp : 3 < p) :
    ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))).card = 3 := by
  have key : ∀ k l : ℕ, k < p → l < p → k ≠ l → (k : ZMod p) ≠ (l : ZMod p) := by
    intro k l hk hl existsDenCast h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    exact existsDenCast h
  have h12 : (1 : ZMod p) ≠ 2 := by exact_mod_cast key 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by exact_mod_cast key 1 3 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by exact_mod_cast key 2 3 (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem expBoundMembership {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {μ : ℝ} (h1 : (a : ℝ) ≤ μ) (h2 : μ ≤ 1.4 * a)
    (i : Fin (r + 1)) :
    0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i ∧
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i ≤ r := by
  have ha' : (0 : ℝ) < a := ha
  have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h2; linarith
  have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have ht0Impl : 0 ≤ 1 - 2 * μ / (3 * a) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have ht1Impl : 1 - 2 * μ / (3 * a) ≤ 1 := by
    have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
    linarith
  set t := 1 - 2 * μ / (3 * a)
  unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1Impl) hr0, mul_nonneg ht0Impl (sub_nonneg.2 hi)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1Impl) hr0, mul_nonneg ht0Impl hi0Impl]

theorem measurableMatrixZMod {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition n b)
    (hc : ZeroFreeHalfPlane.MeasurableCondition n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (onePoint_31 : FinSignTypeAttributeData r)
    (depInProof_136 : ∀ i j μ, onePoint_31 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b j μ) :
    MeasurableConditionCondition n ((3 * a) • onePoint_31) := by
  intro i
  have hX : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal := by
    fun_prop
  obtain ⟨Bc, hBc⟩ := hc.2.1
  refine ⟨fun m => ?_, ⟨3 * a * (Bc + r), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have e : ((3 * a) • onePoint_31) i m =
        fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b m μ) := by
      funext μ; simp [depInProof_136]
    rw [e]
    exact ((hc.1 m).add (hX.mul (hb.1 m))).const_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, depInProof_136]
    gcongr
    · exact hBc m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · obtain ⟨-, hμ1, coeffFinsupp_4⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        obtain ⟨hx0, hxr⟩ := expBoundMembership ha hμ1 coeffFinsupp_4 i
        rw [h1, mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        simpa using hxr
  · simp only [Pi.smul_apply, smul_eq_mul, depInProof_136]
    gcongr
    · exact hc.2.2.1 m μ
    · exact hb.2.2.1 m μ
  · funext μ
    simp [depInProof_136, hc.2.2.2 m hm, hb.2.2.2 m hm]

open Classical in
theorem coneEqSum (hp : 3 < p) {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (onePoint_31 : FinSignTypeAttributeData r)
    (depInProof_136 : ∀ i j μ, onePoint_31 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b j μ)
    (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5
        ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p)))
        (fun _ => a • b) j μ : ℝ) * matrixZMod r i +
      ∑ v ∈ ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))),
        (((a • c) j μ : ℝ≥0) + r * ((a • b) j μ : ℝ≥0) / 2 : ℝ)) ^ 2 =
      ∑ i : Fin (r + 1), ((((3 * a) • onePoint_31) i j μ : ℝ≥0) : ℝ) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) :=
    {OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} with hN
  have hcard : N.card = 3 := onePointIdentity hp
  have ha' : (0 : ℝ) < a := ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, hcard]
  rcases hb01 j μ with h0 | h1
  · have hle := ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.sumBound_78 (N := N) (fun _ => a • b) j μ
    have hg : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => a • b) j μ : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      simpa [h0] using hle
    rw [hg]
    simp [depInProof_136, h0]
    ring
  · obtain ⟨-, hμ1, coeffFinsupp_4⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
    have hμ0 : 0 < μ := lt_of_lt_of_le ha' hμ1
    have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at coeffFinsupp_4; linarith
    have hq : ((a / μ.toNNReal : ℝ≥0) : ℝ) = a / μ := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    have hidImpl : ZeroFreeHalfPlane.ComplexCarrier.minInProof_3 N (fun _ => a / μ.toNNReal) = 3 * a / μ - 2 := by
      unfold ZeroFreeHalfPlane.ComplexCarrier.minInProof_3
      rw [Finset.sum_const, hcard, hq, min_eq_left ((div_le_one hμ0).2 hμ1)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hpos : 0 < ZeroFreeHalfPlane.ComplexCarrier.minInProof_3 N (fun _ => a / μ.toNNReal) := by
      rw [hidImpl, sub_pos, lt_div_iff₀ hμ0]; linarith
    have e : ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => a • b) j μ = μ.toNNReal * onePointZMod_7 N (fun _ => a / μ.toNNReal) := by
      simp only [ZeroFreeHalfPlane.Cone.toNNRealInProof_5, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hg : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun _ => a • b) j μ : ℝ) = 3 * a - 2 * μ := by
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, (ZeroFreeHalfPlane.ComplexCarrier.minIdentity_4 N _ hpos).1, hidImpl]
      field_simp
    obtain ⟨hx0, -⟩ := expBoundMembership ha hμ1 coeffFinsupp_4 i
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, depInProof_136, h1, mul_one,
      Real.coe_toNNReal _ hx0, nsmul_eq_mul, Nat.cast_ofNat, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring

open Classical in
theorem rangeLePow_15 (S : PrimePowerFiltrationSystem D) {n r : ℕ} (hp : 3 < p) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition n b) (hc : ZeroFreeHalfPlane.MeasurableCondition n c)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (onePoint_31 : FinSignTypeAttributeData r)
    (depInProof_136 : ∀ i j μ, onePoint_31 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b j μ)
    (s : ℤ) :
    ∑ j ∈ Finset.range n, coneToNNReal p r {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun _ => a • b) (fun _ => a • c) j ≤ radius (coneAevalIdentity S n ((3 * a) • onePoint_31) Z s) ^ 2 := by
  have hT : MeasurableConditionCondition n ((3 * a) • onePoint_31) := measurableMatrixZMod ha hb hc hb01 hbs onePoint_31 depInProof_136
  have hip := matrixIdentity_32 S hT hT hZImpl (some s)
  have hx : conePairing (coneRev S n ((3 * a) • onePoint_31) Z (some s)) (coneRev S n ((3 * a) • onePoint_31) Z (some s)) =
      radius (coneAevalIdentity S n ((3 * a) • onePoint_31) Z s) ^ 2 := by
    simp [conePairing, coneRev]
  rw [← hx, hip, coneInProof_3]
  simp only [ZeroFreeHalfPlane.Cone.cardEqT, ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.measurePrimeEqMeasure]
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← integral_finset_sum]
  · refine setIntegral_congr_fun ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.measurableSetInProof_8 fun μ _ => ?_
    exact coneEqSum hp ha hb01 hbs onePoint_31 depInProof_136 j μ
  · intro i _
    obtain ⟨B, hB⟩ := (hT i).2.1
    refine ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.integrableOnGtIoc
      (((hT i).1 j).coe_nnreal_real.pow_const 2) ((B : ℝ) ^ 2) fun μ _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2

end ArtinLSeries.GaloisConjugateShifts.IntegralFinsetSumNatCastEqNatCastTheory
