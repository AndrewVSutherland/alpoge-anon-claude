import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DerivWeierstrassPPeriodPair
import P.EllipticTranscendence.IsogenyEstimates.FinrankPos

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.IteratedDerivPeriodPairTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A

noncomputable section

theorem valueNeZero_644 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem valueNeZero_641 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section GeometricPoint

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem addIdentity_1123 (i : Fin 4) : Λ.periodPair_14 i = Λ.L2.ω₁ * Λ.w1Impl i + Λ.L2.ω₂ * Λ.w2Impl i := by
  fin_cases i <;> simp [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap, Λ.hM0Impl, Λ.hM1] <;> ring

theorem valueNeZero_660 (i : Fin 4) : Λ.periodPair_14 i ≠ 0 := by
  fin_cases i <;> simp [PeriodPairMatrixPrimData.periodPair_14, valueNeZero_644, valueNeZero_641]

theorem valueNeZero_622 : Λ.N ≠ 0 := by
  intro hN
  have hdetImpl : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at hdetImpl
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.hM0Impl
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hdetImpl]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hdetImpl]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨h10Impl, h00Impl⟩ := hind _ _ hA
  obtain ⟨h11Impl, h01Impl⟩ := hind _ _ hB
  have integerInProof_33 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp h00Impl
  have hMapDivIdentity : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp h01Impl
  apply valueNeZero_644 Λ.L1
  rw [e0, integerInProof_33, hMapDivIdentity]
  simp

theorem mvPolynomialEqAdd_8 (ℓ : ℕ) (hη : (subringMembership Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.periodPair_14 i * mvPolynomialInProof_7 Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (subringMembership Λ ℓ : ℂ)) =
      Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i := by
  simp only [mvPolynomialInProof_7, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hvImpl := valueNeZero_660 Λ i
  have h1 := valueNeZero_644 Λ.L2
  have e := addIdentity_1123 Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.periodPair_14 i = p := ⟨_, rfl⟩
  rw [hp] at hvImpl e ⊢
  subst e
  field_simp
  ring

theorem valueNeZero_490 {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem valueNeZero_208 (i : Fin 4) : (degreeOfInProof Λ i).im ≠ 0 := by
  have h1 := Λ.yEqZero_4.1
  have h2 := Λ.yEqZero_3.1
  fin_cases i
  · simpa [degreeOfInProof] using h1.ne'
  · have := valueNeZero_490 h1
    rw [inv_div] at this
    simpa [degreeOfInProof] using this
  · simpa [degreeOfInProof] using h2.ne'
  · have := valueNeZero_490 h2
    rw [inv_div] at this
    simpa [degreeOfInProof] using this

theorem addIdentity_1144 (i : Fin 4) (ζ : ℂ) (h : Λ.periodPair_14 i * ζ ∈ (Λ.detEqFromCols i).lattice) :
    ∃ m k : ℤ, ζ = m + k * degreeOfInProof Λ i := by
  have a1 := valueNeZero_644 Λ.L1
  have a2 := valueNeZero_641 Λ.L1
  have b1Impl := valueNeZero_644 Λ.L2
  have b2Impl := valueNeZero_641 Λ.L2
  fin_cases i
  · simp only [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [degreeOfInProof]
    field_simp
    linear_combination -hmn
  · simp only [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [degreeOfInProof]
    field_simp
    linear_combination -hmn
  · simp only [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [degreeOfInProof]
    field_simp
    linear_combination -hmn
  · simp only [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [degreeOfInProof]
    field_simp
    linear_combination -hmn

theorem valueEqZero_1043 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (finsuppSingle_53 : |ζ.im| ≤ IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ + 2)
    (h : Λ.periodPair_14 i * ζ ∈ (Λ.detEqFromCols i).lattice) : iccSin Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := addIdentity_1144 Λ i ζ h
  have hτ := valueNeZero_208 Λ i
  have himImpl : ((m : ℂ) + (k : ℂ) * degreeOfInProof Λ i).im = (k : ℝ) * (degreeOfInProof Λ i).im := by simp
  rw [himImpl, abs_mul] at finsuppSingle_53
  have hk : (k.natAbs : ℝ) ≤ (IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ + 2) / |(degreeOfInProof Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using finsuppSingle_53
  have hk2Impl : k.natAbs ≤ IsogenyEstimates.TranscendenceMethod.A.CutOutInWeightContainsSpecial Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * degreeOfInProof Λ i - (k : ℂ) * degreeOfInProof Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end GeometricPoint

section Num

theorem mulLeExp {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem powLeExp_2 {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (mulLeExp hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem powIdentity_486 (ℓ : ℕ) : ((periodPair_4 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [periodPair_4, endInProof_3]; push_cast; ring

theorem powIdentity_594 (ℓ : ℕ) : ((endInProof_3 ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [endInProof_3]; push_cast; ring

theorem powLeExp_16 {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have hPowBound_74 := powLeExp_2 (x := L) (by linarith) 30
  have hL1Impl : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast hPowBound_74
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem expBound_234 {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (hNNonneg : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := powLeExp_2 (x := L) (by linarith) 32
  have hL1Impl : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ hL1Impl (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ hL1Impl
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have hA0Impl : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem factorialLeExp_3 (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < periodPair_4 ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ) /
        Real.exp (-(matrixZMod ℓ + ℓ)) ^ k ≤ Real.exp (-(matrixZMod ℓ * periodPair_4 ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := powIdentity_486 ℓ
  have hD := powIdentity_594 ℓ
  have hTe : ((periodPair_4 ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact powLeExp_16 hL
  have hkT : (k : ℝ) ≤ periodPair_4 ℓ := by exact_mod_cast hk.le
  have hk0Impl : (0 : ℝ) ≤ k := by positivity
  have hfactImpl : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ hk0Impl (hkT.trans hTe) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(matrixZMod ℓ + ℓ)) ^ k = Real.exp (-(k * (matrixZMod ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ) *
        Real.exp (k * (matrixZMod ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ) *
        Real.exp (k * (matrixZMod ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (matrixZMod ℓ + 2 * ℓ) - 14 / 10 * matrixZMod ℓ * periodPair_4 ℓ +
          160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(matrixZMod ℓ * periodPair_4 ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ matrixZMod ℓ + 2 * ℓ := by unfold matrixZMod; positivity
        have h1 : (k : ℝ) * (matrixZMod ℓ + 2 * ℓ) ≤ periodPair_4 ℓ * (matrixZMod ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right hkT hρ
        simp only [matrixZMod, IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have hL1Impl : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ hL1Impl (by norm_num)
        have pointsInProof_17 : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem expBound_3 {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : OrderReductionHypotheses Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (valueNeZero_622 Λ)
  have differentiableOnEqExp : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ affineHeightImpl l1 := IsogenyEstimates.TranscendenceMethod.IsUnitAbsMulHeightTheory.affineHeightNonneg l1
  have hd1Impl : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : canonicalHeights_2 l1 Λ.N = 3 * affineHeightImpl l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have hFinrankIdentity_3 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have h6Impl : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact hFinrankIdentity_3
  linarith

end Main

section Proof

theorem normLeE {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.periodPair_14 i‖⁻¹ ≤ E := by
  have r1 := Λ.yEqZero_4.2.2
  have r2 := Λ.yEqZero_3.2.2
  have a1 := valueNeZero_644 Λ.L1
  have b1Impl := valueNeZero_644 Λ.L2
  have q1Impl : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have q2Impl : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 b1Impl)] at r2; linarith
  fin_cases i
  · simpa [PeriodPairMatrixPrimData.periodPair_14] using h1
  · simp only [PeriodPairMatrixPrimData.periodPair_14]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) q1Impl).trans h1
  · simpa [PeriodPairMatrixPrimData.periodPair_14] using h2
  · simp only [PeriodPairMatrixPrimData.periodPair_14]
    simpa using (inv_anti₀ (norm_pos_iff.2 b1Impl) q2Impl).trans h2

theorem normLeAdd_21 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap] using key _ _ (hB 1 0) (hB 1 1)
  · simp [PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap]; nlinarith
  · simp [PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap]; nlinarith

theorem expLePow_38 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have differentiableOnEqExp : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ := by unfold IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem leTransInProof_10 (h2InProof_5 : NumberFieldOrderReductionCondition_6) (h2f : NumberFieldOrderReductionCondition_4) (h2g : NumberFieldOrderReductionCondition_3) (lamInProof_82 : NumberFieldOrderReductionCondition_7) (proofInProof : MvPolynomialDegreeOfCondition_2) : NumberFieldOrderReductionCondition_11 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdegImpl finsuppSingle_53 a ha k hk
  have hLe_16 := H.hLe_16
  have hLogEqLeTrans : 1 ≤ ℓ := le_trans (by norm_num) hLe_16
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hLe_16
  have hValueNonneg_25 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, he2Impl⟩ := h2InProof_5 l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have hNle := expBound_3 Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (valueNeZero_622 Λ)
  have haTImpl : (a : ℝ) ≤ periodPair_4 ℓ := by exact_mod_cast ha
  have hT := powIdentity_486 ℓ
  have hT0Impl : (0 : ℝ) ≤ periodPair_4 ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have hB2 : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + periodPair_4 ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R : ℝ, R = Real.exp (-(matrixZMod ℓ + ℓ)) := ⟨_, rfl⟩
  have hR0Impl : 0 < R := by rw [hSubmoduleConditionEqMaxSubmodule]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 he2Impl
  obtain ⟨subfieldInProof, aevalPderiv_5⟩ : ∃ subfieldInProof : ℝ, subfieldInProof = 2 * Λ.N * ℓ * (1 + periodPair_4 ℓ + ℓ) * E := ⟨_, rfl⟩
  have hSubfieldEqBy_7 : 4 * ℓ * subfieldInProof ≤ Real.exp ℓ := by
    rw [aevalPderiv_5, hT, hE]; exact expBound_234 hℓ hNle (by linarith)
  have hBoundedDegreeMemUniv : E ≤ subfieldInProof := by rw [aevalPderiv_5]; exact le_mul_of_one_le_left hE0.le hB2
  have hRrNonneg : 0 < rangeInclusion ℓ := Real.exp_pos _
  have hrr1 : rangeInclusion ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold matrixZMod; nlinarith)
  have hMulEqDivLeOne : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * subfieldInProof ≤ 1 / (4 * ℓ) * rangeInclusion ℓ := by
    have hR' : R = rangeInclusion ℓ * Real.exp (-ℓ) := by
      rw [hSubmoduleConditionEqMaxSubmodule, rangeInclusion, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * subfieldInProof ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * subfieldInProof * (4 * ℓ) = (4 * ℓ * subfieldInProof) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ hSubfieldEqBy_7 (Real.exp_pos _).le
    rw [hR']
    calc rangeInclusion ℓ * Real.exp (-ℓ) * subfieldInProof = rangeInclusion ℓ * (Real.exp (-ℓ) * subfieldInProof) := by ring
      _ ≤ rangeInclusion ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * rangeInclusion ℓ := by ring
  have hSubfieldEqMulLeOfLeOneLeft : R * subfieldInProof ≤ rangeInclusion ℓ := hRK.trans (mul_le_of_le_one_left hRrNonneg.le hMulEqDivLeOne)
  have hSubfieldEqMulLeOfLeOneRight : R * subfieldInProof ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨FrameElimCondition, hMeasurableConditionIdentity⟩ : ∃ FrameElimCondition : ℝ,
      FrameElimCondition = Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ) + 160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ) :=
    ⟨_, rfl⟩
  have hValueNonneg_21 : 0 < subringMembership Λ ℓ := by
    unfold subringMembership
    have := norm_pos_iff.2 (valueNeZero_644 Λ.L2)
    positivity
  have hη : (subringMembership Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast hValueNonneg_21.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ UoImpl Λ (fun i => Λ.periodPair_14 i / 2) (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) ∧
      ‖MvPolynomial.eval (Λ.maxLeRange fun i => Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i)
        (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ FrameElimCondition := by
    intro w hw
    have hdec := mvPolynomialEqAdd_8 Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (subringMembership Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at hdec
    have hzt : ∀ i, ‖mvPolynomialInProof_7 Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have hviImpl := valueNeZero_660 Λ i
      have hsub : mvPolynomialInProof_7 Λ ℓ i t s - 1 / 2 = w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i / Λ.periodPair_14 i := by
        have := hdec i
        rw [eq_div_iff hviImpl]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := normLeAdd_21 Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := normLeE Λ E he1 he2Impl i
      calc ‖w‖ * ‖(Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i‖ * ‖Λ.periodPair_14 i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) hR0Impl.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * subfieldInProof := by
          have h3 : 1 + (a : ℝ) ≤ 1 + periodPair_4 ℓ + ℓ := by linarith
          rw [aevalPderiv_5]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hE0.le) hR0Impl.le
        _ ≤ 1 / (4 * ℓ) := hSubfieldEqMulLeOfLeOneRight
    have htbImpl : ‖t‖ ≤ rangeInclusion ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw he2Impl (by positivity) hR0Impl.le
        _ ≤ R * subfieldInProof := by gcongr
        _ ≤ rangeInclusion ℓ := hSubfieldEqMulLeOfLeOneLeft
    have hsbImpl : ‖s‖ ≤ rangeInclusion ℓ := by
      have hMulEqMulNonneg_4 : ‖(subringMembership Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hValueNonneg_21.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ periodPair_4 ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ periodPair_4 ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (valueNeZero_644 Λ.L2)
      have hNl : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, hMulEqMulNonneg_4]; field_simp
        _ ≤ R * (periodPair_4 ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (periodPair_4 ℓ + ℓ) * E) := by ring
        _ ≤ R * subfieldInProof := by
          have h3 : (periodPair_4 ℓ : ℝ) + ℓ ≤ 1 + periodPair_4 ℓ + ℓ := by linarith
          rw [aevalPderiv_5]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hE0.le) hR0Impl.le
        _ ≤ rangeInclusion ℓ := hSubfieldEqMulLeOfLeOneLeft
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ)) ≤
        ‖iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s)‖ :=
      fun i => (expLePow_38 ℓ hLogEqLeTrans).trans (lamInProof_82 l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.periodPair_14 i * mvPolynomialInProof_7 Λ ℓ i t s ∉ (Λ.detEqFromCols i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ + 2 := by
        have : 0 ≤ IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ := by unfold IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier; positivity
        linarith
      have himImpl : |(mvPolynomialInProof_7 Λ ℓ i t s).im| ≤ IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ + 2 := by
        have e1 : (mvPolynomialInProof_7 Λ ℓ i t s - 1 / 2).im = (mvPolynomialInProof_7 Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (mvPolynomialInProof_7 Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := valueEqZero_1043 Λ ℓ i _ himImpl hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [UoImpl, Set.mem_ofPred_eq]
      intro i
      rw [← hdec i]
      exact hoff i
    · have heq := proofInProof l Λ ℓ F t s hdegImpl hoff
      have hG : MvPolynomial.eval (Λ.maxLeRange fun i => Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i)
            (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.maxLeRange fun i => Λ.periodPair_14 i * mvPolynomialInProof_7 Λ ℓ i t s)
            (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i) =
            fun i => Λ.periodPair_14 i * mvPolynomialInProof_7 Λ ℓ i t s := funext fun i => (hdec i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ)) ≤
          ‖∏ i, iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (2 * endInProof_3 ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ)) ^ (2 * endInProof_3 ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s)‖ ^ (2 * endInProof_3 ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have hGenIdentity := finsuppSingle_53 t s htbImpl hsbImpl
      rw [heq, norm_mul] at hGenIdentity
      have hPosOfMulPosRightIdentity := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ)) /
              ‖∏ i, iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (2 * endInProof_3 ℓ)‖ := by
            rw [le_div_iff₀ hPosOfMulPosRightIdentity]; linarith
        _ ≤ Real.exp (-(14 / 10 * matrixZMod ℓ * periodPair_4 ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * IsogenyEstimates.TranscendenceMethod.A.charpolyCarrier ℓ * endInProof_3 ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = FrameElimCondition := by rw [hMeasurableConditionIdentity, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ UoImpl Λ (fun i => Λ.periodPair_14 i / 2) (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.maxLeRange fun i => Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i)
      (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hR0Impl.ne']
    exact (differentiableOnGtMvPolynomial_2 Λ (fun i => Λ.periodPair_14 i / 2) (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.maxLeRange fun i => Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i)
      (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ FrameElimCondition :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have hCauchySeqEqBy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0Impl hdc hC
  have hgam : gam Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.maxLeRange fun i => Λ.periodPair_14 i / 2 + w * (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) i)
      (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [iteratedDerivEqMvPolynomial Λ (fun i => Λ.periodPair_14 i / 2) (Λ.w1Impl + (a : ℂ) • Λ.w2Impl) _ k 0
      (hsub (Metric.mem_closedBall_self hR0Impl.le))]
    simp [gam, PeriodPairMatrixPrimData.valuationBound_7]
  rw [hgam]
  refine hCauchySeqEqBy.trans ?_
  rw [hMeasurableConditionIdentity, hSubmoduleConditionEqMaxSubmodule]
  exact factorialLeExp_3 ℓ k hLe_16 hk

end Proof

end

end IsogenyEstimates.TranscendenceMethod.IteratedDerivPeriodPairTheory
