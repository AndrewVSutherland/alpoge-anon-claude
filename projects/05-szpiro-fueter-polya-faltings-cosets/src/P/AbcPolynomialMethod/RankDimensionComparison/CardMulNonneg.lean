import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticConstantFamilyCondition

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

theorem realVolume (P : IdealIndRenameBindData) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (subringInProof B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(existsCastSubmatrix j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeIdentity : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeIdentity
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntegrableGaussianPDFRealMeasGeLeTheory.depLeCard j hκ hS hfin fun ω hω => IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentityCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h

theorem charpolyIdentityIdentity_2 {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity, IntegrableGaussianPDFRealMeasGeLeTheory.powIdentity_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring

theorem oneLeMaxSqrt (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ maxSqrt b n ε ∧ 20 * (n : ℝ) ≤ maxSqrt b n ε ∧
      Real.exp (-(maxSqrt b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hn0Impl : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have realInProof_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hClosedBallMembership : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : maxSqrt b n ε = 4 * n * M := rfl
  have hq : maxSqrt b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have varsX_3 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have extInProof_17 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hClosedBallMembership
      nlinarith [Real.sqrt_nonneg X]
    have hexpImpl : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hvalImpl : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hvalImpl

theorem expLeCharpolyIdentity {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0) := by
  unfold IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntegrableGaussianPDFRealMeasGeLeTheory.expIdentity_67 _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hJBound_2 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

theorem charpolyIdentityIdentity_3 {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (finsuppSingle_53 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (htailInProof_3 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : IdealIndRenameBindData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SubringLamCondition j (σ ^ 2) ∧
      (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (coeffCondition B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPosIdentity_3 : 0 < ν := by positivity
  have hDivLeSelfIdentity_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntegrableGaussianPDFRealMeasGeLeTheory.valuePos_56 _ one_pos _) (by positivity)
  intro σ hValuationGt
  have hLeMaxLeftIdentity_16 : 3 ≤ σ := (le_max_left _ _).trans hValuationGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValuationGt)
  let P : IdealIndRenameBindData :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyIdentityIdentity_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPosIdentity_3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatImpl := @realVolume P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        factorialBound := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatImpl hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatImpl hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionIdentity := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvImpl, hx⟩ β
      have h₁ := hvImpl β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvImpl, hx⟩ β
      have h₁ := hvImpl β
      have h₂ := hG' _ hx β
      simp only [morGt, IdealIndRenameBindData.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntegrableGaussianPDFRealMeasGeLeTheory.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfIdentity_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le

theorem cardMulNonneg : CardMaxSqrtCondition := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hJBound_2 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, finsuppSingle_53⟩ := oneLeMaxSqrt b n hn hε hε₁
  have helimInProof := expLeCharpolyIdentity j n (maxSqrt b n ε) hjn
  have hA : 0 < maxSqrt b n ε := by linarith
  have hDivPosIdentity_3 : 0 < maxSqrtExp b n ε := div_pos hε hA
  have hMaxSqrtIdentity : maxSqrtExp b n ε = ε / maxSqrt b n ε := rfl
  set A := maxSqrt b n ε with hAEqAdd
  set ν := maxSqrtExp b n ε with hν
  set c := (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hclImpl : expMaxSqrt b n ε ≤ c := mul_le_mul_of_nonneg_right helimInProof (by positivity)
  have hcl0 : 0 < expMaxSqrt b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hDivPosIdentity_3) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hJBound_2 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (expMaxSqrt b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hcl0 (pow_pos (mul_pos hε hDivPosIdentity_3) _))
  set Y := (b * n : ℝ) / D with hY
  have hY0Impl : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hMaxSqrtEqMax : maxSqrt_2 b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have kInProof : 0 < maxSqrt_2 b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm)
  have hMaxSqrtEqBy : Y ≤ maxSqrt_2 b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ maxSqrt_2 b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
    have h2 := Real.sq_sqrt hY0Impl
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ (b * n : ℝ) / maxSqrt_2 b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hPowEqLtTwoPowSelf_2 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hMaxSqrtIdentity]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclImpl (by positivity)) (by positivity)
  have htailInProof_3 : 5 * (ε / A) ≤ maxSqrt_2 b n ε := by rw [← hMaxSqrtIdentity]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
  have hvImpl : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hcl0 hvImpl, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6Impl⟩ := charpolyIdentityIdentity_3 j hε hε' hn0Impl hJBound_2 hA₁ hAn finsuppSingle_53 kInProof htailInProof_3 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ h6Impl⟩
  show expMaxSqrt b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hMaxSqrtIdentity]
  exact mul_le_mul_of_nonneg_right hclImpl hvImpl.le

end Arithmetic.E.ConstantFamily
