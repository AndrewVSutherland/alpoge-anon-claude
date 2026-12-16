module
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries8
public import P.DiophantineApplications.PolynomialValueRadicals.CoeffLePow

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def corollariesInProof_96 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

theorem mulLeMulPowLePowRightLe_2 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    corollariesInProof_96 e H ≤ corollariesInProof_96 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)

private theorem primrecGtPow_9 : Primrec fun e : ℕ => 2 ^ e := by
  have h := Primrec.nat_iterate (f := fun e : ℕ => e) (g := fun _ : ℕ => 1) (h := fun _ x : ℕ => 2 * x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem primrecInProof_6 : Primrec₂ corollariesInProof_96 := by
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrecGtPow_9.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [corollariesInProof_96, Nat.succ_eq_add_one]; ring

private theorem castRingHomEqNatDegree {P : ℚ[X]} {e H : ℕ} (h : NatDegreeCoeffCondition_2 P e H) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H : ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, hHsizeIdentity_2, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have : A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact hHsizeIdentity_2

theorem polynomialCondition_3 {f q G : ℚ[X]} {e H : ℕ} (hG0Impl : G ≠ 0) (hf : PolynomialCondition_2 f e H) (hG : PolynomialCondition_2 G e H)
    (h : f * q = G) : PolynomialCondition_2 q e (corollariesInProof_96 e H) := by
  obtain ⟨a, ha0, haHImpl, hfz⟩ := hf
  obtain ⟨b, hb0Impl, hBDvdH, mvPolynomialEval_42⟩ := hG
  obtain ⟨F, hF, hFH⟩ := castRingHomEqNatDegree hfz
  obtain ⟨B, hB, hCoeffBound⟩ := castRingHomEqNatDegree mvPolynomialEval_42
  set φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0Impl.ne'
  have rEqZero : f ≠ 0 := by rintro rfl; exact hG0Impl (by simp [← h])
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') rEqZero (by rw [← hF, Polynomial.map_zero])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') hG0Impl (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have hValueNonneg_22 : κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have hLogEqSqrtNonneg : 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have hPolynomialDistinct_15 : F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1 : F.map φ = C (κ : ℚ) * F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have hfaImpl : f = C ((κ : ℚ) / a) * F₀.map φ := by
    have hc : C (a : ℚ) * f = C (κ : ℚ) * F₀.map φ := by rw [← hF, e1]
    calc f = C ((a : ℚ)⁻¹) * (C (a : ℚ) * f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have hdivImpl : B.map φ = F₀.map φ * (C ((κ : ℚ) * b / a) * q) := by
    rw [hB, ← h, hfaImpl, show (κ : ℚ) * b / a = κ / a * b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, hdivImpl⟩
  have hR' : R.map φ = C ((κ : ℚ) * b / a) * q :=
    mul_left_cancel₀ hPolynomialDistinct_15 (by rw [← Polynomial.map_mul, ← hR, hdivImpl])
  have hR0Impl : R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have hAevalEqMulLeMulRight_2 : B.natDegree ≤ e := by
    have := mvPolynomialEval_42.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have hDegreeLeMul : R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) hR0Impl
    rw [← hR] at this
    omega
  have hMulEqMulLeMulOfNonnegRight_14 : κ.natAbs ≤ H := by
    have hd : κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl : (F.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have hAlgebraMapNeZero : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd hAlgebraMapNeZero hd).trans (by exact_mod_cast hl)
  have flatVleft_3 : ((κ.natAbs : ℕ) : ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg hLogEqSqrtNonneg]
  have key : C (((κ.natAbs * b : ℕ)) : ℚ) * q = C (a : ℚ) * R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [flatVleft_3]
    field_simp
  have expInProof_149 : 1 ≤ H := by omega
  have hM1 : 1 ≤ 2 ^ e * (e + 1) * H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ : corollariesInProof_96 e H = 2 ^ e * (e + 1) * H * H * H := by
    simp only [corollariesInProof_96]
    ring
  refine ⟨κ.natAbs * b, Nat.mul_pos (Int.natAbs_pos.2 hValueNonneg_22) hb0Impl, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1 : κ.natAbs * b ≤ H * H := Nat.mul_le_mul hMulEqMulLeMulOfNonnegRight_14 hBDvdH
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans hDegreeLeMul)
  · refine ⟨a * R.coeff i, ?_, ?_⟩
    · have hCastSuccIdentity_2 := coeffLePow_2 (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) hAevalEqMulLeMulRight_2 hCoeffBound i
      rw [abs_mul, Nat.abs_cast]
      have housePhase : (a : ℤ) * ((2 ^ e * (e + 1) * H : ℕ) : ℤ) ≤ (corollariesInProof_96 e H : ℤ) := by
        have hn : a * (2 ^ e * (e + 1) * H) ≤ corollariesInProof_96 e H := by
          rw [hQ]
          calc a * (2 ^ e * (e + 1) * H) ≤ H * (2 ^ e * (e + 1) * H) := Nat.mul_le_mul_right _ haHImpl
            _ = 2 ^ e * (e + 1) * H * H * 1 := by ring
            _ ≤ 2 ^ e * (e + 1) * H * H * H := Nat.mul_le_mul_left _ expInProof_149
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left hCastSuccIdentity_2 (by positivity)).trans housePhase
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]

end Corollaries
