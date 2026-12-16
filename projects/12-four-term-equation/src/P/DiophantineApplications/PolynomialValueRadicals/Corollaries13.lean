module
public import P.DiophantineApplications.PolynomialValueRadicals.CoeffLePow
public import P.DiophantineApplications.PolynomialValueRadicals.HdHb
public import P.DiophantineApplications.PolynomialValueRadicals.HcritAlgebraMap

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma castRingHomEqNatDegree {P : ℚ[X]} {e H : ℕ} (h : NatDegreeCoeffCondition_2 P e H) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H : ℤ) := by
  have hl : P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, hZcLeLog_2⟩ := h.2 i
    have hDegreeOfNeZero : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast hDegreeOfNeZero.trans hZcLeLog_2.symm
    rw [this]
    exact hz

def corollariesInProof_115 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem unfoldLeAddLeftLe {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    corollariesInProof_115 e H ≤ corollariesInProof_115 e' H' := by
  unfold corollariesInProof_115
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem primrecInProof_22 : Primrec₂ corollariesInProof_115 := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have haddImpl := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have hPrimrecIdentity_3 : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (haddImpl.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp hPrimrecIdentity_3 (hpowImpl.comp (haddImpl.comp hPrimrecIdentity_3 (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (hpowImpl.comp (Primrec.const 2) hee) (haddImpl.comp hee (Primrec.const 1))
  exact haddImpl.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem polynomialEqDerivative {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (hcrit : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : NatDegreeCoeffCondition_2 p e H)
    (hgs : NatDegreeCoeffCondition_2 g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      NatDegreeCoeffCondition_2 (Polynomial.C (κ : ℚ) * g) e (corollariesInProof_115 e H) ∧
      NatDegreeCoeffCondition_2 G (e * e) (corollariesInProof_115 e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := hcritAlgebraMap p g hp1 hg hcrit
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := castRingHomEqNatDegree (hgs.comp hps)
  obtain ⟨d, hd, -, isIntegralInProof_187⟩ := castRingHomEqNatDegree hps.derivPowerSeries
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have hContentIdentity : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have hValueNonneg_22 : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr hd0Impl)
  have flatVleft_3 : (κ : ℚ) ≠ 0 := by exact_mod_cast hValueNonneg_22.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← hContentIdentity]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have hGeq : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have hGEqMul : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [hGeq, hG₀]
    ring
  have hLogFactorial : κ ≤ e * H := by
    have hNeInProof : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hd0Impl
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) hNeInProof
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact isIntegralInProof_187 _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, hValueNonneg_22, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, hGeq]
  · rw [hGEqMul]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit flatVleft_3)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [hGEqMul]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [hGEqMul]
    exact dvd_mul_left _ _
  · have hC := hgs.polynomialNatAbs (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold corollariesInProof_115
    exact (Nat.mul_le_mul_right H hLogFactorial).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) rEqZero).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (coeffLePow_2 rEqZero (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold corollariesInProof_115
    exact_mod_cast Nat.le_add_left _ _

end Corollaries
