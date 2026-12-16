module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition5
public import P.SerreUniformityBounds.TorsionPointValuations.HuCastNeZero
public import P.SerreUniformityBounds.TorsionPointValuations.PowDvdPolynomial
public import P.SerreUniformityBounds.TorsionPointValuations.ValueEqZero
public import P.SerreUniformityBounds.TorsionPointValuations.AddOrderOfEqXRep

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma valuationLeOne_3 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℕ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma valuationLeOne_7 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma oneLeValuation_14 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x y : K} (hy : w.valuation K y ≤ 1)
    (h : w.valuation K (x * y) = 1) : 1 ≤ w.valuation K x := by
  rw [map_mul] at h
  calc (1 : _) = w.valuation K x * w.valuation K y := h.symm
    _ ≤ w.valuation K x * 1 := mul_le_mul' le_rfl hy
    _ = _ := mul_one _

private lemma valuationLeOne_83 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x c d : K} (hc : w.valuation K c ≤ 1)
    (hd : w.valuation K d ≤ 1) (h : x ^ 2 = c + d * x) : w.valuation K x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h3 : w.valuation K (d * x) ≤ w.valuation K x := by
    rw [map_mul]
    calc w.valuation K d * w.valuation K x ≤ 1 * w.valuation K x := mul_le_mul' hd le_rfl
      _ = _ := one_mul _
  have hsq : w.valuation K x * w.valuation K x ≤ w.valuation K x * 1 := by
    rw [← map_mul, ← pow_two, h, mul_one]
    exact (Valuation.map_add _ _ _).trans (max_le (hc.trans hlt.le) h3)
  have hx0 : (0 : _) < w.valuation K x := lt_trans zero_lt_one hlt
  exact absurd (le_of_mul_le_mul_left hsq hx0) (not_le.mpr hlt)

private lemma valuationLeOne_19 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) {e : ℕ} (he : 0 < e)
    (hvalImpl : ∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) {x : L}
    (h : w'.valuation L' (algebraMap L L' x) ≤ 1) : w.valuation L x ≤ 1 := by
  rw [hvalImpl] at h
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.mpr (one_lt_pow₀ hlt he.ne'))

private lemma valuationLeOne_70 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {θ : K} (hθ : w.valuation K θ ≤ 1) (c d : ℤ) :
    w.valuation K ((c : K) + d * θ) ≤ 1 := by
  refine (Valuation.map_add _ _ _).trans (max_le (valuationLeOne_7 w c) ?_)
  rw [map_mul]
  exact mul_le_one' (valuationLeOne_7 w d) hθ

private lemma polynomialEqHahnSeries {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma powerSeries_55 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {j₀ : ℤ} {u : L}
    {φ : L⟦X⟧} (h : PowerSeriesCoeffCondition (j₀ : L) u φ) : PowerSeriesCoeffCondition (j₀ : L') (f u) (PowerSeries.map f φ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hd : ∀ χ : L⟦X⟧, PowerSeries.map f (PowerSeries.derivative (R := L) χ) =
      PowerSeries.derivative (R := L') (PowerSeries.map f χ) := by
    intro χ
    ext n
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  refine ⟨?_, by rw [coeff_map, h1], ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  rintro x y rfl rfl
  have := congrArg (PowerSeries.map f) (h2 _ _ rfl rfl)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hd, PowerSeries.map_X,
    map_intCast] at this
  rw [show (C (j₀ : L') : L'⟦X⟧) = (j₀ : L'⟦X⟧) from map_intCast C j₀]
  exact this

private lemma inlInr_141 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {p : ℕ}
    {j₀ : ℤ} {u : L} (h : CorollariesCondition_14 p j₀ u) : CorollariesCondition_14 p j₀ (f u) := by
  obtain ⟨a, b, θ, h | h⟩ := h
  · refine ⟨a, b, f θ, Or.inl ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2
  · refine ⟨a, b, f θ, Or.inr ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2

theorem hmultHcase : CorollariesCondition_288 := by
  intro setInProof_2 hmult_6 hmult_5 hmult_4 onePointZMod_41 algebraMapInProof_155 hmult_8 hAI L _ _ w p j₀ u φ hp h5 valuationInProof_87 hmult lmulCharpoly_4
  obtain ⟨a, b, θ, hcaseImpl⟩ := id hmult
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hcaseImpl with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hValuationEqValuationLeOne_2 : w.valuation L 6 ≤ 1 := by exact_mod_cast valuationLeOne_3 w 6
  have hValuationEqOne_2 : w.valuation L 6 = 1 :=
    le_antisymm hValuationEqValuationLeOne_2 (oneLeValuation_14 w (valuationLeOne_3 w p) valuationInProof_87)
  have hvp : w.valuation L (p : L) = 1 :=
    le_antisymm (valuationLeOne_3 w p)
      (oneLeValuation_14 w hValuationEqValuationLeOne_2 (by rwa [mul_comm] at valuationInProof_87))
  have hm1 : w.valuation L (-1) ≤ 1 := by simp
  have algebraMapInProof_168 : w.valuation L θ ≤ 1 := by
    rcases hcaseImpl with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩
    · exact valuationLeOne_83 w (d := 0) hm1 (by simp) (by linear_combination hθ)
    · exact valuationLeOne_83 w hm1 hm1 (by linear_combination hθ)
  have hu1 : w.valuation L u = 1 := by
    rcases hcaseImpl with ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩
    · have hzzImpl : ((a : L) + b * θ) * ((a : L) - b * θ) = p := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have hkeyImpl : (p : L) ^ 2 * (u * ((a : L) - b * θ) ^ 4 - p ^ 2) = 0 := by
        linear_combination ((a : L) - b * θ) ^ 4 * hu + ((((a : L) + b * θ) ^ 3 *
          ((a : L) - b * θ) ^ 3) + (((a : L) + b * θ) ^ 2 * ((a : L) - b * θ) ^ 2) * p +
          (((a : L) + b * θ) * ((a : L) - b * θ)) * p ^ 2 + (p : L) ^ 3) * hzzImpl
      have hCoeffEqLeOfMulLeMulRight : u * (((a : L) - b * θ) ^ 4 / p ^ 2) = 1 := by
        rcases mul_eq_zero.mp hkeyImpl with h | h
        · exact absurd h (pow_ne_zero 2 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b * θ) ≤ 1 := by
        have := valuationLeOne_70 w algebraMapInProof_168 a (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have hupImpl : w.valuation L (u * p ^ 2) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (valuationLeOne_70 w algebraMapInProof_168 a b) 4
      refine le_antisymm ?_ (oneLeValuation_14 w ?_ (by rw [hCoeffEqLeOfMulLeMulRight, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at hupImpl
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 4
    · have hzzImpl : ((a : L) + b * θ) * ((a : L) - b - b * θ) = p := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have hkeyImpl : (p : L) ^ 3 * (u * ((a : L) - b - b * θ) ^ 6 - p ^ 3) = 0 := by
        linear_combination ((a : L) - b - b * θ) ^ 6 * hu + ((((a : L) + b * θ) *
          ((a : L) - b - b * θ)) ^ 5 + (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 4 * p +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 3 * p ^ 2 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 2 * p ^ 3 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) * p ^ 4 + (p : L) ^ 5) * hzzImpl
      have hCoeffEqLeOfMulLeMulRight : u * (((a : L) - b - b * θ) ^ 6 / p ^ 3) = 1 := by
        rcases mul_eq_zero.mp hkeyImpl with h | h
        · exact absurd h (pow_ne_zero 3 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b - b * θ) ≤ 1 := by
        have := valuationLeOne_70 w algebraMapInProof_168 (a - b) (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have hupImpl : w.valuation L (u * p ^ 3) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (valuationLeOne_70 w algebraMapInProof_168 a b) 6
      refine le_antisymm ?_ (oneLeValuation_14 w ?_ (by rw [hCoeffEqLeOfMulLeMulRight, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at hupImpl
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 6
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have hValuePos_26 : θ ≠ 0 := by
    rintro rfl
    rcases hcaseImpl with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩ <;> norm_num at hθ
  obtain ⟨L', _, _, _, w', e, -, -, s, he0, hvalImpl, -, -, hs, hspImpl⟩ :=
    hmult_5 L (weierstrassCurve_2 j₀ (0 : L)) w j₀ p (valueNeZero_177 hj) hp hj
      (fun h => valueNeZero_331 h) (fun h => valueNeZero_241 h) hValuationEqOne_2
      (by rw [jInvIdentity_3 hj]; exact valuationLeOne_7 w j₀)
      (by rw [jInvIdentity_3 hj, sub_self, map_zero]; exact zero_lt_one)
  set f := algebraMap L L' with hf
  have hValuationIdentity_82 : w'.valuation L' (6 * p : L') = 1 := by
    have h := hvalImpl (6 * p)
    rwa [valuationInProof_87, one_pow, map_mul, map_ofNat, map_natCast] at h
  have hValuationIdentity_122 : w'.valuation L' 6 = 1 := by
    have h := hvalImpl 6
    rwa [hValuationEqOne_2, one_pow, map_ofNat] at h
  have hPowIdentity_269 : (j₀ = 1728 ∧ f θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ f θ ^ 2 + f θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := by
    rcases hcaseImpl with ⟨h1, hθ, hab, -⟩ | ⟨h1, hθ, hab, -⟩
    · exact Or.inl ⟨h1, by simpa using congrArg f hθ, hab⟩
    · exact Or.inr ⟨h1, by simpa using congrArg f hθ, hab⟩
  have hMapNeZeroDistinct_12 : f θ ≠ 0 := (map_ne_zero f).mpr hValuePos_26
  have hValueNonneg_2 : (if j₀ = 1728 then f θ else f θ ^ 2) ≠ 0 := by
    split_ifs
    · exact hMapNeZeroDistinct_12
    · exact pow_ne_zero 2 hMapNeZeroDistinct_12
  obtain ⟨e₀, he₀⟩ := hmult_6 L' (weierstrassCurve_2 j₀ (0 : L'))
    { u := Units.mk0 _ hValueNonneg_2, r := 0, s := 0, t := 0 }
  have smoothCurve_4 := variableChangeVariableChangeDef (K := L') hj (Units.mk0 _ hValueNonneg_2)
    (fun h => by
      rcases hPowIdentity_269 with ⟨-, hθ, -⟩ | ⟨h', -, -⟩
      · simp only [Units.val_mk0, h, ↓reduceIte]
        linear_combination (f θ ^ 2 - 1) * hθ
      · omega)
    (fun h => by
      rcases hPowIdentity_269 with ⟨h', -, -⟩ | ⟨-, hθ, -⟩
      · omega
      · simp only [Units.val_mk0, show j₀ ≠ 1728 by omega, ↓reduceIte]
        linear_combination
          (f θ ^ 10 - f θ ^ 9 + f θ ^ 7 - f θ ^ 6 + f θ ^ 4 - f θ ^ 3 + f θ - 1) * hθ)
  generalize hW' : ({ u := Units.mk0 _ hValueNonneg_2, r := 0, s := 0, t := 0 } : VariableChange L') •
    weierstrassCurve_2 j₀ (0 : L') = W' at e₀ he₀
  obtain rfl : W' = weierstrassCurve_2 j₀ (0 : L') := hW'.symm.trans smoothCurve_4
  have hbEq_2 : ∀ P, P ≠ 0 → (e₀ P).xRep 0 = corollariesInProof_9 j₀ (f θ) (P.xRep 0) := by
    intro P hP
    rw [he₀ P hP]
    simp only [Units.val_mk0, corollariesInProof_9, add_zero]
    rcases hPowIdentity_269 with ⟨h', hθ, -⟩ | ⟨h', hθ, -⟩
    · simp only [h', ↓reduceIte]
      linear_combination (P.xRep 0) * hθ
    · simp only [show j₀ ≠ 1728 by omega, ↓reduceIte]
      linear_combination (f θ ^ 2 - f θ) * (P.xRep 0) * hθ
  obtain ⟨P, hPs, hP0⟩ := Finset.exists_mem_ne (s := s) (by rw [hs]; nlinarith [hp.two_le])
    (0 : (weierstrassCurve_2 j₀ (0 : L')).toAffine.Point)
  obtain ⟨a', b', l, Q, hprime, hAlgebraMapNeZero, hlpImpl, hSubfieldIdentity_12, hQx⟩ :=
    addOrderOfEqXRep hp h5 hPowIdentity_269 e₀ hbEq_2 (valueEqZero_776 hj) P hP0 (hspImpl P hPs)
  have hpQ : p • Q = 0 := by rw [← hSubfieldIdentity_12]; exact addOrderOf_nsmul_eq_zero Q
  have hAevalEqHmono : ∀ i : ℕ, 0 < i → i < p → w'.valuation L' ((i • Q).xRep 0) ≤ 1 := by
    intro i hi hip
    have hNeInProof : i • Q ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [hSubfieldIdentity_12] at this
      exact absurd (Nat.le_of_dvd hi this) (by omega)
    have hpi : p • (i • Q) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpQ, smul_zero]
    exact (hmult_4 L' w' j₀ p s hj hp h5 hValuationIdentity_82 hs hspImpl (i • Q) (i • Q) hpi hpi hNeInProof).1
  obtain ⟨T, x, hValuationIdentityEqNegNeg, hx⟩ := onePointZMod_41 L' j₀ p Q hj hp h5 hSubfieldIdentity_12
  have isIntegralInProof_186 : ∀ k : ℕ, 0 < k → k < p → ∀ n, w'.valuation L' (coeff n (x k)) ≤ 1 :=
    fun k hk hkp => (hx k hk hkp).2.2 inferInstance w' hValuationIdentity_82 hAevalEqHmono
  have hIcoEqLeRfl : 1 < p := hp.one_lt
  obtain ⟨u', φ', hmult', mapNegY_2, hcong⟩ := algebraMapInProof_155 L' p j₀ a' b' l (f θ) T (x 1) (x l) hp h5 hprime
    hValuationIdentityEqNegNeg (by simpa using (hx 1 one_pos hIcoEqLeRfl).1) (hx l hAlgebraMapNeZero hlpImpl).1
    (by rw [(hx l hAlgebraMapNeZero hlpImpl).2.1, (hx 1 one_pos hIcoEqLeRfl).2.1, one_smul]; exact hQx)
  obtain ⟨G, hG, hSubringIdentity_3⟩ := hmult_8 L' w' j₀ p T hj hp hValuationIdentity_122
    (fun k hk hkp => ⟨x k, (hx k hk hkp).1, isIntegralInProof_186 k hk hkp⟩)
  obtain ⟨U, hU, hU0Impl, hPowerSeries_24⟩ := jInvEqHahnSeries (K := L') hj
  have hValuationIdentity_93 : w'.valuation L' 2 = 1 := by
    refine le_antisymm (by exact_mod_cast valuationLeOne_3 w' 2)
      (oneLeValuation_14 w' (y := 3) (by exact_mod_cast valuationLeOne_3 w' 3) ?_)
    norm_num [hValuationIdentity_122]
  have hValuationIdentity_88 : w'.valuation L' 1728 = 1 := by
    rw [show (1728 : L') = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, hValuationIdentity_122, hValuationIdentity_93]
    norm_num
  have hSizeNonneg : w'.valuation L' (constantCoeff U) = 1 := by
    rw [hU0Impl]
    split_ifs
    · exact hValuationIdentity_88
    · rw [Valuation.map_neg]; exact hValuationIdentity_88
  have hValuationEqBy_43 : ∀ n, w'.valuation L' (coeff n φ') ≤ 1 := by
    refine valuationLeOne_51 w' (k := if j₀ = 1728 then 2 else 3)
      (by split_ifs <;> norm_num) rfl
      (fun n => ?_) hSizeNonneg (G := G - (j₀ : L'⟦X⟧)) (fun n => ?_) (fun μ => ?_)
    · obtain ⟨z, hz⟩ := hPowerSeries_24 n
      rw [hz]
      exact valuationLeOne_7 w' z
    · rw [map_sub, ← map_intCast (C (R := L')) j₀, coeff_C]
      refine (Valuation.map_sub _ _ _).trans (max_le (hSubringIdentity_3 n) ?_)
      split_ifs
      · exact valuationLeOne_7 w' j₀
      · rw [map_zero]; exact zero_le
    · obtain ⟨g, hg⟩ := hcong μ
      rw [hG, hU] at hg
      have key : G - (j₀ : L'⟦X⟧) - Polynomial.aeval (X ^ (if j₀ = 1728 then 2 else 3) * U)
          (trunc μ φ') = (X ^ (if j₀ = 1728 then 2 else 3) * U) ^ μ * g := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_sub, map_sub, map_intCast, map_mul, map_pow, ← hg, polynomialEqHahnSeries]
      rw [key, mul_pow, ← pow_mul, mul_assoc]
      exact dvd_mul_right _ _
  have hMapNeZeroDistinct_3 : f u ≠ 0 := (map_ne_zero f).mpr hu0
  have hPowerSeriesIdentity_25 : PowerSeriesCoeffCondition (j₀ : L') (f u) (PowerSeries.map f φ) := powerSeries_55 f lmulCharpoly_4
  have huniq : ∀ (v : L') (χ₁ χ₂ : L'⟦X⟧), v ≠ 0 → PowerSeriesCoeffCondition (j₀ : L') v χ₁ →
      PowerSeriesCoeffCondition (j₀ : L') v χ₂ → χ₁ = χ₂ := by
    obtain ⟨P, -, hP⟩ := setInProof_2 j₀ hj
    intro v χ₁ χ₂ hvImpl h₁ h₂
    ext n
    rw [(hP L' v χ₁ hvImpl).1 h₁ n, (hP L' v χ₂ hvImpl).1 h₂ n]
  have hdesc : ∀ n, w'.valuation L' (coeff n (PowerSeries.map f φ)) ≤ 1 →
      w.valuation L (coeff n φ) ≤ 1 := by
    intro n h
    rw [coeff_map] at h
    exact valuationLeOne_19 w w' he0 hvalImpl h
  rcases huCastNeZero L' p j₀ (f u) u' hp (inlInr_141 f hmult) hmult' with h | h
  · subst h
    intro n
    apply hdesc
    rw [huniq _ _ _ hMapNeZeroDistinct_3 hPowerSeriesIdentity_25 mapNegY_2]
    exact hValuationEqBy_43 n
  · have hCoeffEqHu : u' ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hc0 : constantCoeff φ' = 0 := mapNegY_2.1
    have hunit : IsUnit (coeff 1 φ') := by rw [mapNegY_2.2.1]; exact hCoeffEqHu.isUnit
    have hψ : PowerSeries.subst φ' (φ'.substInvOfIsUnit hunit) = X :=
      PowerSeries.subst_substInvOfIsUnit_left φ' hc0 hunit
    have hDerivIdentity_3 := hAI L' j₀ u' φ' _ hj hCoeffEqHu mapNegY_2 (constantCoeff_substInvOfIsUnit _ _) hψ
    rw [inv_eq_of_mul_eq_one_right h] at hDerivIdentity_3
    intro n
    apply hdesc
    rw [huniq _ _ _ hMapNeZeroDistinct_3 hPowerSeriesIdentity_25 hDerivIdentity_3]
    have hValuationIdentity_18 : w'.valuation L' u' = 1 := by
      rw [← inv_eq_of_mul_eq_one_left h, map_inv₀, hvalImpl, hu1, one_pow, inv_one]
    refine valuationLeOne_51 w' one_pos (S := φ')
      (U := PowerSeries.mk fun n => coeff (n + 1) φ') ?_ (fun n => ?_) ?_ (G := X) (fun n => ?_)
      (fun μ => ?_) n
    · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const φ']
      rw [hc0, map_zero, add_zero, pow_one]
    · rw [coeff_mk]
      exact hValuationEqBy_43 (n + 1)
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, mapNegY_2.2.1, hValuationIdentity_18]
    · rw [coeff_X]
      split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
    · rw [one_mul]
      exact powDvdPolynomial hc0 hψ μ

end Corollaries
