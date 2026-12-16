module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.DiophantineApplications.SuperellipticHeights.AevalEqIntermediateField

@[expose] public section

namespace Corollaries.NumberFieldPolynomialCondition_8

open NumberField IsDedekindDomain Module Polynomial AbcStatement

section Helpers

theorem logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem valuationLeOne_4 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : IsIntegral ℤ z) : v.valuation L z ≤ 1 :=
  v.valuation_le_one (⟨z, hz⟩ : 𝓞 L)

theorem isIntegralInProof_4 {L : Type} [Field L] [NumberField L] {p : L[X]} (hm : p.Monic)
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e : L} (he : p.eval e = 0) : IsIntegral ℤ e := by
  have hl : p ∈ lifts (algebraMap (𝓞 L) L) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have : IsIntegral (𝓞 L) e := ⟨g, hgm, by rw [← eval_map, hg, he]⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) e this

theorem isIntegralEval {L : Type} [Field L] {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {z : L} (hz : IsIntegral ℤ z) : IsIntegral ℤ (p.eval z) := by
  rw [eval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => (hp i).mul (hz.pow i)

theorem valuationCondition_22 {K : Type} [Field K] [NumberField K]
    {S T : Finset (HeightOneSpectrum (𝓞 K))} {x : K} (h : ValuationCondition_5 S x) (hST : S ⊆ T) :
    ValuationCondition_5 T x :=
  fun v hvImpl => h v fun h' => hvImpl (hST h')

theorem bEqOne {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  by_contra hNeInProof
  have hlt : a < 1 := lt_of_le_of_ne ha hNeInProof
  have : a * b < 1 := by
    calc a * b ≤ a * 1 := by gcongr
      _ = a := mul_one a
      _ < 1 := hlt
  exact absurd h this.ne

theorem valuationLeOne_10 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {t : L}
    (ht : v.valuation L t ≤ 1) : v.valuation L (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' ht i)

end Helpers


section Taylor

variable {L : Type} [Field L] [NumberField L]

theorem valuationIdentity_45 (v : HeightOneSpectrum (𝓞 L)) {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x : L} (he : IsIntegral ℤ e) (hr : p.eval e = 0)
    (hd : v.valuation L (p.derivative.eval e) = 1)
    (hlt : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p with hq
  set R := divX (divX q)
  set t := x - e
  have hq1Impl : divX q = R * X + C (q.coeff 1) := by
    rw [← divX_mul_X_add (divX q), coeff_divX]
  have hqe : q = (R * X + C (q.coeff 1)) * X + C (q.coeff 0) := by
    rw [← hq1Impl, divX_mul_X_add]
  have hnatImpl : ∀ m : ℕ, IsIntegral ℤ (m : L) := fun m => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (m : ℤ))
  have hcoeff : ∀ n, IsIntegral ℤ (q.coeff n) := fun n => by
    rw [hq, taylor_coeff]
    refine isIntegralEval (fun i => ?_) he
    rw [hasseDeriv_coeff]
    exact (hnatImpl _).mul (hp _)
  have hR : ∀ n, v.valuation L (R.coeff n) ≤ 1 := fun n => by
    simp only [R, coeff_divX]
    exact valuationLeOne_4 v (hcoeff _)
  have hx : p.eval x = (R.eval t * t + p.derivative.eval e) * t := by
    have h1 : q.eval t = p.eval x := by rw [hq, taylor_eval, sub_add_cancel]
    have h2 : q.eval t = (R.eval t * t + q.coeff 1) * t + q.coeff 0 := by
      conv_lhs => rw [hqe]
      simp
    rw [← h1, h2, hq, taylor_coeff_zero, taylor_coeff_one, hr, add_zero]
  have hValuationEqBy : v.valuation L (R.eval t * t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    calc v.valuation L (R.eval t) * v.valuation L t ≤ 1 * v.valuation L t := by
          gcongr
          exact valuationLeOne_10 v hR hlt.le
      _ < 1 := by rw [one_mul]; exact hlt
  rw [hx, map_mul, Valuation.map_add_eq_of_lt_right _ hValuationEqBy, hd, one_mul]

end Taylor

section Tower

theorem logLePow_96 (hD : NumberFieldIntermediateField_2) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (ρ : L) (hgen : IntermediateField.adjoin K ({ρ} : Set L) = ⊤)
    {D k : ℕ} (hK : finrank ℚ K ≤ D) (hm : finrank K L ≤ k) {α Q : ℝ} (hQ : 1 ≤ Q)
    (hdisc : Real.log |(discr K : ℝ)| ≤ α * Q) (hρ : ht ρ ≤ Q) :
    Real.log |(discr L : ℝ)| ≤ (k * α + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)) * Q := by
  have h := hD K L ρ hgen
  have hK' : (finrank ℚ K : ℝ) ≤ D := by exact_mod_cast hK
  have hm' : (finrank K L : ℝ) ≤ k := by exact_mod_cast hm
  have h0 := logNonneg K
  have kInProof : 0 ≤ ht ρ := valueNonneg_2 ρ
  have h1 : (finrank K L : ℝ) * Real.log |(discr K : ℝ)| ≤ k * (α * Q) :=
    mul_le_mul hm' hdisc h0 (Nat.cast_nonneg k)
  have h2 : 2 * (finrank ℚ K : ℝ) * (finrank K L : ℝ) ^ 2 *
      ((finrank ℚ K * finrank K L + 1) * ht ρ + 1) ≤
      2 * (D : ℝ) * (k : ℝ) ^ 2 * ((D * k + 1) * Q + Q) := by
    gcongr
  nlinarith

noncomputable def towerConstImpl (D k : ℕ) : ℝ :=
  let α₁ : ℝ := k * 1 + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)
  let α₂ : ℝ := k * α₁ + 2 * (D * k : ℕ) * (k : ℝ) ^ 2 * ((D * k : ℕ) * k + 2)
  k * α₂ + 2 * (D * k * k : ℕ) * (k : ℝ) ^ 2 * ((D * k * k : ℕ) * k + 2)

end Tower

section Tower

theorem algebraMapEqFinrank_6 (hD : NumberFieldIntermediateField_2) {F : Type} [Field F] [NumberField F] {f : F[X]}
    (hfm : f.Monic) (hk : 3 ≤ f.natDegree) {Q : ℝ} (hQ : 1 ≤ Q)
    (hDF : Real.log |(discr F : ℝ)| ≤ Q) (hH : rangeNatDegree_4 f + Real.log 2 ≤ Q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e₁ e₂ e₃ : L) (g : L[X]),
      f.map (algebraMap F L) = (X - C e₁) * ((X - C e₂) * ((X - C e₃) * g)) ∧
      finrank ℚ L ≤ finrank ℚ F * f.natDegree * f.natDegree * f.natDegree ∧
      Real.log |(discr L : ℝ)| ≤ towerConstImpl (finrank ℚ F) f.natDegree * Q := by
  set k := f.natDegree with hLogHeight_12
  set d := finrank ℚ F
  obtain ⟨L₁, _, _, _, e₁, he₁, hGenusEqCardLe, hNatDegreeIdentity_5⟩ := aevalEqIntermediateField (f := f) (by omega)
  set f₁ := f.map (algebraMap F L₁) with coversInProof
  have hr₁ : IsRoot f₁ e₁ := by
    rw [IsRoot, coversInProof, eval_map, ← aeval_def]; exact he₁
  set g₁ := f₁ /ₘ (X - C e₁)
  have hf₁ : f₁ = (X - C e₁) * g₁ := (mul_divByMonic_eq_iff_isRoot.2 hr₁).symm
  have hg₁ : g₁.natDegree = k - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₁), coversInProof, natDegree_map, natDegree_X_sub_C]
  obtain ⟨L₂, _, _, _, e₂, he₂, hInvNeZero, hTotalDegreeIdentity_2⟩ := aevalEqIntermediateField (f := g₁) (by omega)
  let _ : Algebra F L₂ := ((algebraMap L₁ L₂).comp (algebraMap F L₁)).toAlgebra
  set f₂ := g₁.map (algebraMap L₁ L₂) with algebraMapInProof_193
  have hr₂ : IsRoot f₂ e₂ := by
    rw [IsRoot, algebraMapInProof_193, eval_map, ← aeval_def]; exact he₂
  set g₂ := f₂ /ₘ (X - C e₂)
  have hf₂ : f₂ = (X - C e₂) * g₂ := (mul_divByMonic_eq_iff_isRoot.2 hr₂).symm
  have hg₂ : g₂.natDegree = k - 2 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₂), algebraMapInProof_193, natDegree_map, natDegree_X_sub_C, hg₁]
    omega
  obtain ⟨L₃, _, _, _, e₃, hOneBound_34, hHcpos_3, hEqnIdentityIdentity⟩ := aevalEqIntermediateField (f := g₂) (by omega)
  let _ : Algebra F L₃ := ((algebraMap L₂ L₃).comp (algebraMap F L₂)).toAlgebra
  set f₃ := g₂.map (algebraMap L₂ L₃) with algebraMapInProof_199
  have hr₃ : IsRoot f₃ e₃ := by
    rw [IsRoot, algebraMapInProof_199, eval_map, ← aeval_def]; exact hOneBound_34
  set g₃ := f₃ /ₘ (X - C e₃)
  have hf₃ : f₃ = (X - C e₃) * g₃ := (mul_divByMonic_eq_iff_isRoot.2 hr₃).symm
  have hF₂ : f.map (algebraMap F L₂) = (X - C (algebraMap L₁ L₂ e₁)) * ((X - C e₂) * g₂) := by
    have : f.map (algebraMap F L₂) = f₁.map (algebraMap L₁ L₂) := by
      rw [coversInProof, map_map]; rfl
    rw [this, hf₁, Polynomial.map_mul, ← algebraMapInProof_193, hf₂]
    simp
  have arithmeticCondition_168 : f.map (algebraMap F L₃) = (X - C (algebraMap L₂ L₃ (algebraMap L₁ L₂ e₁))) *
      ((X - C (algebraMap L₂ L₃ e₂)) * ((X - C e₃) * g₃)) := by
    have : f.map (algebraMap F L₃) = (f.map (algebraMap F L₂)).map (algebraMap L₂ L₃) := by
      rw [map_map]; rfl
    rw [this, hF₂, Polynomial.map_mul, Polynomial.map_mul, ← algebraMapInProof_199, hf₃]
    simp
  have hAevalIdentity_205 : aeval e₂ f = 0 := by
    rw [aeval_def, ← eval_map, hF₂]
    simp
  have hAevalIdentity_185 : aeval e₃ f = 0 := by
    rw [aeval_def, ← eval_map, arithmeticCondition_168]
    simp
  have hd₁ : finrank ℚ L₁ ≤ d * k := by
    rw [← Module.finrank_mul_finrank ℚ F L₁]
    exact Nat.mul_le_mul_left _ hNatDegreeIdentity_5
  have hd₂ : finrank ℚ L₂ ≤ d * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L₂]
    exact Nat.mul_le_mul hd₁ (hTotalDegreeIdentity_2.trans (by omega))
  have hd₃ : finrank ℚ L₃ ≤ d * k * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₂ L₃]
    exact Nat.mul_le_mul hd₂ (hEqnIdentityIdentity.trans (by omega))
  have hΔ₁ := logLePow_96 hD e₁ hGenusEqCardLe (D := d) (k := k) le_rfl hNatDegreeIdentity_5 hQ (α := 1)
    (by rw [one_mul]; exact hDF) ((logBound_60 hfm he₁).trans hH)
  have hValueNeZero_20 := logLePow_96 hD e₂ hInvNeZero (D := d * k) (k := k) hd₁ (hTotalDegreeIdentity_2.trans (by omega)) hQ
    hΔ₁ ((logBound_60 hfm hAevalIdentity_205).trans hH)
  have hMulIdentity_178 := logLePow_96 hD e₃ hHcpos_3 (D := d * k * k) (k := k) hd₂ (hEqnIdentityIdentity.trans (by omega)) hQ
    hValueNeZero_20 ((logBound_60 hfm hAevalIdentity_185).trans hH)
  exact ⟨L₃, inferInstance, inferInstance, inferInstance, _, _, _, g₃, arithmeticCondition_168, hd₃, hMulIdentity_178⟩

end Tower

section Power

variable {L : Type} [Field L] [NumberField L]

theorem valuationCondition_24 {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {T : Finset (HeightOneSpectrum (𝓞 L))} {e₁ e₂ e₃ x y : L} (h₁ : IsIntegral ℤ e₁)
    (h₂ : IsIntegral ℤ e₂) (h₃ : IsIntegral ℤ e₃) (hr₁ : p.eval e₁ = 0) (hr₂ : p.eval e₂ = 0)
    (hr₃ : p.eval e₃ = 0) (hx : ValuationCondition_5 T x)
    (hδ : ∀ v ∉ T, v.valuation L (p.derivative.eval e₁ * p.derivative.eval e₂ *
      p.derivative.eval e₃ * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))) = 1)
    (hy : y ^ 2 = p.eval x) (hy0 : p.eval x ≠ 0) :
    ValuationCondition_10 T 2 ((x - e₁) * (x - e₂) * (x - e₃)) := by
  intro v hvImpl
  set V := v.valuation L
  have hI : ∀ {z : L}, IsIntegral ℤ z → V z ≤ 1 := fun hz => valuationLeOne_4 v hz
  have hd : ∀ {e : L}, IsIntegral ℤ e → IsIntegral ℤ (p.derivative.eval e) := fun he =>
    isIntegralEval (fun i => by
      rw [coeff_derivative]
      exact (hp _).mul (by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := ((i : ℤ) + 1))))
      he
  have hOneLeMul_7 := hδ v hvImpl
  have hA := hI ((h₁.sub h₂).mul (h₁.sub h₃) |>.mul (h₂.sub h₃))
  have hd₃ := hI (hd h₃)
  have hd₂ := hI (hd h₂)
  have hd₁ := hI (hd h₁)
  rw [map_mul, map_mul, map_mul] at hOneLeMul_7
  have hDerivativeIdentity_30 : V (p.derivative.eval e₁) * V (p.derivative.eval e₂) * V (p.derivative.eval e₃) = 1 :=
    bEqOne (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) hA hOneLeMul_7
  have powMemMem : V ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) = 1 := by
    rw [mul_comm] at hOneLeMul_7
    exact bEqOne hA (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) hOneLeMul_7
  have u₁₂ := bEqOne (mul_le_one' hd₁ hd₂) hd₃ hDerivativeIdentity_30
  have u₃ : V (p.derivative.eval e₃) = 1 := by
    rw [mul_comm] at hDerivativeIdentity_30; exact bEqOne hd₃ (mul_le_one' hd₁ hd₂) hDerivativeIdentity_30
  have u₁ := bEqOne hd₁ hd₂ u₁₂
  have lamSubmodule : V (p.derivative.eval e₂) = 1 := by
    rw [mul_comm] at u₁₂; exact bEqOne hd₂ hd₁ u₁₂
  rw [map_mul, map_mul] at powMemMem
  have h12 := hI (h₁.sub h₂)
  have h13 := hI (h₁.sub h₃)
  have h23 := hI (h₂.sub h₃)
  have hMulLeOneIdentity := bEqOne (mul_le_one' h12 h13) h23 powMemMem
  have v₂₃ : V (e₂ - e₃) = 1 := by
    rw [mul_comm] at powMemMem; exact bEqOne h23 (mul_le_one' h12 h13) powMemMem
  have v₁₂ := bEqOne h12 h13 hMulLeOneIdentity
  have v₁₃ : V (e₁ - e₃) = 1 := by
    rw [mul_comm] at hMulLeOneIdentity; exact bEqOne h13 h12 hMulLeOneIdentity
  have hxv : V x ≤ 1 := hx v hvImpl
  have hle : ∀ {e : L}, IsIntegral ℤ e → V (x - e) ≤ 1 := fun he =>
    (Valuation.map_sub _ _ _).trans (max_le hxv (hI he))
  have other : ∀ a b : L, V (a - b) = 1 → V (x - a) < 1 → V (x - b) = 1 := fun a b hab hxa => by
    rw [show x - b = (x - a) + (a - b) by ring, Valuation.map_add_eq_of_lt_right _ (hab ▸ hxa), hab]
  have hy2 : V (y ^ 2) = V (p.eval x) := by rw [hy]
  have hNeInProof : ∀ {e : L}, p.eval e = 0 → V (x - e) ≠ 0 := fun he h0 => by
    rw [map_eq_zero, sub_eq_zero] at h0
    exact hy0 (h0 ▸ he)
  have hSubtypeDistinct_2 : y ≠ 0 := by
    rintro rfl; exact hy0 (by rw [← hy]; ring)
  have close : ∀ {e : L}, p.eval e = 0 → V ((x - e₁) * (x - e₂) * (x - e₃)) = V (x - e) →
      V (p.eval x) = V (x - e) → ∃ w : L, w ≠ 0 ∧ V ((x - e₁) * (x - e₂) * (x - e₃) / w ^ 2) = 1 :=
    fun he hP hpx => ⟨y, hSubtypeDistinct_2, by rw [map_div₀, hy2, hP, hpx, div_self (hNeInProof he)]⟩
  by_cases c₁ : V (x - e₁) < 1
  · refine close hr₁ ?_ (valuationIdentity_45 v hp h₁ hr₁ u₁ c₁)
    rw [map_mul, map_mul, other _ _ v₁₂ c₁, other _ _ v₁₃ c₁, mul_one, mul_one]
  by_cases c₂ : V (x - e₂) < 1
  · have v₂₁ : V (e₂ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₂
    refine close hr₂ ?_ (valuationIdentity_45      v hp h₂ hr₂ lamSubmodule c₂)
    rw [map_mul, map_mul, other _ _ v₂₁ c₂, other _ _ v₂₃ c₂, one_mul, mul_one]
  by_cases c₃ : V (x - e₃) < 1
  · have v₃₁ : V (e₃ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₃
    have hSubEqValuation_4 : V (e₃ - e₂) = 1 := by rw [Valuation.map_sub_swap]; exact v₂₃
    refine close hr₃ ?_ (valuationIdentity_45      v hp h₃ hr₃ u₃ c₃)
    rw [map_mul, map_mul, other _ _ v₃₁ c₃, other _ _ hSubEqValuation_4 c₃, one_mul, one_mul]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_pow, div_one, map_mul, map_mul, (hle h₁).antisymm (not_lt.1 c₁),
    (hle h₂).antisymm (not_lt.1 c₂), (hle h₃).antisymm (not_lt.1 c₃), one_mul, one_mul]

end Power

section HyperbolicUniformPointsCondition

variable {L : Type} [Field L] [NumberField L]

theorem sumLeCard_2 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (g a) (∑ i ∈ s, g i)]

theorem logBound_10 (m : ℕ) : ht (m : L) ≤ m := by
  have h := natAbsBound (F := L) (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((m : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg m)]
  rcases le_total (m : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem evalLeRange_3 (p : L[X]) {n : ℕ} (hn : p.natDegree < n) (z : L) :
    ht (p.eval z) ≤ ∑ i ∈ Finset.range n, (ht (p.coeff i) + i * ht z + Real.log 2) := by
  rw [eval_eq_sum_range' hn]
  refine (sumLeCard_2 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := mulLeAdd_2 (p.coeff i) (z ^ i)
  rw [powEqMul_3] at this
  linarith

theorem algebraMapLeAdd {F : Type} [Field F] [NumberField F] [Algebra F L] {f : F[X]}
    {k : ℕ} (hk : f.natDegree = k) (hk1Impl : 1 ≤ k) {e : L} {B : ℝ} (he : ht e ≤ B) :
    ht ((f.map (algebraMap F L)).derivative.eval e) ≤ rangeNatDegree_4 f + k * (k + k * B + 1) := by
  have hdegImpl : (f.map (algebraMap F L)).derivative.natDegree < k := by
    rw [← hk, ← natDegree_map (algebraMap F L) (p := f)]
    exact natDegree_derivative_lt (by rw [natDegree_map]; omega)
  refine (evalLeRange_3 _ hdegImpl e).trans ?_
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have he0 : 0 ≤ ht e := valueNonneg_2 e
  have htermImpl : ∀ i ∈ Finset.range k, ht ((f.map (algebraMap F L)).derivative.coeff i) + i * ht e +
      Real.log 2 ≤ ht (f.coeff (i + 1)) + (k + k * B + 1) := fun i hi => by
    have hik : (i : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hi; exact_mod_cast this
    rw [coeff_derivative, coeff_map, ← algebraMapIdentity_10 (L := L) (f.coeff (i + 1))]
    have h1 := mulLeAdd_2 (algebraMap F L (f.coeff (i + 1))) ((i : L) + 1)
    have h2 := logBound_10 (L := L) (i + 1)
    push_cast at h2
    have h3 : (i : ℝ) * ht e ≤ k * B := by
      have : (i : ℝ) ≤ k := by linarith
      exact mul_le_mul this he he0 (Nat.cast_nonneg k)
    linarith
  refine (Finset.sum_le_sum htermImpl).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∑ i ∈ Finset.range k, ht (f.coeff (i + 1)) ≤ rangeNatDegree_4 f := by
    rw [rangeNatDegree_4, hk, Finset.sum_range_succ']
    linarith [valueNonneg_2 (f.coeff 0)]
  linarith

end HyperbolicUniformPointsCondition

end Corollaries.NumberFieldPolynomialCondition_8
