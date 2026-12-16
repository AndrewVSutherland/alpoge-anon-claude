module
public import P.DiophantineApplications.SuperellipticHeights.MaxCondition
public import P.DiophantineApplications.SuperellipticHeights.FactorialRange
import P.DiophantineApplications.SuperellipticHeights.NumberFieldExistsNatLeMulHeight

@[expose] public section

namespace NatMulToCompTheory

open NumberField IsDedekindDomain Module AbcStatement Corollaries Polynomial

def rangeInProof_80 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem rangeBound_63 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    rangeInProof_80 c d k ≤ rangeInProof_80 c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem rangeEqRec (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computableRange_4 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (rangeInProof_80 c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have haddImpl : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (haddImpl.comp hB (Computable.const 1)) (Computable.const 0)
      (haddImpl.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hB2 : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have integerInProof_24 : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp hB2 hB2) hB2)).of_eq fun p => by ring
  refine (haddImpl.comp (hmul.comp hS integerInProof_24) (Computable.const 1)).of_eq fun p => ?_
  simp only [rangeInProof_80, rangeEqRec]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuationLeOne_4 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem valuationLeOne_3 (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuationLeOne_10 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem valuationIdentity_78 {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuationLeOne_10 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (valuationLeOne_3 v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    valuationLeOne_10 v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem valuationCondition_27 {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : ValuationCondition_5 T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : ValuationCondition_10 T m (x - e) := by
  intro v hvImpl
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v hvImpl) (valuationLeOne_4 v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := valuationIdentity_78 v
      (fun i => valuationLeOne_4 v (hp i)) (valuationLeOne_4 v he)
      hpe (hd v hvImpl) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section HyperbolicUniformPointsCondition

private theorem sumLeCard_2 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (g a) (∑ i ∈ s, g i)]

private theorem logBound_10 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := natAbsBound (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem valueNonneg_248 (f : F[X]) : 0 ≤ rangeNatDegree_4 f :=
  Finset.sum_nonneg fun _ _ => valueNonneg_2 _

private theorem coeffLeNatDegree (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ rangeNatDegree_4 f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => valueNonneg_2 _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, valueEqZero_19]
    exact valueNonneg_248 f

private theorem aevalLePow_3 {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (hk1Impl : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + rangeNatDegree_4 f) := by
  set H := rangeNatDegree_4 f
  have hH := valueNonneg_248 f
  have relsInProof : ht ρ ≤ H + 1 := by
    linarith [logBound_60 hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (sumLeCard_2 _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := mulLeAdd_2 (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [algebraMapIdentity_10, powEqMul_3] at h1
    have h2 := mulLeAdd_2 (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := logBound_10 (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := coeffLeNatDegree f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' relsInProof (valueNonneg_2 ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum htermImpl).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hkkImpl : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have hkH : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right hkkImpl hH
  nlinarith

end HyperbolicUniformPointsCondition

section MvPowerSeriesCondition

variable {F : Type} [Field F] [NumberField F]

private theorem logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem isIntegralInProof_87 {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (hmonImpl : f.Monic) (hdegImpl : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (hmonImpl.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem lLLePow {lL hXIdentity_3 h H₁ : ℝ} {n addSubmonoidInProof_2 B : ℕ} (hn : n ≤ B) (hd : addSubmonoidInProof_2 ≤ B)
    (hB : 1 ≤ B) (hValueNonneg_38 : 0 ≤ hXIdentity_3) (listHeightLog : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (hstepImpl : lL ≤ n * hXIdentity_3 + 2 * addSubmonoidInProof_2 * (n : ℝ) ^ 2 * ((addSubmonoidInProof_2 * n + 1) * h + 1)) :
    lL ≤ B * hXIdentity_3 + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (addSubmonoidInProof_2 : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * hXIdentity_3 ≤ B * hXIdentity_3 := mul_le_mul_of_nonneg_right hn' hValueNonneg_38
  have h2 : 2 * addSubmonoidInProof_2 * (n : ℝ) ^ 2 * ((addSubmonoidInProof_2 * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have htargetInProof : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) htargetInProof
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem finrankBound_70 (hquotInProof : NumberFieldIntermediateField_2) {c : ℕ → ℝ}
    (hc : ∀ D, NumberFieldFinrankCondition_106 D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (hmonImpl : f.Monic)
    (hdegImpl : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : ValuationCondition_5 S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)| + logIdeal_2 S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := rangeNatDegree_4 f with hPInProof_3
  set logDiscr := Real.log |(discr F : ℝ)| with hOneLeLogDiscr
  set B := d * k ^ 2 with hBdefImpl
  have hH : 0 ≤ H := valueNonneg_248 f
  have hLogEqLogNatCastNonneg_7 : 0 ≤ logDiscr := logNonneg F
  have hd1Impl : 1 ≤ d := Module.finrank_pos
  have hkkImpl : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hk0Impl : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, hZeroLeOneIdentity, hn₁⟩ := aevalEqIntermediateField (f := f) (by omega)
  have hIsRootEqBy_4 : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr hIsRootEqBy_4
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, hdegImpl, natDegree_X_sub_C]
  have hgeImpl : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, hRootMultiplicity_5, hn₂⟩ := aevalEqIntermediateField (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with algebraMapInProof_196
  have hCoeffMemExpBound : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have monicInProof_35 : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have hNeInProof : E₁ ≠ e₂ := by
    intro h
    apply hgeImpl
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have hIsIntegralIdentity_24 : IsIntegral ℤ E₁ := isIntegralInProof_87 hmonImpl hk0Impl hint hCoeffMemExpBound
  have hIsIntegralIdentity_29 : IsIntegral ℤ e₂ := isIntegralInProof_87 hmonImpl hk0Impl hint monicInProof_35
  have hFinrankIdentity_38 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have algebraMapInProof_150 : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have hFinrankIdentity_50 : finrank F L₁ ≤ k := hdegImpl ▸ hn₁
  have hFinrankIdentity_41 : finrank L₁ L ≤ k := by omega
  have hFinrankEqBy_25 : finrank ℚ L₁ ≤ B := by
    rw [hFinrankIdentity_38, hBdefImpl]; exact Nat.mul_le_mul_left d (hFinrankIdentity_50.trans hkkImpl)
  have hbal : finrank ℚ L ≤ B := by
    rw [algebraMapInProof_150, hFinrankIdentity_38, hBdefImpl, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d hFinrankIdentity_50) hFinrankIdentity_41
  have hH₁ : 1 ≤ H + 1 := by linarith
  have hAddEqBy_46 : ht e₁ ≤ H + 1 := by
    linarith [logBound_60 hmonImpl he₁, Real.log_two_lt_d9]
  have hRootMultiplicity : ht E₁ ≤ H + 1 := by
    linarith [logBound_60 hmonImpl hCoeffMemExpBound, Real.log_two_lt_d9]
  have hAddEqBy_96 : ht e₂ ≤ H + 1 := by
    linarith [logBound_60 hmonImpl monicInProof_35, Real.log_two_lt_d9]
  have hLogEqBy_84 : Real.log |(discr L₁ : ℝ)| ≤ B * logDiscr + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    lLLePow (hFinrankIdentity_50.trans (hkkImpl.trans (Nat.le_mul_of_pos_left _ hd1Impl)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 hLogEqLogNatCastNonneg_7 (valueNonneg_2 _) hAddEqBy_46 hH₁
      (hquotInProof F L₁ e₁ hZeroLeOneIdentity)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    lLLePow (hFinrankIdentity_41.trans (hkkImpl.trans (Nat.le_mul_of_pos_left _ hd1Impl))) hFinrankEqBy_25 hB1
      (logNonneg L₁) (valueNonneg_2 _) hAddEqBy_96 hH₁ (hquotInProof L₁ L e₂ hRootMultiplicity_5)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero hCoeffMemExpBound
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero monicInProof_35
  set T := heightOneSpectrum_11 L S ∪ (heightOneSpectrum d₁ ∪ heightOneSpectrum d₂) with hT
  have hPointSubmoduleBound : logIdeal_2 T ≤ logIdeal_2 S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (logIdealBound (heightOneSpectrum_11 L S) (heightOneSpectrum d₁ ∪ heightOneSpectrum d₂)).trans
      (add_le_add (logIdealBound_2 S) ((logIdealBound _ _).trans
        (add_le_add (logIdealLeMul d₁) (logIdealLeMul d₂))))
    linarith
  have hDivX_2 := aevalLePow_3 hmonImpl hdegImpl (by omega) hCoeffMemExpBound
  have hDivX := aevalLePow_3 hmonImpl hdegImpl (by omega) monicInProof_35
  set p := f.map (algebraMap F L)
  have hEvalEqMapZero : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : ValuationCondition_5 T (algebraMap F L x) := fun v hvImpl =>
    ValuationCondition_5.valuationConditionAlgebraMap_2 hx v fun h => hvImpl (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have hAlgebraMapEqEval_2 : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ heightOneSpectrum z, v.valuation L z = 1 :=
    fun hz v hvImpl => not_not.mp fun h => hvImpl ((valuationIff_6 hz).mpr h)
  have hValuationConditionIdentity_2 : ValuationCondition_10 T m (algebraMap F L x - E₁) :=
    valuationCondition_27 hEvalEqMapZero hIsIntegralIdentity_24 (by rw [eval_map_algebraMap, hCoeffMemExpBound])
      (fun v hvImpl => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => hvImpl (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL hAlgebraMapEqEval_2
  have hValuationConditionIdentity_4 : ValuationCondition_10 T m (algebraMap F L x - e₂) :=
    valuationCondition_27 hEvalEqMapZero hIsIntegralIdentity_29 (by rw [eval_map_algebraMap, monicInProof_35])
      (fun v hvImpl => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => hvImpl (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL hAlgebraMapEqEval_2
  have hxneImpl : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at hAlgebraMapEqEval_2
    exact hyL (pow_eq_zero_iff'.mp hAlgebraMapEqEval_2).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm hIsIntegralIdentity_24 hIsIntegralIdentity_29 hNeInProof hxL
    (hxneImpl hCoeffMemExpBound) (hxneImpl monicInProof_35) hValuationConditionIdentity_2 hValuationConditionIdentity_4
  rw [algebraMapIdentity_10] at htwo
  refine ⟨finrank ℚ L, hbal, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + logIdeal_2 T
  have hAevalGtElim : 0 ≤ Q := by
    have := logIdealNonneg T
    have := logNonneg L
    have := valueNonneg_2 E₁
    have := valueNonneg_2 e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hk2Impl : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ hd1Impl
    exact_mod_cast this
  have hB2 : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have hPowEqPowLePowRight_102 : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hMap_12 : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := logIdealNonneg S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + logDiscr + logIdeal_2 S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * logDiscr + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left hLogEqBy_84 (by positivity)
    have h2 : (B : ℝ) ^ 2 * logDiscr ≤ B ^ 6 * logDiscr := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_102 hLogEqLogNatCastNonneg_7
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right hMap_12 (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (hk2Impl.trans hB2) (by linarith)
    have h5 : logIdeal_2 S ≤ B ^ 6 * logIdeal_2 S := le_mul_of_one_le_left hN (hB'.trans hB2)
    have h6Impl : (1 : ℝ) ≤ B ^ 6 := hB'.trans hB2
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) hAevalGtElim
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end MvPowerSeriesCondition

theorem rangeInProof_90 {c : ℕ → ℕ} (hc : MaxCondition_8 c) :
    MaxCondition_16 (rangeInProof_80 c) := by
  intro d k hk F _ _ hF f hmonImpl hdegImpl hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, NumberFieldFinrankCondition_106 D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with hBdefImpl
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with hscImpl
  have hconst : ((rangeInProof_80 c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [rangeInProof_80, hscImpl, hBdefImpl]
    push_cast
    ring
  rw [hconst]
  set R := 1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)| + logIdeal_2 S
  have hR : 1 ≤ R := by
    have := valueNonneg_248 f
    have := logNonneg F
    have := logIdealNonneg S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have oneLeExpExp : aeval x f = 0 := by
      have hMBound : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := logBound_60 (L := F) hmonImpl oneLeExpExp
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, logNonneg F, logIdealNonneg S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := finrankBound_70 numberFieldExistsNatLeMulHeight (c := fun j => ((c j : ℕ) : ℝ)) hc' hk hmonImpl
      hdegImpl hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have hComputableGt : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have hPowBound_74 : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right hComputableGt hPowBound_74
      _ ≤ _ := by nlinarith

end NatMulToCompTheory
