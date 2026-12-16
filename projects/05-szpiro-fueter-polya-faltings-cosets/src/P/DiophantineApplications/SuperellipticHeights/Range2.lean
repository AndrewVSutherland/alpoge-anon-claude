module
public import P.DiophantineApplications.SuperellipticHeights.MaxCondition
public import P.DiophantineApplications.SuperellipticHeights.FactorialOneLtNcardIff
public import P.DiophantineApplications.SuperellipticHeights.NumberFieldExistsNatLeMulHeight

@[expose] public section

namespace NatMulToCompTheory

open AbcStatement Corollaries Polynomial

def rangeInProof_69 (c : ℕ → ℕ) (k H : ℕ) : ℕ :=
  let N := H ^ (k + 1)
  let R := (k + 1) * N + 1
  let P := 1 + 2 * R + 12 * k ^ 12 * R + 2 * H + 4 * ((k + 1) * (2 ^ k * N + k * R + 1))
  3 * k ^ 2 + 2 * ((k + 1) * H + k * ((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * P))

theorem rangeBound_85 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (k H : ℕ) :
    rangeInProof_69 c k H ≤ rangeInProof_69 c' k H := by
  unfold rangeInProof_69
  have : ∑ j ∈ Finset.range (k ^ 2 + 1), c j ≤ ∑ j ∈ Finset.range (k ^ 2 + 1), c' j :=
    Finset.sum_le_sum fun j _ => h j
  dsimp only
  gcongr

theorem computableRange {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (rangeInProof_69 c) := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a + g a :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a * g a :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a ^ g a :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have coeffEqSupport : ∀ n : ℕ, Computable fun _ : ℕ × ℕ => n := fun n => Computable.const n
  have hs : Computable fun n : ℕ => ∑ j ∈ Finset.range n, c j := by
    refine (Computable.nat_rec (f := id) (g := fun _ => 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + c p.1) Computable.id (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂).of_eq fun n => ?_
    induction n with
    | zero => simp
    | succ n ih => simp [Finset.sum_range_succ, ← ih]
  have hk : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have hH : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN := pow hH (add hk (coeffEqSupport 1))
  have hR := add (mul (add hk (coeffEqSupport 1)) hN) (coeffEqSupport 1)
  have hP := add (add (add (add (coeffEqSupport 1) (mul (coeffEqSupport 2) hR)) (mul (mul (coeffEqSupport 12) (pow hk (coeffEqSupport 12))) hR))
    (mul (coeffEqSupport 2) hH)) (mul (coeffEqSupport 4) (mul (add hk (coeffEqSupport 1)) (add (add (mul (pow (coeffEqSupport 2) hk) hN)
      (mul hk hR)) (coeffEqSupport 1))))
  have hS : Computable fun a : ℕ × ℕ => ∑ j ∈ Finset.range (a.1 ^ 2 + 1), c j :=
    hs.comp (add (pow hk (coeffEqSupport 2)) (coeffEqSupport 1))
  exact (add (mul (coeffEqSupport 3) (pow hk (coeffEqSupport 2))) (mul (coeffEqSupport 2) (add (mul (add hk (coeffEqSupport 1)) hH)
    (mul hk (mul hS hP))))).of_eq fun a => rfl


open NumberField IsDedekindDomain Module WithZero

section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuationLeOne_4 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem valuationLeOne_7 (n : ℤ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuationLeOne_10 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem valuationIdentity_103 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {e z : L} (he : v.valuation L e ≤ 1)
    (hd : v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1)
    (hSubringMemDep : v.valuation L (z - e) < 1) :
    v.valuation L (p.eval z) = v.valuation L (z - e) ^ p.rootMultiplicity e := by
  have htrImpl : (taylor e p).natTrailingDegree = p.rootMultiplicity e := by
    rw [taylor_apply, rootMultiplicity_eq_natTrailingDegree]
  set r := p.rootMultiplicity e
  set q := taylor e p
  set t := z - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuationLeOne_10 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (by simpa using valuationLeOne_7 v ((n + i).choose i : ℤ)) (hp _)
  obtain ⟨Q, hQ⟩ : X ^ r ∣ q := by
    rw [X_pow_dvd_iff]
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree (htrImpl ▸ hd)
  have hQc : ∀ i, Q.coeff i = q.coeff (i + r) := fun i => by
    rw [hQ, coeff_X_pow_mul', ite_eq_left_iff.2 (fun h => absurd (Nat.le_add_left r i) h),
      Nat.add_sub_cancel]
  have h0 : Q.coeff 0 = q.coeff r := by rw [hQc, zero_add]
  have hx : p.eval z = t ^ r * Q.eval t := by
    rw [show p.eval z = q.eval t by rw [taylor_eval, sub_add_cancel], hQ, eval_mul, eval_pow,
      eval_X]
  have e2 : Q.eval t = t * (divX Q).eval t + Q.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add Q]
    rw [eval_add, eval_mul, eval_X, eval_C]
  have hr : v.valuation L ((divX Q).eval t) ≤ 1 :=
    valuationLeOne_10 v (fun i => by rw [coeff_divX, hQc]; exact hq _) hSubringMemDep.le
  have hlt : v.valuation L (t * (divX Q).eval t) < v.valuation L (Q.coeff 0) := by
    rw [h0, hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hSubringMemDep
  rw [hx, map_mul, map_pow, e2, Valuation.map_add_eq_of_lt_right _ hlt, h0, hd, mul_one]

private theorem valuationEqExp {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {e z a y : L} {j m : ℕ} (he : v.valuation L e ≤ 1) (hz : v.valuation L z ≤ 1)
    (ha : v.valuation L a = 1)
    (hd : v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1) (hy : y ≠ 0)
    (hSubringMemDep : z ≠ e) (hpz : p.eval z = a ^ j * y ^ m) :
    ∃ α β : ℤ, v.valuation L (z - e) = exp α ∧ (p.rootMultiplicity e : ℤ) * α = m * β := by
  have hy0 : v.valuation L y ≠ 0 := by simpa using hy
  have hz0Impl : v.valuation L (z - e) ≠ 0 := by simpa using sub_ne_zero.2 hSubringMemDep
  rcases (Valuation.map_sub_le _ hz he).lt_or_eq with hlt | heq
  · refine ⟨log (v.valuation L (z - e)), log (v.valuation L y), (exp_log hz0Impl).symm, ?_⟩
    have key := valuationIdentity_103 v hp he hd hlt
    rw [hpz, map_mul, map_pow, map_pow, ha, one_pow, one_mul] at key
    rw [← exp_log hy0, ← exp_log hz0Impl, ← exp_nsmul, ← exp_nsmul] at key
    have := exp_injective key
    simp only [nsmul_eq_mul] at this
    linarith
  · exact ⟨0, 0, by rw [heq, exp_zero], by simp⟩

private theorem valuationCondition_21 {S : Finset (HeightOneSpectrum (𝓞 L))} {r : ℕ} {z : L}
    (h : ∀ v ∉ S, ∃ t : ℤ, v.valuation L z = exp ((r : ℤ) * t)) : ValuationCondition_10 S r z := by
  intro v hvImpl
  obtain ⟨t, ht⟩ := h v hvImpl
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    exact absurd hπ.symm (by simp)
  refine ⟨π ^ (-t), zpow_ne_zero _ hValueNeZero, ?_⟩
  rw [map_div₀, map_pow, map_zpow₀, hπ, ht, ← exp_zsmul, ← exp_nsmul, div_eq_one_iff_eq
    (by simp)]
  congr 1
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Local

private theorem gcdDivisibility {k K m : ℕ} {α β : ℤ} (hk : k ∣ K) (hm : 0 < m)
    (h : (k : ℤ) * α = m * β) : ((m / Nat.gcd m K : ℕ) : ℤ) ∣ α := by
  have hg : 0 < Nat.gcd m K := Nat.gcd_pos_of_pos_left _ hm
  have hcop : IsCoprime ((m / Nat.gcd m K : ℕ) : ℤ) ((K / Nat.gcd m K : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨j, hj⟩ := hk
  have hMinpolyIdentity : (m : ℤ) ∣ (K : ℤ) * α := ⟨j * β, by rw [hj]; push_cast; linear_combination j * h⟩
  have hm' : (m : ℤ) = ((m / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left m K)).symm
  have hK' : (K : ℤ) = ((K / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right m K)).symm
  have hg0 : ((Nat.gcd m K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hm', hK', mul_right_comm] at hMinpolyIdentity
  exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_right hg0).1 hMinpolyIdentity)

section HyperbolicUniformPointsCondition

variable {L : Type} [Field L] [NumberField L]

private theorem sumLeCard_2 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (g a) (∑ i ∈ s, g i)]

private theorem abcStatementLeLog {z : ℤ} {N : ℕ} (h : |z| ≤ N) : ht (z : L) ≤ N := by
  rw [natAbsBound]
  have h1 : max |(z : ℝ)| 1 ≤ max (N : ℝ) 1 :=
    max_le_max (by rw [← Int.cast_abs]; exact_mod_cast h) le_rfl
  have hN := (N.cast_nonneg : (0 : ℝ) ≤ N)
  calc Real.log (max |(z : ℝ)| 1) ≤ Real.log (max (N : ℝ) 1) :=
        Real.log_le_log (by positivity) h1
    _ ≤ max (N : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ N := by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)

private theorem taylorLePow {g : ℤ[X]} {k N : ℕ} {R : ℝ} (hgk : g.natDegree ≤ k)
    (hCoeffLeN : ∀ i, |g.coeff i| ≤ N) {e : L} (he : ht e ≤ R) (j : ℕ) :
    ht ((taylor e (g.map (algebraMap ℤ L))).coeff j) ≤ (k + 1) * (2 ^ k * N + k * R + 1) := by
  set p := g.map (algebraMap ℤ L)
  have hR : 0 ≤ R := (valueNonneg_2 e).trans he
  have hlt : (hasseDeriv j p).natDegree < k + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le p j).trans (Nat.sub_le_of_le_add
      ((natDegree_map_le).trans (hgk.trans (Nat.le_add_right _ _)))))
  rw [taylor_coeff, eval_eq_sum_range' hlt]
  refine (sumLeCard_2 _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range (k + 1),
      ht ((hasseDeriv j p).coeff i * e ^ i) + Real.log 2 ≤ 2 ^ k * N + k * R + 1 := by
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (hasseDeriv j p).coeff i = (((i + j).choose j * g.coeff (i + j) : ℤ) : L) := by
      rw [hasseDeriv_coeff, coeff_map]
      push_cast
      rfl
    have hb : |((i + j).choose j * g.coeff (i + j) : ℤ)| ≤ ((2 ^ k * N : ℕ) : ℤ) := by
      rcases eq_or_ne (g.coeff (i + j)) 0 with h0 | h0
      · rw [h0, mul_zero, abs_zero]; positivity
      · have hij : i + j ≤ k := (le_natDegree_of_ne_zero h0).trans hgk
        have hch : (i + j).choose j ≤ 2 ^ k :=
          (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hij)
        rw [abs_mul, Nat.abs_cast]
        push_cast
        exact mul_le_mul (by exact_mod_cast hch) (hCoeffLeN _) (abs_nonneg _) (by positivity)
    have h1 := mulLeAdd_2 ((hasseDeriv j p).coeff i) (e ^ i)
    rw [powEqMul_3, hc] at h1
    have h2 := abcStatementLeLog (L := L) hb
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    rw [hc]
    have h3 : (i : ℝ) * ht e ≤ k * R := mul_le_mul hik he (valueNonneg_2 e) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum htermImpl).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

end HyperbolicUniformPointsCondition

section Field

private theorem logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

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
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤
      2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem integralNormalizationCoeff {f : ℤ[X]} {k H : ℕ} (hf : f ≠ 0)
    (hk : f.natDegree ≤ k) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(integralNormalization f).coeff i| ≤ ((H ^ (k + 1) : ℕ) : ℤ) := by
  have expInProof_149 : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.2 hf)).trans (hH _)
  push_cast
  by_cases hi : i = f.natDegree
  · rw [hi, integralNormalization_coeff_natDegree hf, abs_one]
    exact one_le_pow₀ expInProof_149
  · rw [integralNormalization_coeff_ne_natDegree hi, abs_mul, abs_pow]
    calc |f.coeff i| * |f.leadingCoeff| ^ (f.natDegree - 1 - i)
        ≤ (H : ℤ) * (H : ℤ) ^ (f.natDegree - 1 - i) :=
          mul_le_mul (hH i) (pow_le_pow_left₀ (abs_nonneg _) (hH _) _) (by positivity)
            (by positivity)
      _ = (H : ℤ) ^ (f.natDegree - 1 - i + 1) := by ring
      _ ≤ (H : ℤ) ^ (k + 1) := pow_le_pow_right₀ expInProof_149 (by omega)

private def rootMultiplicityInProof (k H : ℕ) : ℕ :=
  1 + 2 * ((k + 1) * H ^ (k + 1) + 1) + 12 * k ^ 12 * ((k + 1) * H ^ (k + 1) + 1) + 2 * H +
    4 * ((k + 1) * (2 ^ k * H ^ (k + 1) + k * ((k + 1) * H ^ (k + 1) + 1) + 1))

private theorem logLeRange_4 {c : ℕ → ℕ} (hc : MaxCondition_8 c) {k H : ℕ}
    {f : ℤ[X]} (hk : f.natDegree ≤ k) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    (hf : 2 ≤ (f.rootSet ℂ).ncard) {x y : ℤ} {m : ℕ} (hm : 3 * k ^ 2 ≤ m) (hy : 2 ≤ |y|)
    (hxy : f.eval x = y ^ m) :
    Real.log (max |(x : ℝ)| 1) ≤
      (((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * rootMultiplicityInProof k H : ℕ) : ℝ) := by
  classical
  have rEqZero : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨z₁, z₂, hz₁, hz₂, hNeInProof⟩ := (Set.one_lt_ncard_iff (rootSet_finite f ℂ)).1 hf
  rw [mem_rootSet] at hz₁ hz₂
  have ha0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rEqZero
  have haHImpl : |f.leadingCoeff| ≤ (H : ℤ) := hH _
  have hn1 : 1 ≤ f.natDegree :=
    natDegree_pos_of_aeval_root rEqZero hz₁.2 (fun t ht => by simpa using ht)
  have hk1Impl : 1 ≤ k := hn1.trans hk
  obtain ⟨g, hg⟩ : ∃ g, g = integralNormalization f := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_integralNormalization rEqZero
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = f.natDegree := hg ▸ natDegree_eq_of_degree_eq degree_integralNormalization
  obtain ⟨N, hN⟩ : ∃ N, N = H ^ (k + 1) := ⟨_, rfl⟩
  have hCoeffLeN : ∀ i, |g.coeff i| ≤ (N : ℤ) := fun i => by
    rw [hg, hN]; exact integralNormalizationCoeff rEqZero hk hH i
  have hw : ∀ z : ℂ, aeval z f = 0 → aeval ((f.leadingCoeff : ℂ) * z) g = 0 := fun z hz => by
    rw [hg]; simpa using integralNormalization_aeval_eq_zero hz (fun t ht => by simpa using ht)
  have hAlgebraMapIdentity_230 : (g.map (algebraMap ℤ ℚ)).Monic := hgm.map _
  have hAlgebraMapEqNatDegree_2 : (g.map (algebraMap ℤ ℚ)).natDegree = f.natDegree := by
    rw [hgm.natDegree_map, hNatDegreeMapOfLeadingCoeffNeZero]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (k + 1) * N + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; have := (N.cast_nonneg : (0 : ℝ) ≤ N); nlinarith
  have hAlgebraMapEqBy_62 : rangeNatDegree_4 (g.map (algebraMap ℤ ℚ)) + Real.log 2 ≤ R := by
    have h1 : rangeNatDegree_4 (g.map (algebraMap ℤ ℚ)) ≤ (k + 1) * N := by
      unfold rangeNatDegree_4
      refine (Finset.sum_le_sum (g := fun _ => (N : ℝ)) fun i _ => ?_).trans ?_
      · rw [coeff_map, eq_intCast]
        exact abcStatementLeLog (hCoeffLeN i)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hAlgebraMapEqNatDegree_2]
        have : ((f.natDegree + 1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
        exact mul_le_mul_of_nonneg_right this (N.cast_nonneg)
    rw [hR]
    linarith [Real.log_two_lt_d9]
  have hSubringIdentity_11 : ∀ {K : Type} [Field K] [NumberField K] {ρ : K}, aeval ρ g = 0 → ht ρ ≤ R :=
    fun hρ => (logBound_60 hAlgebraMapIdentity_230 (by rwa [aeval_map_algebraMap])).trans hAlgebraMapEqBy_62

  obtain ⟨L₁, _, _, inst₁, ρ₁, hSizeLePow, hZeroLeOneIdentity, hn₁⟩ :=
    aevalEqIntermediateField (F := ℚ) (f := g.map (algebraMap ℤ ℚ)) (by omega)
  obtain rfl : inst₁ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L₁) := ⟨_, rfl⟩
  have hLatticeIff_2 : P₁ ≠ 0 := hP₁ ▸ (hAlgebraMapIdentity_230.map _).ne_zero
  obtain ⟨g', hg'⟩ : ∃ g', g' = P₁ /ₘ (X - C ρ₁) ^ P₁.rootMultiplicity ρ₁ := ⟨_, rfl⟩
  have hfac : (X - C ρ₁) ^ P₁.rootMultiplicity ρ₁ * g' = P₁ :=
    hg' ▸ pow_mul_divByMonic_rootMultiplicity_eq P₁ ρ₁
  have hEvalNeHg : g'.eval ρ₁ ≠ 0 := hg' ▸ eval_divByMonic_pow_rootMultiplicity_ne_zero ρ₁ hLatticeIff_2
  have hNatDegreeEqBy_21 : g'.natDegree ≤ f.natDegree := by
    rw [hg', natDegree_divByMonic _ ((monic_X_sub_C ρ₁).pow _), hP₁, (hAlgebraMapIdentity_230).natDegree_map,
      hAlgebraMapEqNatDegree_2]
    omega
  have hNatDegreeEqBy_26 : 0 < g'.natDegree := by
    by_contra h0
    obtain ⟨σ⟩ := (inferInstance : Nonempty (L₁ →+* ℂ))
    have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have hHgIdentity : g' ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hfac
      exact hLatticeIff_2 hfac.symm
    have cardInProof_127 : σ (g'.coeff 0) ≠ 0 := by
      rw [_root_.map_ne_zero]
      intro h
      apply hHgIdentity
      rw [hC, h, C_0]
    have key : ∀ w : ℂ, aeval w g = 0 → w = σ ρ₁ := by
      intro w hw
      have h := congrArg (eval₂ σ w) hfac
      rw [hP₁, eval₂_map, eval₂_map,
        show (σ.comp (algebraMap ℚ L₁)).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ from
          RingHom.ext_int _ _, ← aeval_def, hw, hC, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X,
        eval₂_C, eval₂_C] at h
      exact sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 h).resolve_right cardInProof_127)).1
    exact hNeInProof (mul_left_cancel₀ (Int.cast_ne_zero.2 ha0 : (f.leadingCoeff : ℂ) ≠ 0)
      ((key _ (hw _ hz₁.2)).trans (key _ (hw _ hz₂.2)).symm))
  obtain ⟨L, _, _, _, ρ₂, hSizeLePow_2, hRootMultiplicity_5, hn₂⟩ := aevalEqIntermediateField (F := L₁) hNatDegreeEqBy_26
  have : IsScalarTower ℚ L₁ L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L), eq_ratCast (algebraMap ℚ L₁), map_ratCast]
  obtain ⟨E₁, hCoeffMemExpBound⟩ : ∃ E₁, E₁ = algebraMap L₁ L ρ₁ := ⟨_, rfl⟩
  have hAevalIdentity_137 : aeval E₁ g = 0 := by
    rw [hCoeffMemExpBound, aeval_algebraMap_apply, ← aeval_map_algebraMap ℚ, hSizeLePow, map_zero]
  have hAevalIdentity_128 : aeval ρ₂ g = 0 := by
    rw [← aeval_map_algebraMap ℚ, ← aeval_map_algebraMap L₁, ← hP₁, ← hfac, map_mul, hSizeLePow_2,
      mul_zero]
  have hCenterNeTop : E₁ ≠ ρ₂ := by
    intro h
    apply hEvalNeHg
    have h' : aeval E₁ g' = 0 := h ▸ hSizeLePow_2
    rw [hCoeffMemExpBound, aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have algebraMapInProof_150 : finrank ℚ L ≤ k ^ 2 := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L, sq]
    exact Nat.mul_le_mul ((hn₁.trans hAlgebraMapEqNatDegree_2.le).trans hk) (hn₂.trans (hNatDegreeEqBy_21.trans hk))
  have hIsIntegralIdentity_24 : IsIntegral ℤ E₁ := ⟨g, hgm, hAevalIdentity_137⟩
  have hIsIntegralIdentity_43 : IsIntegral ℤ ρ₂ := ⟨g, hgm, hAevalIdentity_128⟩
  have hRootMultiplicity : ht E₁ ≤ R := hSubringIdentity_11 hAevalIdentity_137
  have hRootMultiplicity_3 : ht ρ₂ ≤ R := hSubringIdentity_11 hAevalIdentity_128
  have hB1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk1Impl
  have hKLePow : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hLogEqBy_84 : Real.log |(discr L₁ : ℝ)| ≤ 6 * ((k ^ 2 : ℕ) : ℝ) ^ 5 * R := by
    have h := lLLePow (B := k ^ 2) (n := finrank ℚ L₁) (addSubmonoidInProof_2 := finrank ℚ ℚ) (((hn₁.trans hAlgebraMapEqNatDegree_2.le).trans hk).trans hKLePow)
      (by rw [Module.finrank_self]; exact hB1) hB1 (logNonneg ℚ) (valueNonneg_2 _)
      (hSubringIdentity_11 (by rw [← aeval_map_algebraMap ℚ]; exact hSizeLePow)) hR1 (numberFieldExistsNatLeMulHeight ℚ L₁ ρ₁ hZeroLeOneIdentity)
    simpa [NumberField.discr_rat] using h
  have hDL : Real.log |(discr L : ℝ)| ≤ 12 * (k : ℝ) ^ 12 * R := by
    have h := lLLePow (B := k ^ 2) (n := finrank L₁ L) (addSubmonoidInProof_2 := finrank ℚ L₁) ((hn₂.trans (hNatDegreeEqBy_21.trans hk)).trans hKLePow)
      ((hn₁.trans hAlgebraMapEqNatDegree_2.le).trans (hk.trans hKLePow)) hB1 (logNonneg L₁) (valueNonneg_2 _)
      hRootMultiplicity_3 hR1 (numberFieldExistsNatLeMulHeight L₁ L ρ₂ hRootMultiplicity_5)
    have hB : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hB1
    have h5 : ((k ^ 2 : ℕ) : ℝ) ^ 5 * R ≤ ((k ^ 2 : ℕ) : ℝ) ^ 6 * R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) (by linarith)
    have h6Impl : ((k ^ 2 : ℕ) : ℝ) ^ 6 = (k : ℝ) ^ 12 := by push_cast; ring
    have h7 := mul_le_mul_of_nonneg_left hLogEqBy_84 (by positivity : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ))
    nlinarith

  obtain ⟨p, hp⟩ : ∃ p, p = g.map (algebraMap ℤ L) := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ (hgm.map _).ne_zero
  have hpdeg : p.natDegree = f.natDegree := by rw [hp, hgm.natDegree_map, hNatDegreeMapOfLeadingCoeffNeZero]
  have hpvImpl : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (p.coeff i) ≤ 1 := fun v i => by
    rw [hp, coeff_map, eq_intCast]
    exact valuationLeOne_7 v _
  have hr_le : ∀ e : L, p.rootMultiplicity e ≤ k := fun e => by
    rw [← count_roots]
    exact ((Multiset.count_le_card _ _).trans (card_roots' p)).trans (hpdeg.le.trans hk)
  have hr_pos : ∀ e : L, aeval e g = 0 → 0 < p.rootMultiplicity e := fun e he =>
    (rootMultiplicity_pos hp0).2 (by rw [IsRoot, hp, eval_map_algebraMap, he])
  have hT0Impl : ∀ e : L, (taylor e p).coeff (p.rootMultiplicity e) ≠ 0 := fun e => by
    have h : (taylor e p).coeff (p.rootMultiplicity e) = (taylor e p).trailingCoeff := by
      rw [trailingCoeff, taylor_apply, rootMultiplicity_eq_natTrailingDegree]
    rw [h, trailingCoeff_nonzero_iff_nonzero, Ne, taylor_eq_zero]
    exact hp0
  have intermediateFieldInProof_131 : ∀ {e : L}, ht e ≤ R →
      ht ((taylor e p).coeff (p.rootMultiplicity e)) ≤ (k + 1) * (2 ^ k * N + k * R + 1) :=
    fun he => hp ▸ taylorLePow (hNatDegreeMapOfLeadingCoeffNeZero.le.trans hk) hCoeffLeN he _
  set a : L := ((f.leadingCoeff : ℤ) : L) with ha
  have hIdealEqHa : a ≠ 0 := Int.cast_ne_zero.2 ha0
  set T₁ := (taylor E₁ p).coeff (p.rootMultiplicity E₁)
  set T₂ := (taylor ρ₂ p).coeff (p.rootMultiplicity ρ₂)
  set S := heightOneSpectrum a ∪ heightOneSpectrum T₁ ∪ heightOneSpectrum T₂ with hS
  have haS : ∀ v ∉ S, v.valuation L a = 1 := fun v hvImpl => not_not.1 fun h =>
    hvImpl (Finset.mem_union_left _ (Finset.mem_union_left _ ((valuationIff_6 hIdealEqHa).2 h)))
  have hValuationEqNotNot : ∀ v ∉ S, v.valuation L T₁ = 1 := fun v hvImpl => not_not.1 fun h =>
    hvImpl (Finset.mem_union_left _ (Finset.mem_union_right _ ((valuationIff_6 (hT0Impl E₁)).2 h)))
  have hValuationEqNotNot_2 : ∀ v ∉ S, v.valuation L T₂ = 1 := fun v hvImpl => not_not.1 fun h =>
    hvImpl (Finset.mem_union_right _ ((valuationIff_6 (hT0Impl ρ₂)).2 h))
  have hSEqRange : logIdeal_2 S ≤ 2 * H + 4 * ((k + 1) * (2 ^ k * N + k * R + 1)) := by
    have h6Impl : ht a ≤ H := abcStatementLeLog haHImpl
    linarith [logIdealBound (heightOneSpectrum a ∪ heightOneSpectrum T₁) (heightOneSpectrum T₂),
      logIdealBound (heightOneSpectrum a) (heightOneSpectrum T₁), logIdealLeMul a,
      logIdealLeMul T₁, logIdealLeMul T₂, intermediateFieldInProof_131 hRootMultiplicity, intermediateFieldInProof_131 hRootMultiplicity_3]
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hm0 : 0 < m := by nlinarith
  set z : L := ((f.leadingCoeff * x : ℤ) : L) with hz
  have hpz : p.eval z = a ^ (f.natDegree - 1) * ((y : ℤ) : L) ^ m := by
    have h := integralNormalization_eval₂_leadingCoeff_mul hn1 (algebraMap ℤ L) (x : L)
    rw [← hg, ← eval_map, ← hp, ← eval_map, eval_intCast_map, Int.cast_id, hxy] at h
    rw [hz, Int.cast_mul, ← eq_intCast (algebraMap ℤ L) f.leadingCoeff, h, eq_intCast,
      eq_intCast, Int.cast_pow]
  have hEvalDistinct_8 : p.eval z ≠ 0 := by
    rw [hpz]
    exact mul_ne_zero (pow_ne_zero _ hIdealEqHa) (pow_ne_zero _ (Int.cast_ne_zero.2 hy0))
  have hzneImpl : ∀ e : L, aeval e g = 0 → z ≠ e := fun e he h =>
    hEvalDistinct_8 (by rw [h, hp, eval_map_algebraMap, he])

  set K := p.rootMultiplicity E₁ * p.rootMultiplicity ρ₂
  have hK : 0 < K := Nat.mul_pos (hr_pos _ hAevalIdentity_137) (hr_pos _ hAevalIdentity_128)
  have hr3Impl : 3 ≤ m / Nat.gcd m K := by
    have hKBound_3 : K ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul (hr_le _) (hr_le _)
    have h1 : 3 ≤ m / K := (Nat.le_div_iff_mul_le hK).2 (by nlinarith)
    exact h1.trans (Nat.div_le_div_left (Nat.gcd_le_right _ hK) (Nat.gcd_pos_of_pos_left _ hm0))
  have hpowImpl : ∀ e : L, aeval e g = 0 → IsIntegral ℤ e → p.rootMultiplicity e ∣ K →
      (∀ v ∉ S, v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1) →
      ValuationCondition_10 S (m / Nat.gcd m K) (z - e) := by
    intro e he hie hdvd hT
    apply valuationCondition_21
    intro v hvImpl
    obtain ⟨α, β, hα, hαβ⟩ := valuationEqExp v (hpvImpl v) (valuationLeOne_4 v hie)
      (by rw [hz]; exact valuationLeOne_7 v _) (haS v hvImpl) (hT v hvImpl)
      (Int.cast_ne_zero.2 hy0) (hzneImpl e he) hpz
    obtain ⟨t, rfl⟩ := gcdDivisibility hdvd hm0 hαβ
    exact ⟨t, hα⟩
  have htwo := hc (finrank ℚ L) L rfl S (m / Nat.gcd m K) E₁ ρ₂ z hr3Impl hIsIntegralIdentity_24 hIsIntegralIdentity_43 hCenterNeTop
    (fun v _ => by rw [hz]; exact valuationLeOne_7 v _) (hzneImpl _ hAevalIdentity_137) (hzneImpl _ hAevalIdentity_128)
    (hpowImpl E₁ hAevalIdentity_137 hIsIntegralIdentity_24 (dvd_mul_right _ _) hValuationEqNotNot) (hpowImpl ρ₂ hAevalIdentity_128 hIsIntegralIdentity_43 (dvd_mul_left _ _) hValuationEqNotNot_2)
  have hxz : Real.log (max |(x : ℝ)| 1) ≤ ht z := by
    rw [hz, natAbsBound]
    refine Real.log_le_log (by positivity) (max_le_max ?_ le_rfl)
    push_cast
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs ha0)
  have hcd : (c (finrank ℚ L) : ℝ) ≤ ((∑ j ∈ Finset.range (k ^ 2 + 1), c j : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le algebraMapInProof_150))
  have hAevalGtElim : 0 ≤ 1 + ht E₁ + ht ρ₂ + Real.log |(discr L : ℝ)| + logIdeal_2 S := by
    linarith [logIdealNonneg S, logNonneg L, valueNonneg_2 E₁, valueNonneg_2 ρ₂]
  have hQ : 1 + ht E₁ + ht ρ₂ + Real.log |(discr L : ℝ)| + logIdeal_2 S ≤
      (rootMultiplicityInProof k H : ℝ) := by
    have hW : (rootMultiplicityInProof k H : ℝ) = 1 + 2 * R + 12 * (k : ℝ) ^ 12 * R + 2 * H +
        4 * ((k + 1) * (2 ^ k * N + k * R + 1)) := by
      rw [hR, hN]
      unfold rootMultiplicityInProof
      push_cast
      ring
    rw [hW]
    linarith
  calc Real.log (max |(x : ℝ)| 1) ≤ ht z := hxz
    _ ≤ _ := htwo
    _ ≤ ((∑ j ∈ Finset.range (k ^ 2 + 1), c j : ℕ) : ℝ) * (rootMultiplicityInProof k H : ℝ) :=
      mul_le_mul hcd hQ hAevalGtElim (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end Field

theorem rangeInProof_77 {c : ℕ → ℕ} (hc : MaxCondition_8 c) :
    MaxCondition_7 (rangeInProof_69 c) := by
  intro k H f hk hH hf x y m hy hxy
  show m ≤ 3 * k ^ 2 + 2 * ((k + 1) * H +
    k * ((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * rootMultiplicityInProof k H))
  rcases lt_or_ge m (3 * k ^ 2) with hm | hm
  · omega
  have differentiableOnEqExp := logLeRange_4 hc hk hH hf hm hy hxy
  set W := (∑ j ∈ Finset.range (k ^ 2 + 1), c j) * rootMultiplicityInProof k H
  have rEqZero : f ≠ 0 := by rintro rfl; simp at hf
  have expInProof_149 : (1 : ℝ) ≤ H := by
    exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.2 rEqZero)).trans (hH _)
  set X := max |(x : ℝ)| 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hfx : |((f.eval x : ℤ) : ℝ)| ≤ (k + 1) * H * X ^ k := by
    rw [eval_eq_sum_range, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have htermImpl : ∀ i ∈ Finset.range (f.natDegree + 1),
        |((f.coeff i * x ^ i : ℤ) : ℝ)| ≤ H * X ^ k := by
      intro i hi
      have hi' : i ≤ k := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
      push_cast
      rw [abs_mul, abs_pow]
      calc |(f.coeff i : ℝ)| * |(x : ℝ)| ^ i ≤ H * X ^ i :=
            mul_le_mul (by rw [← Int.cast_abs]; exact_mod_cast hH i)
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _) (by positivity)
              (by positivity)
        _ ≤ H * X ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hi') (by positivity)
    refine (Finset.sum_le_sum htermImpl).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : ((f.natDegree + 1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
    calc ((f.natDegree + 1 : ℕ) : ℝ) * (H * X ^ k) ≤ (k + 1) * (H * X ^ k) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hMulLtN : (2 : ℝ) ^ m ≤ |((f.eval x : ℤ) : ℝ)| := by
    rw [hxy]
    push_cast
    rw [abs_pow]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hy) m
  have hpos : (0 : ℝ) < (k + 1) * H := by positivity
  have logInProof_153 : (m : ℝ) * Real.log 2 ≤ Real.log ((k + 1) * H) + k * Real.log X := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_mul hpos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) ((hMulLtN.trans hfx).trans_eq (by ring))
  have hl1Impl : Real.log ((k + 1) * H) ≤ (k + 1) * H :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have hl2Impl : (k : ℝ) * Real.log X ≤ k * W := mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)
  have hExpBound_9 : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have : (m : ℝ) ≤ ((3 * k ^ 2 + 2 * ((k + 1) * H + k * W) : ℕ) : ℝ) := by
    push_cast
    have := sq_nonneg (k : ℝ)
    linarith
  exact_mod_cast this

end NatMulToCompTheory
