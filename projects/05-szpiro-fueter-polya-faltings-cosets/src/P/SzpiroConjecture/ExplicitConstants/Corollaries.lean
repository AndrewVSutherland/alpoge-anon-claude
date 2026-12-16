module
public import P.SzpiroConjecture.ExplicitConstants.LogCondition

public section

namespace Corollaries

open Filter Topology WeierstrassCurve Height

variable {A B : ℤ}

private lemma finCasesEq_5 (A B : ℤ) (w : Fin 2 → ℤ) :
    (fun i ↦ ((corollariesInProof_6 A B w i : ℤ) : ℚ)) = corollariesInProof_6 A B (fun i ↦ (w i : ℚ)) := by
  ext i; fin_cases i <;> simp [corollariesInProof_6]

private lemma powIdentity_59 {R : Type} [CommRing R] (A B : ℤ) (c : R) (w : Fin 2 → R) :
    corollariesInProof_6 A B (c • w) = c ^ 4 • corollariesInProof_6 A B w := by
  ext i; fin_cases i <;> simp [corollariesInProof_6] <;> ring

private lemma xRepNeZero (hF : XRepCondition) (hD : negCubicDiscr A B ≠ 0)
    (Q : ShortWeierstrassPoint A B) : corollariesInProof_6 A B Q.xRep ≠ 0 := by
  obtain ⟨t, -, ht⟩ := hF A B hD Q
  intro h
  exact (2 • Q).xRep_ne_zero (by rw [ht, h, smul_zero])

private lemma mvPolynomialDistinct_5 (P : ShortWeierstrassPoint A B) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧
      ∃ s : ℚ, s ≠ 0 ∧ (fun i ↦ (v i : ℚ)) = s • P.xRep := by
  match P with
  | 0 =>
    exact ⟨![1, 0], by simpa using isCoprime_one_left, 1, one_ne_zero,
      by ext i; fin_cases i <;> simp⟩
  | .some x y h =>
    refine ⟨![x.num, x.den], ?_, x.den, by exact_mod_cast x.den_nz, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      exact x.reduced
    · ext i; fin_cases i <;> simp [Rat.den_mul_eq_num]

private lemma xRepIdentity_3 {P : ShortWeierstrassPoint A B} (hP : P ≠ 0) :
    ∃ x : ℚ, P.xRep = ![x, 1] := by
  match P with
  | 0 => exact absurd rfl hP
  | .some x y h => exact ⟨x, rfl⟩

private lemma normEqMax_3 (w : Fin 2 → ℤ) : ‖w‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
    fin_cases i <;> simp [Int.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 0
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 1

private lemma naiveHeightEqLog (P : ShortWeierstrassPoint A B) (w : Fin 2 → ℤ)
    (hw : IsCoprime (w 0) (w 1)) (s : ℚ) (hs : s ≠ 0)
    (hws : (fun i ↦ (w i : ℚ)) = s • P.xRep) : P.naiveHeight = Real.log ‖w‖ := by
  have hg : Finset.univ.gcd w = 1 := by
    have hu : IsUnit (Finset.univ.gcd w) :=
      hw.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.gcd_dvd (Finset.mem_univ 1))
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]
  have hsup : (⨆ i, |w i|) = max |w 0| |w 1| :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
  rw [P.naiveHeight_eq_logHeight, ← logHeight_smul_eq_logHeight P.xRep hs, ← hws]
  have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  rw [show ((↑) : ℤ → ℚ) ∘ w = fun i ↦ (w i : ℚ) from rfl] at this
  rw [this, hsup, normEqMax_3]
  push_cast
  rfl

private lemma gDivisibility_2 (hD : negCubicDiscr A B ≠ 0) (hF : XRepCondition)
    (hN : PrimeIsCoprimeCondition) (P : ShortWeierstrassPoint A B) (v : Fin 2 → ℤ) (hvImpl : IsCoprime (v 0) (v 1))
    (s : ℚ) (hs : s ≠ 0) (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    ∃ g : ℤ, ∃ w : Fin 2 → ℤ, (corollariesInProof_6 A B)^[m] v = g • w ∧ g ≠ 0 ∧ IsCoprime (w 0) (w 1) ∧
      (∃ r : ℚ, r ≠ 0 ∧ (fun i ↦ (w i : ℚ)) = r • ((2 ^ m) • P).xRep) ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ corollariesInProof_30 p ((2 ^ i) • P)) → ¬ (p : ℤ) ∣ g := by
  induction m with
  | zero =>
    refine ⟨1, v, by simp, one_ne_zero, hvImpl, ⟨s, hs, by simpa using hvs⟩, fun p hp _ _ h ↦ ?_⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  | succ m ih =>
    obtain ⟨g, w, hEvalEqZero, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := ih
    obtain ⟨t, ht, elimInProof_170⟩ := hF A B hD ((2 ^ m) • P)
    have hcast : ∀ i, ((corollariesInProof_6 A B w i : ℤ) : ℚ) = r ^ 4 * corollariesInProof_6 A B ((2 ^ m) • P).xRep i := by
      intro i
      have := congrFun (finCasesEq_5 A B w) i
      rw [this, hwr, powIdentity_59, Pi.smul_apply, smul_eq_mul]
    have hu : corollariesInProof_6 A B w ≠ 0 := by
      intro h0
      apply xRepNeZero hF hD ((2 ^ m) • P)
      ext i
      have := hcast i
      rw [h0] at this
      simpa [pow_ne_zero 4 hr] using this.symm
    set u := corollariesInProof_6 A B w with starProjectionInProof
    have hpos : 0 < Int.gcd (u 0) (u 1) := by
      rw [Int.gcd_pos_iff]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hu
      ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    set h := Int.gcd (u 0) (u 1) with hh
    have hdvd : ∀ i, (h : ℤ) ∣ u i := by
      intro i; fin_cases i
      · exact Int.gcd_dvd_left ..
      · exact Int.gcd_dvd_right ..
    have listHeightLog : (h : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨g ^ 4 * h, fun i ↦ u i / h, ?_,
      mul_ne_zero (pow_ne_zero _ hg0) (by exact_mod_cast hpos.ne'), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hEvalEqZero, powIdentity_59]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, Int.mul_ediv_cancel' (hdvd i)]
    · exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hpos)
    · refine ⟨(h : ℚ)⁻¹ * r ^ 4 * t⁻¹, by simp [listHeightLog, hr, ht], ?_⟩
      have h2 : (2 ^ (m + 1)) • P = 2 • (2 ^ m) • P := by rw [pow_succ', mul_smul]
      rw [h2, elimInProof_170]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.cast_div (hdvd i) listHeightLog, hcast i, Int.cast_natCast]
      field_simp
    · intro p hp hPBound hsingImpl hpg
      have realInProof_45 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases realInProof_45.dvd_or_dvd hpg with h1 | h1
      · exact hgp p hp hPBound hsingImpl (realInProof_45.dvd_of_dvd_pow h1)
      · refine hN A B hD p hp hPBound ((2 ^ m) • P) (hsingImpl m) (w 0) (w 1) hw ⟨r, ?_⟩ ?_
        · rw [← hwr]; ext i; fin_cases i <;> rfl
        · rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl]
          exact h1

private lemma padicValNatEqZero_2 (hD : negCubicDiscr A B ≠ 0) (hF : XRepCondition) (hN : PrimeIsCoprimeCondition)
    (P : ShortWeierstrassPoint A B) (v : Fin 2 → ℤ) (hvImpl : IsCoprime (v 0) (v 1)) (s : ℚ) (hs : s ≠ 0)
    (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    Int.gcd ((corollariesInProof_6 A B)^[m] v 0) ((corollariesInProof_6 A B)^[m] v 1) ≠ 0 ∧
    Real.log ‖(corollariesInProof_6 A B)^[m] v‖ =
      Real.log (Int.gcd ((corollariesInProof_6 A B)^[m] v 0) ((corollariesInProof_6 A B)^[m] v 1) : ℝ) +
        ((2 ^ m) • P).naiveHeight ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ corollariesInProof_30 p ((2 ^ i) • P)) →
      padicValNat p (Int.gcd ((corollariesInProof_6 A B)^[m] v 0) ((corollariesInProof_6 A B)^[m] v 1)) = 0 := by
  obtain ⟨g, w, hEvalEqZero, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := gDivisibility_2 hD hF hN P v hvImpl s hs hvs m
  have hc : Int.gcd ((corollariesInProof_6 A B)^[m] v 0) ((corollariesInProof_6 A B)^[m] v 1) = g.natAbs := by
    rw [hEvalEqZero, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.mp hw, mul_one]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero hw
  rw [hc]
  refine ⟨Int.natAbs_ne_zero.mpr hg0, ?_, fun p hp hPBound hsingImpl ↦ padicValNat.eq_zero_of_not_dvd ?_⟩
  · rw [hEvalEqZero, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr hg0) (norm_ne_zero_iff.mpr hw0),
      naiveHeightEqLog _ w hw r hr hwr, Int.norm_eq_abs]
    simp
  · intro hdvd
    exact hgp p hp hPBound hsingImpl (Int.natCast_dvd.mpr hdvd)

private lemma logEqPadicValNat {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) (hp : ∀ p ∈ S, p.Prime) :
    Real.log n = ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun p hpS ↦ by rw [Nat.factorization_def n (hp p hpS)]
  · intro p hpS hpn
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpn (Nat.mem_primeFactors.mpr
      ⟨hp p hpS, hd, hn⟩)]
    simp

private lemma powIdentity_525 (j : ℕ) :
    ((4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 : ℕ) : ℝ) =
      (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 := by
  have hq : 1 ≤ 4 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hq]
  push_cast
  ring

private lemma logBound_105 (A B : ℤ) : Real.log 2 ≤ logCurveHeight A B :=
  Real.log_le_log two_pos (le_max_right _ _)

private lemma logLeMul_23 (A B : ℤ) :
    Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) ≤ 8 * logCurveHeight A B := by
  set X : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 with hX
  have hJImpl : logCurveHeight A B = Real.log X := rfl
  have h1 : |(A : ℝ) ^ 3| ≤ X := by
    rw [abs_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX2 : 2 ≤ X := le_max_right _ _
  have hM : ((4 * negCubicDiscr A B).natAbs : ℝ) ≤ 2 ^ 7 * X := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [negCubicDiscr]
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B : ℝ)]
  rcases eq_or_ne (4 * negCubicDiscr A B).natAbs 0 with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    have := logBound_105 A B
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hpos : (0 : ℝ) < (4 * negCubicDiscr A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  calc Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) ≤ Real.log (2 ^ 7 * X) := Real.log_le_log hpos hM
    _ = 7 * Real.log 2 + logCurveHeight A B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hJImpl]; push_cast; ring
    _ ≤ 8 * logCurveHeight A B := by linarith [logBound_105 A B]

private lemma logBound_38 (A B : ℤ) (j : ℕ) :
    Real.log ((4 ^ j).factorial : ℝ) ≤ 2 * 4 ^ j * j * logCurveHeight A B := by
  have hf : ((4 ^ j).factorial : ℝ) ≤ ((4 : ℝ) ^ j) ^ (4 ^ j) := by
    exact_mod_cast Nat.factorial_le_pow (4 ^ j)
  have hpos : (0 : ℝ) < (4 ^ j).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hJImpl := logBound_105 A B
  calc Real.log ((4 ^ j).factorial : ℝ) ≤ Real.log (((4 : ℝ) ^ j) ^ (4 ^ j)) :=
        Real.log_le_log hpos hf
    _ = 4 ^ j * j * (2 * Real.log 2) := by
      rw [Real.log_pow, Real.log_pow, h4]; push_cast; ring
    _ ≤ 4 ^ j * j * (2 * logCurveHeight A B) := by gcongr
    _ = 2 * 4 ^ j * j * logCurveHeight A B := by ring

private lemma notIsCoprimeZeroZeroHbb (C : ℝ) (hC : TendstoNaiveHeightCondition) (hF : XRepCondition)
    (hN : PrimeIsCoprimeCondition) (boundInProof_9 : LogDetCondition C) (hL : PrimeIsCoprimeCondition_4)
    (hNZ : MatrixDetCondition_17) (hDiv : PrimeMatrixCondition_9) :
    InjectiveXRepCondition (26 + 3 * C) := by
  intro A B hD j hj P hP hinj T hT
  choose v padicValNatInProof_4 s hs hvs using fun b ↦ mvPolynomialDistinct_5 (P b)
  have hv0Impl : ∀ b, v b ≠ 0 := fun b h0 ↦ not_isCoprime_zero_zero (by simpa [h0] using padicValNatInProof_4 b)
  have hnp : ∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1 := by
    intro b b' hbb' heq
    apply hbb'
    apply hinj
    obtain ⟨x, hx⟩ := xRepIdentity_3 (hP b)
    obtain ⟨x', hx'⟩ := xRepIdentity_3 (hP b')
    have e0 := congrFun (hvs b) 0
    have e1 := congrFun (hvs b) 1
    have e0Impl := congrFun (hvs b') 0
    have e1' := congrFun (hvs b') 1
    simp only [hx, hx', Pi.smul_apply, smul_eq_mul] at e0 e1 e0Impl e1'
    simp at e0 e1 e0Impl e1'
    have hq : ((v b 0 * v b' 1 : ℤ) : ℚ) = ((v b' 0 * v b 1 : ℤ) : ℚ) := by rw [heq]
    push_cast at hq
    rw [e0, e1, e0Impl, e1'] at hq
    have hxx : x = x' :=
      mul_left_cancel₀ (mul_ne_zero (hs b) (hs b')) (by linear_combination hq)
    show (P b).xRep = (P b').xRep
    rw [hx, hx', hxx]
  have key : ∀ m, j ≤ m →
      ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
        Real.log ((4 ^ j).factorial : ℝ) +
          3 * j * 4 ^ j * Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) +
          3 * j * 4 ^ j * C * logCurveHeight A B +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) := by
    intro m hjm
    have hcf := fun b ↦ padicValNatEqZero_2 hD hF hN (P b) (v b) (padicValNatInProof_4 b) (s b) (hs b) (hvs b) m
    set c : (Fin j → Fin 4) → ℕ :=
      fun b ↦ Int.gcd ((corollariesInProof_6 A B)^[m] (v b) 0) ((corollariesInProof_6 A B)^[m] (v b) 1) with hc
    have hdetImpl := hNZ A B hD j v hv0Impl hnp
    have hupImpl := boundInProof_9 A B hD j m v hjm hv0Impl
    have hlowImpl := fun p hp ↦ hL A B hD p hp j m v hjm padicValNatInProof_4 hdetImpl
    set ImpCongrRightData := (matrixInProof_161 A B j v).det with skelInProof_2
    set α : ℝ := ((4 : ℝ) ^ j - 1) / 4 ^ m with hα
    set nn : ℝ := (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 with hnn
    set N := ImpCongrRightData.natAbs with hXIdentity_2
    set M := (4 * negCubicDiscr A B).natAbs with hMdefImpl
    have hM0Impl : M ≠ 0 := by simp [M, hD]
    have inlInr : N ≠ 0 := Int.natAbs_ne_zero.mpr hdetImpl
    set S : Finset ℕ := N.primeFactors ∪ M.primeFactors ∪ T ∪
      Finset.univ.biUnion (fun b ↦ (c b).primeFactors) with hS
    have hSp : ∀ p ∈ S, p.Prime := by
      intro p hp
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ((h | h) | h) | ⟨b, h⟩
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
      · exact (hT p h).1
      · exact Nat.prime_of_mem_primeFactors h
    have hTS : T ⊆ S := fun p hp ↦ by simp [S, hp]
    have hGLeLamIdentity := logEqPadicValNat inlInr (fun p hp ↦ by simp [S, hp]) hSp
    have hMDivisibility_2 := logEqPadicValNat hM0Impl (fun p hp ↦ by simp [S, hp]) hSp
    have hlc : ∀ b, Real.log (c b) = ∑ p ∈ S, (padicValNat p (c b) : ℝ) * Real.log p :=
      fun b ↦ logEqPadicValNat (hcf b).1 (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hp⟩)) hSp
    have hcard : (Finset.univ : Finset (Fin j → Fin 4)).card = 4 ^ j := by simp
    have hordImpl : ∀ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) ≤ (padicValNat p N : ℝ) := by
      intro p hpS
      have hp := hSp p hpS
      have hM' : (0 : ℝ) ≤ 3 * j * 4 ^ j * (padicValNat p M : ℝ) := by positivity
      by_cases hpT : p ∈ T
      · obtain ⟨-, hPBound, hpD, hsingImpl⟩ := hT p hpT
        have hz : ∀ b, padicValNat p (c b) = 0 := fun b ↦ (hcf b).2.2 p hp hPBound (hsingImpl b)
        have hdivImpl := hDiv A B hD p hp hPBound hpD j hj v
        have := Fact.mk hp
        have he : 4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 ≤ padicValNat p N := by
          rw [← padicValNat_dvd_iff_le inlInr]
          have := Int.natAbs_dvd_natAbs.mpr hdivImpl
          simpa [Int.natAbs_pow] using this
        have heImpl : nn ≤ (padicValNat p N : ℝ) := by
          rw [hnn, ← powIdentity_525]; exact_mod_cast he
        simp only [hpT, ↓reduceIte, hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
        linarith
      · have h1 := hlowImpl p hp
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at h1
        simp only [hpT, ↓reduceIte, zero_add]
        have e1 : (padicValInt p ImpCongrRightData : ℝ) = padicValNat p N := rfl
        have e2 : (padicValInt p (4 * negCubicDiscr A B) : ℝ) = padicValNat p M := rfl
        rw [e1, e2] at h1
        push_cast at h1
        linarith
    have hLogEqLogNonneg_2 : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ ↦ Real.log_natCast_nonneg p
    have hsum := Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hordImpl p hp) (hLogEqLogNonneg_2 p hp)
    have E1Impl : ∑ p ∈ S, (if p ∈ T then nn else 0) * Real.log p = nn * ∑ p ∈ T, Real.log p := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, Finset.mul_sum]
    have E2 : ∑ p ∈ S, (∑ b, α * (padicValNat p (c b) : ℝ)) * Real.log p =
        ∑ b, α * Real.log (c b) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hlc b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have E3 : ∑ p ∈ S, (3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        3 * j * 4 ^ j * Real.log M := by
      rw [hMDivisibility_2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hsplit : ∑ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        nn * ∑ p ∈ T, Real.log p + ∑ b, α * Real.log (c b) - 3 * j * 4 ^ j * Real.log M := by
      rw [← E1Impl, ← E2, ← E3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit, ← hGLeLamIdentity] at hsum
    have hLogIdentity_113 : Real.log |(ImpCongrRightData : ℝ)| = Real.log N := by
      rw [hXIdentity_2, Nat.cast_natAbs, Int.cast_abs]
    have SubPairwiseCondition : ∑ b, (α * Real.log ‖(corollariesInProof_6 A B)^[m] (v b)‖ + 3 * j * C * logCurveHeight A B) =
        ∑ b, α * Real.log (c b) +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) +
          3 * j * 4 ^ j * C * logCurveHeight A B := by
      have hk : ∑ _b : Fin j → Fin 4, 3 * (j : ℝ) * C * logCurveHeight A B =
          3 * j * 4 ^ j * C * logCurveHeight A B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      rw [← hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(hcf b).2.1, hα]
      ring
    rw [hLogIdentity_113, SubPairwiseCondition] at hupImpl
    linarith
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin 4))
    fun b _ ↦ (hC A B hD (P b)).const_mul ((4 : ℝ) ^ j - 1)
  have hfin := ge_of_tendsto (hlim.const_add (Real.log ((4 ^ j).factorial : ℝ) +
      3 * j * 4 ^ j * Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) +
      3 * j * 4 ^ j * C * logCurveHeight A B)) (eventually_atTop.2 ⟨j, key⟩)
  rw [← Finset.mul_sum] at hfin
  have hM := logLeMul_23 A B
  have hM' : 3 * (j : ℝ) * 4 ^ j * Real.log ((4 * negCubicDiscr A B).natAbs : ℝ) ≤
      3 * j * 4 ^ j * (8 * logCurveHeight A B) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have hfactImpl := logBound_38 A B j
  linarith

theorem corollariesInProof_82 : XRepConditionCorollariesCondition := by
  intro hC hF _ hU hL hNZ hDiv hN
  have h := notIsCoprimeZeroZeroHbb _ hC hF hN hU hL hNZ hDiv
  have e : ((corollariesInProof_57 : ℕ) : ℝ) = 26 + 3 * (corollariesInProof_51 : ℝ) := by
    norm_num [corollariesInProof_57, corollariesInProof_51]
  rw [e]
  exact h

end Corollaries
