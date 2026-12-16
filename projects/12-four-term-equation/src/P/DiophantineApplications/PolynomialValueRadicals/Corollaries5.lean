module
public import P.DiophantineApplications.PolynomialValueRadicals.ArithmeticAbelianHeights
public import P.DiophantineApplications.PolynomialValueRadicals.LogBound

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def corollariesInProof_54 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (arithmeticAbelianHeights_7 e (H * H) * 2) ^ 4 + 1

theorem mulLeMulUnfoldLe {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    corollariesInProof_54 e H ≤ corollariesInProof_54 e' H' := by
  have hb := unfoldMulLeMulLe he (Nat.mul_le_mul hH hH)
  unfold corollariesInProof_54
  gcongr

theorem primrecInProof_5 : Primrec₂ corollariesInProof_54 := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hHH : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => arithmeticAbelianHeights_7 p.1 (p.2 * p.2) :=
    primrecInProof_10.comp Primrec.fst hHH
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (hpowImpl.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) hHH
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (arithmeticAbelianHeights_7 p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (hpowImpl.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (hpowImpl.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def evalDistinct_2 (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma evalDistinctIsHomogeneous (n : ℕ) (f : ℚ[X]) : (evalDistinct_2 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma mvPolynomialEqAeval_29 {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (evalDistinct_2 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), evalDistinct_2]
  simp [Algebra.smul_def]

private lemma evalDistinctEqRange (n : ℕ) (f : ℚ[X]) :
    evalDistinct_2 n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma evalDistinctLeAdd_2 (n : ℕ) (f : ℚ[X]) : (evalDistinct_2 n f).support.card ≤ n + 1 := by
  classical
  have hsub : (evalDistinct_2 n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [evalDistinctEqRange]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma evalDistinctIdentity_18 {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (evalDistinct_2 n f).coeff s := by
  rw [evalDistinctEqRange, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma aevalEqHomogeneousComponent {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (depInProof_135 : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, hzcImpl⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast depInProof_135
  · push_cast
    rw [hzcImpl, coeff_C_mul, hD]
    push_cast
    ring

private lemma coeffXPow {n k : ℕ} (hn : n ≤ k) : NatDegreeCoeffCondition_2 ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma mvPolynomialEqAeval_37 {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![evalDistinct_2 N p, evalDistinct_2 N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [mvPolynomialEqAeval_29 hp, mvPolynomialEqAeval_29 hq]

private lemma mulLeMax_10 {H h d K L N : ℝ} (hd : 0 < d) (hupImpl : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma heightLeFinrank_3 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![evalDistinct_2 N p, evalDistinct_2 N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![evalDistinct_2 N p, evalDistinct_2 N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (evalDistinctIsHomogeneous N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have hvImpl := mvPolynomialEqAeval_37 hp hq x
  rw [hvImpl] at h
  linarith

private lemma heightBound_16 {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have hvImpl := mvPolynomialEqAeval_37 hp hq x
  have hv' := congrFun hvImpl
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![evalDistinct_2 N p, evalDistinct_2 N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [hvImpl] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma mulLePow_100 {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma aevalMax_2 {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : NatDegreeCoeffCondition_2 P e H₀)
    (hQ : NatDegreeCoeffCondition_2 Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (arithmeticAbelianHeights_7 e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with hXIdentity_2
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, arithmeticAbelianHeights_7 e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have hcoefImpl : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![evalDistinct_2 N P, evalDistinct_2 N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact evalDistinctIdentity_18 (fun i => by simpa using hP.2 i) N s
    · exact evalDistinctIdentity_18 (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![evalDistinct_2 N P, evalDistinct_2 N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (evalDistinctLeAdd_2 N _).trans (by simp; omega)
  have hK₁ := logBound_310 ![evalDistinct_2 N P, evalDistinct_2 N Q] one_pos hcoefImpl hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, hLbImpl, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with inlInr | hNpos
    · refine ⟨0, by positivity, ?_⟩
      rw [inlInr]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, hPrimrec_14, hs₀⟩, ⟨m₁, hm₁, hPrimrec_6, hs₁⟩⟩ :=
      natDegreeEqAdd hpq hP hQ hNpos (coeffXPow le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, hPrimrec_9, hs₂⟩, ⟨m₃, hMulIdentity_18, hPrimrec_8, hs₃⟩⟩ :=
      natDegreeEqAdd hpq hP hQ hNpos (f := X ^ 0) (coeffXPow (Nat.zero_le _))
    have htargetInProof : arithmeticAbelianHeights_7 e H₀ * (1 + 1) = B := hB
    rw [htargetInProof] at hPrimrec_14 hs₀ hPrimrec_6 hs₁ hPrimrec_9 hs₂ hPrimrec_8 hs₃
    have depInProof_135 : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => evalDistinct_2 (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have hPowBound_150 : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact evalDistinctIdentity_18 (aevalEqHomogeneousComponent hs₀.2 (mulLePow_100 hPrimrec_6 hPrimrec_9 hPrimrec_8) depInProof_135 (by ring)) _ s
      · exact evalDistinctIdentity_18 (aevalEqHomogeneousComponent hs₁.2 (mulLePow_100 hPrimrec_14 hPrimrec_9 hPrimrec_8) depInProof_135 (by ring)) _ s
      · exact evalDistinctIdentity_18 (aevalEqHomogeneousComponent hs₂.2 (mulLePow_100 hPrimrec_14 hPrimrec_6 hPrimrec_8) depInProof_135 (by ring)) _ s
      · exact evalDistinctIdentity_18 (aevalEqHomogeneousComponent hs₃.2 (mulLePow_100 hPrimrec_14 hPrimrec_6 hPrimrec_9) depInProof_135 (by ring)) _ s
    have hSupportIdentity_9 : ∀ j, (A j).support.card ≤ e + 1 := fun j => (evalDistinctLeAdd_2 _ _).trans (by omega)
    have hK₂ := logBound_310 A (by positivity) hPowBound_150 hSupportIdentity_9 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      heightBound_16 hp hq (M := N - 1) (A := A) (fun a => evalDistinctIsHomogeneous _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1 + N = 2 * N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mvPolynomialEqAeval_29 hc₀, mvPolynomialEqAeval_29 he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mvPolynomialEqAeval_29 hc₁, mvPolynomialEqAeval_29 he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (mulLeMax_10 hd (heightLeFinrank_3 hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem aevalMax {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : PolynomialCondition_2 p e H)
    (hq : PolynomialCondition_2 q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      corollariesInProof_54 e H := by
  obtain ⟨mp, hmp, hPrimrec_15, realInProof_45⟩ := hp
  obtain ⟨mvPolynomialInProof_5, hmqImpl, hMvPolynomial_47, hAlgebraMapIdentity_19⟩ := hq
  have hc0 : ((mp * mvPolynomialInProof_5 : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have hNatDegreeStrictBound : (C ((mvPolynomialInProof_5 : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have hAddLeZ : NatDegreeCoeffCondition_2 (C ((mp * mvPolynomialInProof_5 : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ realInProof_45.1), fun i => ?_⟩
    obtain ⟨z, hz, hzcImpl⟩ := aevalEqHomogeneousComponent (D := mp * mvPolynomialInProof_5) realInProof_45.2 hMvPolynomial_47 le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact hzcImpl⟩
  have hAevalNePoint : NatDegreeCoeffCondition_2 (C ((mp * mvPolynomialInProof_5 : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hNatDegreeStrictBound ▸ hAlgebraMapIdentity_19.1), fun i => ?_⟩
    obtain ⟨z, hz, hzcImpl⟩ := aevalEqHomogeneousComponent (D := mp * mvPolynomialInProof_5) hAlgebraMapIdentity_19.2 hPrimrec_15 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact hzcImpl⟩
  have hu : IsUnit (C ((mp * mvPolynomialInProof_5 : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * mvPolynomialInProof_5 : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := aevalMax_2 ((isCoprime_mul_unit_left hu p q).mpr hpq) hAddLeZ hAevalNePoint F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end Corollaries
