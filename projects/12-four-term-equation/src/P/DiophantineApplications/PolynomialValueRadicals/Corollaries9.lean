module

public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries2
public import P.DiophantineApplications.PolynomialValueRadicals.HqLeTransLe
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries3
public import P.DiophantineApplications.PolynomialValueRadicals.HdHb
public import P.DiophantineApplications.PolynomialValueRadicals.AbcStatementLeB
import P.DiophantineApplications.PolynomialValueRadicals.UnfoldSum
import P.DiophantineApplications.PolynomialValueRadicals.HeightOneSpectrumAsIdeal
import P.DiophantineApplications.PolynomialValueRadicals.NegNeZeroOneNeZero

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def corollariesInProof_250 (e H : ℕ) : ℕ := e * (corollariesInProof_165 e H + 1)

def corollariesInProof_254 (e H : ℕ) : ℕ := 2 * (((corollariesInProof_165 e H + 1) * (2 * H) ^ corollariesInProof_165 e H) ^ e) ^ 2

def corollariesInProof_91 (e H n : ℕ) : ℕ := (n + 1) * (corollariesInProof_250 e H + 1)

def corollariesInProof_36 (e H _n : ℕ) : ℕ :=
  (e + 2) * corollariesInProof_54 (corollariesInProof_250 e H) (corollariesInProof_254 e H) + corollariesInProof_254 e H * (H * corollariesInProof_96 e H) ^ e + 1

private theorem primrecInProof_17 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecInProof_73 : Primrec₂ corollariesInProof_250 :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (primrecInProof_16.comp Primrec.fst Primrec.snd)) :)

private theorem primrecInProof_80 : Primrec₂ corollariesInProof_254 := by
  have hS : Primrec fun p : ℕ × ℕ => corollariesInProof_165 p.1 p.2 := primrecInProof_16.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (corollariesInProof_165 p.1 p.2 + 1) * (2 * p.2) ^ corollariesInProof_165 p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (primrecInProof_17.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (primrecInProof_17.comp (primrecInProof_17.comp hb Primrec.fst) (Primrec.const 2))

theorem primrecGt_5 : Primrec (fun t : ℕ × ℕ × ℕ => corollariesInProof_91 t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => corollariesInProof_250 t.1 t.2.1 :=
    primrecInProof_73.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem primrecGt_4 : Primrec (fun t : ℕ × ℕ × ℕ => corollariesInProof_36 t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => corollariesInProof_254 t.1 t.2.1 := primrecInProof_80.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => corollariesInProof_54 (corollariesInProof_250 t.1 t.2.1) (corollariesInProof_254 t.1 t.2.1) :=
    primrecInProof_5.comp (primrecInProof_73.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * corollariesInProof_96 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (primrecInProof_6.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (primrecInProof_17.comp hQ Primrec.fst)))

private theorem valueNonneg_40 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ heightOneSpectrumValuation f x := by
  unfold heightOneSpectrumValuation
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem polynomialCondition_7 : PolynomialCondition_2 (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem PolynomialCondition_2.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : PolynomialCondition_2 P e H) (hQ : PolynomialCondition_2 Q e' H') :
    PolynomialCondition_2 (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, hCastRingHomNeMapZero, hz⟩ := hP
  obtain ⟨m', hm', hHmHz, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul hCastRingHomNeMapZero hHmHz
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem PolynomialCondition_2.pow' {P : ℚ[X]} {e H : ℕ} (hP : PolynomialCondition_2 P e H) (k : ℕ) :
    PolynomialCondition_2 (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, hCastRingHomNeMapZero, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (hCastRingHomNeMapZero.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem PolynomialCondition_2.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : PolynomialCondition_2 P e H) (hQ : PolynomialCondition_2 Q e H') :
    PolynomialCondition_2 (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, hCastRingHomNeMapZero, hz⟩ := hP
  obtain ⟨m', hm', hHmHz, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.polynomialNatAbs (m' : ℤ)).intermediateFieldGt (hz'.polynomialNatAbs (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem PolynomialCondition_2.prodMemCard {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s, PolynomialCondition_2 (P i) D K) :
    PolynomialCondition_2 (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using polynomialCondition_7
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem mulLeAdd_66 {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (hValueNonneg : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (hmainImpl : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have hidImpl : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have heImpl : e = r + 1 - m := by linarith
    subst heImpl
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg hValueNonneg.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem polynomialMembership_7 {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, PolynomialCondition_2 (X - Polynomial.C i) 1 H)
    (hcs : PolynomialCondition_2 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : LogarithmicRadicalCondition_2 F (1 / ((corollariesInProof_91 e H n : ℝ) + 1)) B) :
    AevalNatDegreeCondition F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + corollariesInProof_36 e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with eNNReal_17
  have hdegImpl : f.natDegree = l.card := by
    rw [eNNReal_17, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hPowIdentity_24
  have hε : 0 < ε := by positivity
  have hValueNonneg : (0 : ℝ) ≤ 1 / ((corollariesInProof_91 e H n : ℝ) + 1) := by positivity
  have hLogIdentity_3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := corollariesInProof_250 e H with hCastSuccIdentity
  set S := corollariesInProof_165 e H with hS
  set existsSingle := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set addSubgroupInProof_2 := corollariesInProof_54 Dg (corollariesInProof_254 e H) with hCr
  set Q := corollariesInProof_96 e H with hQ
  have hK2 : corollariesInProof_254 e H = 2 * existsSingle * existsSingle := by rw [hKA, hS]; unfold corollariesInProof_254; ring
  have hsC : (corollariesInProof_36 e H n : ℝ) = ((e : ℝ) + 2) * addSubgroupInProof_2 + (corollariesInProof_254 e H : ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold corollariesInProof_36
    push_cast
    ring
  have hLeMaxRightIdentity_2 : (0 : ℝ) ≤ addSubgroupInProof_2 := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := negNeZeroOneNeZero F _ B hValueNonneg hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (valueNonneg_2 x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * addSubgroupInProof_2 + (corollariesInProof_254 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [hdegImpl, hsC]
    linarith [valueNonneg_40 f x]
  · have expInProof_149 : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, hCastRingHomNeMapZero, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have rEqZero : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdegImpl; omega
    obtain ⟨a, d, hdisj, hDegreeLeMul, hNeInProof, hFinrankEqBy_6, hexpImpl⟩ := polynomialIdentity_62 hn2 hle hs
    have hExistsSingleEqOneLeIffNeZero : 1 ≤ existsSingle := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        PolynomialCondition_2 (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg existsSingle := by
      intro k hk
      have hprodImpl := PolynomialCondition_2.prodMemCard (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine hprodImpl.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [hCastSuccIdentity]; unfold corollariesInProof_250; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have hA0Impl := hfac a fun i hi => by have := hexpImpl i hi; omega
    have hD0 := hfac d fun i hi => by have := hexpImpl i hi; omega
    have submoduleSpanInProof_53 : PolynomialCondition_2 E Dg (corollariesInProof_254 e H) := by rw [hK2]; exact hA0Impl.sub' hD0
    have hKle : existsSingle ≤ corollariesInProof_254 e H := by rw [hK2]; nlinarith
    have hAs := hA0Impl.mono le_rfl hKle
    have hDs := hD0.mono le_rfl hKle
    have hOne : PolynomialCondition_2 (1 : ℚ[X]) Dg (corollariesInProof_254 e H) := polynomialCondition_7.mono (Nat.zero_le _) (by omega)
    have factorialInProof_189 : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := hA0Impl
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have hAevalDistinct_2 : E ≠ 0 := sub_ne_zero.mpr hNeInProof
    obtain ⟨NE, hPrimrec_10, hPrimrec_7, intermediateFieldInProof_132⟩ := submoduleSpanInProof_53.valuationLeOne_31
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [eNNReal_17, ← this]
      ring
    have hgs : ∀ i ∈ l, PolynomialCondition_2 (g i) e Q := fun i hi =>
      polynomialCondition_3 rEqZero ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! hEqInProof_56 primrecInProof_94 primrecInProof_96 hNX using fun i (hi : i ∈ l) => (hs i hi).valuationLeOne_31
    choose! RelativeInequalityAtValuation_2 primrecInProof_95 primrecInProof_97 hUnivGtGood_2 using fun i (hi : i ∈ l) => (hgs i hi).valuationLeOne_31
    set n₀ : ℕ := NE * ∏ i ∈ l, (hEqInProof_56 i * RelativeInequalityAtValuation_2 i) with primrecInProof_92
    have hn₀ : n₀ ≠ 0 := mul_ne_zero hPrimrec_10.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (primrecInProof_94 i hi).ne' (primrecInProof_95 i hi).ne')
    have hCorollariesEqBy_4 : n₀ ≤ corollariesInProof_254 e H * (H * Q) ^ e := by
      have hAevalIdentity_37 : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (primrecInProof_94 i hi) (primrecInProof_95 i hi)).trans (Nat.mul_le_mul (primrecInProof_96 i hi) (primrecInProof_97 i hi))
      refine Nat.mul_le_mul hPrimrec_7 ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (primrecInProof_96 i hi) (primrecInProof_97 i hi)).trans (Nat.pow_le_pow_right hAevalIdentity_37 hle))
    have hm2Impl : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast hFinrankEqBy_6
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have hLeMaxLeftIdentity_4 : LogarithmicRadicalCondition_2 F (ε / (A.natDegree + 1)) B := by
      refine logarithmicRadicalMulNegOfPosOfNeg hValueNonneg ?_ hB
      rw [hPowIdentity_24, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast factorialInProof_189
      have boundedDegree_140 : (corollariesInProof_91 e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold corollariesInProof_91
        push_cast
        ring
      rw [boundedDegree_140]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hLogLeAdd_2 : Real.log n₀ ≤ corollariesInProof_254 e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((corollariesInProof_254 e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast hCorollariesEqBy_4
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * addSubgroupInProof_2 ≤ e * addSubgroupInProof_2 := mul_le_mul_of_nonneg_right (by linarith) hLeMaxRightIdentity_2
    have hAddSubgroupIdentity_11 : (e : ℝ) * addSubgroupInProof_2 + 2 * addSubgroupInProof_2 = ((e : ℝ) + 2) * addSubgroupInProof_2 := by ring
    intro x hfx
    rw [hdegImpl, hsC]
    have hh := valueNonneg_2 x
    have hT := valueNonneg_40 f x
    have hMatrixIdentity_4 : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases hEx : aeval x E = 0
    ·
      have hxH := hqLeTransLe hAevalDistinct_2 submoduleSpanInProof_53 F x hEx
      have hB' := negNeZeroOneNeZero F _ B (div_nonneg hε.le hR1.le) hLeMaxLeftIdentity_4
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * addSubgroupInProof_2 :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (corollariesInProof_254 e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have hRingOfIntegersIdentity : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [hRingOfIntegersIdentity]
      linarith
    ·
      have hlinImpl : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have hEvalIdentity_20 : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (hlinImpl i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hEvalIdentity_20 i hi)
      have hDx : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hEvalIdentity_20 i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx hDx
      have hy1 : y ≠ 1 := by
        intro h
        apply hEx
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq hDx).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v hvImpl
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, hE1, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have honeImpl : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : hEqInProof_56 i * RelativeInequalityAtValuation_2 i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have hgleImpl := hUnivGtGood_2 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [hlinImpl i hi, map_mul]
          exact mul_le_of_le_one_right' hgleImpl
        have algebraMapInProof_153 : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, honeImpl i hi, one_pow]
        have rationalInProof_3 : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, honeImpl i hi, one_pow]
        have hdescInProof_2 : v.valuation F (aeval x E) = 1 :=
          le_antisymm (intermediateFieldInProof_132 F x v (hdvd _ (dvd_mul_right _ _)) hx1) hE1
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, algebraMapInProof_153, rationalInProof_3, div_one]
        have hValuationIdentity_37 : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one hDx, ← map_sub, ← hE, map_div₀, hdescInProof_2, rationalInProof_3, div_one]
        rcases hvImpl with hvImpl | hvImpl
        · exact hvImpl hvy
        · exact hvImpl hValuationIdentity_37
      have hFinrankEqSubmodule : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (heightOneSpectrumLtValuation x).union (heightOneSpectrumStrictBound hfx)
      have hfin2 : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (heightOneSpectrumStrictBound hEx).union (heightOneSpectrumMemAsIdeal_2 hn₀)
      have step1Impl := heightOneSpectrumBound_2 hFinrankEqSubmodule hfin2 hsub
      have step2Impl := heightOneSpectrumBound_2 (heightOneSpectrumStrictBound hEx)
        (heightOneSpectrumMemAsIdeal_2 hn₀) (fun v h => h)
      have hSumMemRange := heightOneSpectrumAsIdeal F n₀ hn₀
      have hLogarithmicRadicalEqBy : logarithmicRadical y ≤ heightOneSpectrumValuation f x + sumInProof_2 (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (step1Impl.trans (add_le_add le_rfl step2Impl)) hd
        unfold logarithmicRadical heightOneSpectrumValuation sumInProof_2
        simp only [add_div] at this
        linarith
      have hTensorProductEqAlgebraMap := unfoldSum F (aeval x E) hEx
      have idealSpan_49 := aevalMax isCoprime_one_right submoduleSpanInProof_53 hOne F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at idealSpan_49
      have hyh := aevalMax hcop hAs hDs F x
      rw [← hDegreeLeMul, max_self] at hyh
      have hCompInProof_11 := hLeMaxLeftIdentity_4 y hy0 hy1
      have hmainImpl : (A.natDegree : ℝ) * ht x - addSubgroupInProof_2 ≤ (1 + ε / (A.natDegree + 1)) *
          (heightOneSpectrumValuation f x + (E.natDegree : ℝ) * ht x + addSubgroupInProof_2 + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp idealSpan_49).2
        calc (A.natDegree : ℝ) * ht x - addSubgroupInProof_2 ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (logarithmicRadical y + B)   := hCompInProof_11
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := mulLeAdd_66 heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh hLeMaxRightIdentity_2 hmainImpl
      have heC : (0 : ℝ) ≤ (e : ℝ) * addSubgroupInProof_2 := by positivity
      linarith

end Corollaries
