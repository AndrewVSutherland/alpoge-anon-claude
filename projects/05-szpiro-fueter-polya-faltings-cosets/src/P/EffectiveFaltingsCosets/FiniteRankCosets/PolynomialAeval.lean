module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.LawHeven

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_4
open MvPolynomial CorollariesLogCotangentCondition_4

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : LawMvPolynomialExistsPointFixingData law V)

variable {c}

private theorem factorialGt_8 {α β : V → V} {D : ℕ} (hα : MvPolynomialTotalDegreeCondition_24 c α D)
    (hβ : MvPolynomialTotalDegreeCondition_24 c β D) :
    MvPolynomialTotalDegreeCondition_24 c (fun v => α v - β v) ((factorialInProof_35 law + 2) * D) := by
  simpa using hα.intermediateFieldGt hβ

private theorem factorialGt_5 {P : V → V} {d : ℕ} (hP : MvPolynomialTotalDegreeCondition_24 c P d) :
    MvPolynomialTotalDegreeCondition_24 c (fun _ => 0) ((factorialInProof_35 law + 2) * d) := by
  simpa using factorialGt_8 hP hP

private theorem mLtFactorial {P : V → V} {d : ℕ} (hP : MvPolynomialTotalDegreeCondition_24 c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      MvPolynomialTotalDegreeCondition_24 c (fun v => m • P v) ((factorialInProof_35 law + 2) ^ (4 * t + 1) * d) := by
  set E := factorialInProof_35 law + 2
  have hE1 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using factorialGt_5 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have hdA : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have hEAImpl : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right hE1 (show 1 ≤ 4 * t + 1 by omega))
    have hMulLeExp_5 : A ≤ E * A := Nat.le_mul_of_pos_left A hE1
    have hpowImpl : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have hZImpl := (factorialGt_5 hP).mono hEAImpl
    have hneg : MvPolynomialTotalDegreeCondition_24 c (fun v => -(k • P v)) (E * A) := by
      simpa using factorialGt_8 hZImpl hK
    have heven : MvPolynomialTotalDegreeCondition_24 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := factorialGt_8 (hK.mono hMulLeExp_5) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have zModCastHom_3 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hE1 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [hpowImpl]; exact heven.mono zModCastHom_3
    · have hMulEqMono : MvPolynomialTotalDegreeCondition_24 c (fun v => -P v) (E * A) := by
        simpa using factorialGt_8 hZImpl (hP.mono hdA)
      have h := factorialGt_8 heven (hMulEqMono.mono (Nat.le_mul_of_pos_left _ hE1))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, hpowImpl]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hE1 (by norm_num))

private theorem factorialGt_9 {P : V → V} {d : ℕ} (hP : MvPolynomialTotalDegreeCondition_24 c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    MvPolynomialTotalDegreeCondition_24 c (fun v => a • P v) ((factorialInProof_35 law + 2) ^ (4 * s + 2) * d) := by
  have hE1 : 0 < factorialInProof_35 law + 2 := by omega
  have hpowImpl : (factorialInProof_35 law + 2) ^ (4 * s + 2) * d =
      (factorialInProof_35 law + 2) * ((factorialInProof_35 law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := mLtFactorial hP s m hm
    simp only [natCast_zsmul]
    rw [hpowImpl]
    exact h.mono (Nat.le_mul_of_pos_left _ hE1)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := mLtFactorial hP s m hm
    have hZImpl := (factorialGt_5 hP).mono (Nat.mul_le_mul_right d
      (show factorialInProof_35 law + 2 ≤ (factorialInProof_35 law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right hE1 (show 1 ≤ 4 * s + 1 by omega)))
    rw [hpowImpl]
    simpa using factorialGt_8 hZImpl h

private theorem rangeBound_42 {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, MvPolynomialTotalDegreeCondition_24 c (f i) D) →
      MvPolynomialTotalDegreeCondition_24 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((factorialInProof_35 law + 2) ^ (3 * n) * D) := by
  set E := factorialInProof_35 law + 2
  have hE1 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have hZImpl := factorialGt_5 (hf 0 (by omega))
    have hneg : MvPolynomialTotalDegreeCondition_24 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        factorialGt_8 hZImpl ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D hE1))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right hE1 (by omega))
    have hB2 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hE1 (by omega))
    have h := factorialGt_8 (hS.mono hB1) (hneg.mono hB2)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem polynomialAeval_3 {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (hcoefImpl : ∀ i, |φ.coeff i| < 2 ^ s) :
    MvPolynomialTotalDegreeCondition_24 c ⇑(Polynomial.aeval π φ)
      ((factorialInProof_35 law + 2) ^ (3 * K + 2) * q ^ K * ((factorialInProof_35 law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have htermImpl : ∀ i ≤ K, MvPolynomialTotalDegreeCondition_24 c (fun v => φ.coeff i • (π ^ i) v)
      ((factorialInProof_35 law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    factorialGt_9 ((keySucc_2 c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (hcoefImpl i)
  have hsum := rangeBound_42 (f := fun i v => φ.coeff i • (π ^ i) v) K htermImpl
  have hfunImpl : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hfunImpl]
  refine hsum.mono (le_of_eq ?_)
  generalize factorialInProof_35 law + 2 = E
  rw [← pow_mul]
  ring

end Corollaries.LogCotangent.GPointConditionCondition_4
