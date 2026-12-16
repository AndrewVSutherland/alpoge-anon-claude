module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.CorollariesLogCotangentCondition4Gen
public import P.EffectiveFaltingsCosets.FiniteRankCosets.LawHeven

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_5
open MvPolynomial CorollariesLogCotangentCondition_4

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : LawMvPolynomialExistsPointFixingData law V}

theorem factorialGt_8 {α β : V → V} {D : ℕ} (hα : MvPolynomialTotalDegreeCondition_24 c α D)
    (hβ : MvPolynomialTotalDegreeCondition_24 c β D) : MvPolynomialTotalDegreeCondition_24 c (fun v => α v - β v) ((factorialInProof_35 law + 2) * D) := by
  simpa using hα.intermediateFieldGt hβ

theorem factorialGt_5 {P : V → V} {d : ℕ} (hP : MvPolynomialTotalDegreeCondition_24 c P d) :
    MvPolynomialTotalDegreeCondition_24 c (fun _ => 0) ((factorialInProof_35 law + 2) * d) := by
  simpa using factorialGt_8 hP hP

theorem mLtFactorial {P : V → V} {d : ℕ} (hP : MvPolynomialTotalDegreeCondition_24 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → MvPolynomialTotalDegreeCondition_24 c (fun v => m • P v) ((factorialInProof_35 law + 2) ^ (4 * t + 1) * d) := by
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
    have hneg : MvPolynomialTotalDegreeCondition_24 c (fun v => -(k • P v)) (E * A) := by simpa using factorialGt_8 hZImpl hK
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

theorem factorialGt_10 {m : ℕ} (hm : m ≠ 0) :
    MvPolynomialTotalDegreeCondition_24 c (fun v : V => m • v) ((factorialInProof_35 law + 2) ^ 5 * m ^ (4 * (factorialInProof_35 law + 2))) := by
  set E := factorialInProof_35 law + 2
  have h := mLtFactorial (neZeroInProof_11 c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have differentiableOnEqExp : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ differentiableOnEqExp

theorem ncardLeB_2 {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, htsImpl, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t htsImpl
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem ncardLeFactorial (c : LawMvPolynomialExistsPointFixingData law V) (hdegImpl : IntermediateFieldAdjoinCondition_9) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (factorialInProof_35 law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := cardLePow_11 c hdegImpl (W : Set V)
  set E := factorialInProof_35 law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => ncardLeB_2 fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : MvPolynomialTotalDegreeCondition_24 c α (E ^ 5 * m ^ (4 * E)) := factorialGt_10 hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have himgImpl : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro hvImpl
      obtain ⟨w', hw', hmw⟩ := hW m hm v hvImpl
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [himgImpl]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end Corollaries.LogCotangent.GPointConditionCondition_5
