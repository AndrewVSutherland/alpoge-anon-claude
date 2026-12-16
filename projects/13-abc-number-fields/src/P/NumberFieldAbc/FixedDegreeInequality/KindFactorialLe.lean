import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.FixedDegreeInequality.First
import P.NumberFieldAbc.FixedDegreeInequality.FinsuppLeCard
import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition

namespace Arithmetic.FixedDegree.KindCardBoolTheory
open Fintype (card)

abbrev EquivPermCarrier (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def EquivPermCarrier.kindInProof {s r W : ℕ} (c : EquivPermCarrier s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def EquivPermCarrier.kind {s r W : ℕ} (c : EquivPermCarrier s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.kindInProof c.2.2.2.1 = 0 then 2 else c.1

def EquivPermCarrier.cNePolynomial {s r W : ℕ} (c : EquivPermCarrier s r W) : DepTauCardDepData (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.kindInProof, c.2.2.2.1⟩

theorem EquivPermCarrier.isLtKind {s r W : ℕ} (c : EquivPermCarrier s r W) : c.cNePolynomial.ShiftCondition W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [cNePolynomial, kindInProof]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [cNePolynomial, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [kindInProof, h]
  · simp only [cNePolynomial, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem cardEqFactorial (s r W : ℕ) :
    card (EquivPermCarrier s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [EquivPermCarrier, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem mulLePow_49 (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem cardLePow_30 {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (EquivPermCarrier s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [cardEqFactorial]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have permInProof_11 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have h6Impl : 6 * K ≤ A ^ (2 * K - 2) :=
      (mulLePow_49 K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase permInProof_11)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ h6Impl
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end Arithmetic.FixedDegree.KindCardBoolTheory

namespace Arithmetic.FixedDegree
open Fintype (card)

namespace CardShiftConditionCondition

private def cardIffValuationIdentity {s r W : ℕ} (c : KindCardBoolTheory.EquivPermCarrier s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem filterIdentity_2 {s r W : ℕ} (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (hκ : κ.ShiftCondition W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : KindCardBoolTheory.EquivPermCarrier s r W, c.cNePolynomial = κ ∧ cardIffValuationIdentity c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have hexpImpl : KindCardBoolTheory.EquivPermCarrier.kindInProof
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : KindCardBoolTheory.EquivPermCarrier s r W) = κ.e := by
      funext l
      simp only [KindCardBoolTheory.EquivPermCarrier.kindInProof]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [KindCardBoolTheory.EquivPermCarrier.cNePolynomial, KindCardBoolTheory.EquivPermCarrier.kind, hexpImpl]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [cardIffValuationIdentity]

end CardShiftConditionCondition

theorem filterIdentity_11 : CardShiftConditionCondition := by
  intro s r K W hs hK hW
  refine ⟨KindCardBoolTheory.EquivPermCarrier s r W, inferInstance, KindCardBoolTheory.EquivPermCarrier.cNePolynomial,
    CardShiftConditionCondition.cardIffValuationIdentity, KindCardBoolTheory.cardLePow_30 hs hK hW,
    KindCardBoolTheory.EquivPermCarrier.isLtKind, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := CardShiftConditionCondition.filterIdentity_2 κ hκ τ
  exact ⟨c, hc, hτ⟩

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.RelativeForm NumberField Module
open AbcStatement (ht)

private theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfInProof_2
  positivity

private theorem heightNonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ heightImpl c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold heightImpl
  linarith

private theorem powBoundInProof_779 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ arithmeticInProof 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = arithmeticInProof 0 b := by simp only [arithmeticInProof]; ring

private theorem leRflIterateOneLe (hF : MonotoneConditionCondition) (b : ℕ) : arithmeticInProof 0 b ≤ existsLogCard 0 2 b := by
  have h := ((hF 0).2.2 (arithmeticInProof 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem powBoundInProof_906 (hF : MonotoneConditionCondition) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ existsLogCard 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ arithmeticInProof 0 g := powBoundInProof_779 g
    _ ≤ existsLogCard 0 2 g := leRflIterateOneLe hF g

theorem powBoundValueNonneg : ArithmeticFixedDegreeCondition_21 := by
  intro hF F _ _ K W g γ _ c J hK hW hJImpl
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (existsLogCard 0 2 g : ℝ) := by
    exact_mod_cast powBoundInProof_906 hF hK hW
  have he := valueNonneg_47 F
  have hh := heightNonneg c
  have hL : (0 : ℝ) ≤ (existsLogCard 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * cfInProof_2 F
      ≤ (existsLogCard 0 2 g : ℝ) * cfInProof_2 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := hJImpl

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree

theorem keyMatrix_2 : NumberFieldMatrixCondition_11 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => CardConditionLenConditionCondition.primeAlgebraicNumbers.keyMatrix_3 hs hx hV hX

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace NumberFieldFinitePlaceCondition_12

theorem mvPolynomialIdentity_31 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = derivationInProof_2 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, derivationInProof_2]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [derivationInProof_2]

theorem pderivEqAeval_2 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end NumberFieldFinitePlaceCondition_12

open NumberFieldFinitePlaceCondition_12 in
theorem elimEval : NumberFieldFinitePlaceCondition_12 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isIntegralInProof_181, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [evalEqZero_4, Option.elim]
    rw [mvPolynomialIdentity_31]
    exact isIntegralInProof_181.zero i
  · simp only [evalEqZero_4, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixInProof_153]
      field_simp [isIntegralInProof_181.ne_zero l]
    simp_rw [hcol, pderivEqAeval_2, mvPolynomialIdentity_31, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := isIntegralInProof_181.tangent b i
    calc ∑ l, derivationInProof_2 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, derivationInProof_2 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

private theorem powBoundInProof_762 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem unfoldGcongrLe (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialInProof_16
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lLtFinrankBound (d n L : ℕ) : L < finrankBound_11 d n L := by
  unfold finrankBound_11 factorialInProof_16
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem powBoundInProof_663 (stepsInProof : ArithmeticFixedDegreeCondition_36) (d L : ℕ) :
    (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (stepsInProof d L)

private theorem finrankBoundLePow (powLePowRight_3 : ArithmeticFixedDegreeCondition_28) (stepsInProof : ArithmeticFixedDegreeCondition_36) (n d L : ℕ) :
    finrankBound_23 d n 0 L ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) := by
  have h : finrankBound_23 d n 0 L ≤ arithmeticFixedDegree_5 d L := by
    rw [finrankBound_23]
    exact powLePowRight_3 d _ _ (powBoundInProof_762 (Nat.le_add_right L (8 * (d + 3))))
  calc finrankBound_23 d n 0 L ≤ arithmeticFixedDegree_5 d L + 2 := by omega
    _ ≤ (arithmeticFixedDegree_5 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := stepsInProof d L

private theorem mulLeR_2 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have hclosedInProof : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem powBoundSucc : FactorialConditionCondition_3 := by
  intro powLePowRight_3 stepsInProof d n s
  induction s with
  | zero =>
    intro L
    have h := lLtFinrankBound d n (L + (0 + 1) * arithmeticFixedDegree_3 d)
    exact (finrankBoundLePow powLePowRight_3 stepsInProof n d L).trans (powBoundInProof_762 (by omega))
  | succ s ih =>
    intro L
    have dualInProof_77 : L + arithmeticFixedDegree_3 d + (s + 1) * arithmeticFixedDegree_3 d = L + (s + 1 + 1) * arithmeticFixedDegree_3 d := by
      ring
    have hAddIdentity_69 := ih (L + arithmeticFixedDegree_3 d)
    rw [dualInProof_77] at hAddIdentity_69
    have argumentInProof_4 : L + arithmeticFixedDegree_3 d ≤ L + (s + 1 + 1) * arithmeticFixedDegree_3 d := by nlinarith
    have hRootHzero_2 := lLtFinrankBound d n (L + (s + 1 + 1) * arithmeticFixedDegree_3 d)
    rw [finrankBound_23]
    exact mulLeR_2 (powBoundInProof_762 (unfoldGcongrLe d n (by omega)))
      ((powBoundInProof_663 stepsInProof d L).trans (powBoundInProof_762 (by omega))) hAddIdentity_69

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree

private theorem powLeFactorial_5 (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem powBoundInProof_905 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem dLeFactorial (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem powBoundInProof_794 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem unfoldFinrankBound : FinrankBoundFactorialCondition := by
  intro d n hd
  unfold finrankBound_11 factorialInProof_16 Arithmetic.One.factorialInProof_3 arithmeticFixedDegree_3
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have hD3EqAdd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((powLeFactorial_5 d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (dLeFactorial d n).trans (by gcongr)
  exact powBoundInProof_794 d n _ _ _ _ hf hD3EqAdd (powBoundInProof_905 _ (by omega)) hB hC

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm

namespace ArithmeticFixedDegreeCondition_44

theorem boundedDegree {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end ArithmeticFixedDegreeCondition_44

theorem boundedDegree_36 : ArithmeticFixedDegreeCondition_44 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => ArithmeticFixedDegreeCondition_44.boundedDegree hg (h.2.1 i),
    fun i => ArithmeticFixedDegreeCondition_44.boundedDegree hg (h.2.2 i)⟩

end Arithmetic.FixedDegree
