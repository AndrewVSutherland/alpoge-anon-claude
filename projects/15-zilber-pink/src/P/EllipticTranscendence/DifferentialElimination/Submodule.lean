import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.ModelSpecCondition
import P.EllipticTranscendence.DifferentialElimination.VarsCore

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory

open MvPolynomial IsogenyEstimates.G IsogenyEstimates.E

theorem addLeTotalDegree_13 (f g : MvPolynomialCarrier_2) : l1InProof_2 (f + g) ≤ l1InProof_2 f + l1InProof_2 g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := sumBoundTotalDegreeFinsetSum (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem unfoldSupportNegEq_2 (f : MvPolynomialCarrier_2) : l1InProof_2 (-f) = l1InProof_2 f := by
  unfold l1InProof_2
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem subLeTotalDegree (f g : MvPolynomialCarrier_2) : l1InProof_2 (f - g) ≤ l1InProof_2 f + l1InProof_2 g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := addLeTotalDegree_13 f (-g)
  rw [← sub_eq_add_neg, unfoldSupportNegEq_2, totalDegree_neg] at h
  exact h

theorem powLeTotalDegree (f : MvPolynomialCarrier_2) (n : ℕ) : l1InProof_2 (f ^ n) ≤ l1InProof_2 f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold l1InProof_2
    rw [show (1 : MvPolynomialCarrier_2) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := totalDegreeMul_2 (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem natAbsBound_19 (a : ℤ) : l1InProof_2 (C a : MvPolynomialCarrier_2) ≤ a.natAbs := by
  classical
  unfold l1InProof_2
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem oneBound_479 (i : Fin 10) : l1InProof_2 (X i : MvPolynomialCarrier_2) ≤ 1 := by
  classical
  unfold l1InProof_2
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem mulLeNatAbs (a : ℤ) (f : MvPolynomialCarrier_2) : l1InProof_2 (C a * f) ≤ a.natAbs * l1InProof_2 f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := totalDegreeMul_2 (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (natAbsBound_19 a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem totalDegreeBound_37 : l1InProof_2 mvPolynomialInProof_180 ≤ 2 ∧ mvPolynomialInProof_180.totalDegree ≤ 1 := by
  unfold mvPolynomialInProof_180
  have h := subLeTotalDegree (mvPolynomialInProof_173 0) (mvPolynomialInProof_74 0)
  have h1 := oneBound_479 (Fin.natAdd 5 (0 : Fin 5))
  have h2 := oneBound_479 (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [mvPolynomialInProof_173, mvPolynomialInProof_74] at *; omega
  · simp [mvPolynomialInProof_173, mvPolynomialInProof_74, totalDegree_X]

theorem bindBound_4 (g : Y) : l1InProof_2 (bind₁ mvPolynomialInProof_74 g) ≤ l1InProof_2 g ∧
    (bind₁ mvPolynomialInProof_74 g).totalDegree ≤ g.totalDegree := by
  have h := lamBind (Fin 5) (Fin 10) g mvPolynomialInProof_74
  refine ⟨?_, h.2 (fun i => by simp [mvPolynomialInProof_74, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => oneBound_479 _)
  simpa using this

theorem sumLeCard_31 {ι : Type} (s : Finset ι) (f : ι → MvPolynomialCarrier_2) (B D : ℕ)
    (hB : ∀ i ∈ s, l1InProof_2 (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    l1InProof_2 (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := sumBoundTotalDegreeFinsetSum (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, l1InProof_2 (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def submoduleInProof_49 (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem submoduleBound_110 (μ : ℕ) (i : Fin 5) : l1InProof_2 (mvPolynomialInProof_156 μ i) ≤ (μ + 2) * submoduleInProof_49 μ ∧
    (mvPolynomialInProof_156 μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have htermImpl : ∀ j ∈ Finset.range (μ + 1),
      l1InProof_2 (((μ.factorial / j.factorial : ℕ) : MvPolynomialCarrier_2) * bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i)) *
        (mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) ^ j) ≤ submoduleInProof_49 μ ∧
      (((μ.factorial / j.factorial : ℕ) : MvPolynomialCarrier_2) * bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i)) *
        (mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have hLtSuccIffIdentity_4 : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := succIterateSuccApply_2 j i
    have hY := bindBound_4 ((D ℤ)^[j] (X i))
    have ht := powLeTotalDegree (mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) j
    have ht0Impl := totalDegreeBound_37
    simp only [mvPolynomialInProof_180] at ht0Impl
    have hC := mulLeNatAbs ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i)))
    have hm := totalDegreeMul_2 (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i))) ((mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : MvPolynomialCarrier_2) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold submoduleInProof_49
      have h1 : l1InProof_2 (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) hLtSuccIffIdentity_4
      have h2 : l1InProof_2 ((mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left ht0Impl.1 j).trans (Nat.pow_le_pow_right (by omega) hLtSuccIffIdentity_4))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0).totalDegree ≤ j := by
        have := ht0Impl.2; nlinarith
      omega
  have hs := sumLeCard_31 (Finset.range (μ + 1)) _ (submoduleInProof_49 μ) (3 * μ + 1) (fun j hj => (htermImpl j hj).1)
    (fun j hj => (htermImpl j hj).2)
  have hq : l1InProof_2 ((μ.factorial : MvPolynomialCarrier_2) * mvPolynomialInProof_173 i) ≤ μ ^ μ ∧
      ((μ.factorial : MvPolynomialCarrier_2) * mvPolynomialInProof_173 i).totalDegree ≤ 1 := by
    have e : (μ.factorial : MvPolynomialCarrier_2) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := mulLeNatAbs ((μ.factorial : ℕ) : ℤ) (mvPolynomialInProof_173 i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [mvPolynomialInProof_173, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := oneBound_479 (Fin.natAdd 5 i)
    calc μ.factorial * l1InProof_2 (mvPolynomialInProof_173 i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := subLeTotalDegree ((μ.factorial : MvPolynomialCarrier_2) * mvPolynomialInProof_173 i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : MvPolynomialCarrier_2) * bind₁ mvPolynomialInProof_74 ((D ℤ)^[j] (X i)) *
      (mvPolynomialInProof_173 0 - mvPolynomialInProof_74 0) ^ j)
  unfold mvPolynomialInProof_156
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ submoduleInProof_49 μ := by
    unfold submoduleInProof_49
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem submoduleBound_109 (μ c : ℕ) : l1InProof_2 (factorialMvPolynomial_3 μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * submoduleInProof_49 μ)) ∧
    (factorialMvPolynomial_3 μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := powLeTotalDegree mvPolynomialInProof_180 (μ + 1)
  have ht0Impl := totalDegreeBound_37
  have h1 := mulLeNatAbs (μ.factorial : ℤ) (mvPolynomialInProof_180 ^ (μ + 1))
  have hOneBound_24 : l1InProof_2 (C (μ.factorial : ℤ) * mvPolynomialInProof_180 ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * mvPolynomialInProof_180 ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left ht0Impl.1 _))
    · have := ht0Impl.2; nlinarith
  have hs := sumLeCard_31 (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * mvPolynomialInProof_156 μ (IsogenyEstimates.M.powerSeries_7 i))
    ((c + 1) ^ 3 * ((μ + 2) * submoduleInProof_49 μ)) (3 * μ + 1) (fun i _ => by
      have h := mulLeNatAbs ((c : ℤ) ^ (i.val + 1)) (mvPolynomialInProof_156 μ (IsogenyEstimates.M.powerSeries_7 i))
      have hg := submoduleBound_110 μ (IsogenyEstimates.M.powerSeries_7 i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (mulLeNatAbs _ _).2.trans (submoduleBound_110 μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := addLeTotalDegree_13 (C (μ.factorial : ℤ) * mvPolynomialInProof_180 ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * mvPolynomialInProof_156 μ (IsogenyEstimates.M.powerSeries_7 i))
  unfold factorialMvPolynomial_3
  exact ⟨h.1.trans (Nat.add_le_add hOneBound_24.1 hs.1), h.2.trans (max_le hOneBound_24.2 hs.2)⟩

theorem mulLePow_133 {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem powBoundInProof_629 {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem xLePow_35 {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem submoduleLePow_19 (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * submoduleInProof_49 (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have hd2Impl : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have hPowIdentity_305 : d * d ^ 28 = d ^ 29 := by ring
  have hPowEqPowLePowRight_167 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdd : 1024 * d ≤ d ^ 2 := by nlinarith
  have pointsInProof_14 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := powBoundInProof_629 hd2Impl 28
  have hPowEqBy_188 : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := powBoundInProof_629 hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← hPowIdentity_305]; ring
  have hmarkedImpl : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPowEqBy_440 : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (powBoundInProof_629 hmarkedImpl _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← hPowIdentity_305]; ring
  have hPowEqPowLePowRight_200 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) pointsInProof_14
  have hExpIdentity_3 : submoduleInProof_49 (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold submoduleInProof_49
    refine (mulLePow_133 (mulLePow_133 hPowEqBy_188 hPowEqBy_440) hPowEqPowLePowRight_200).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have coeffFinsupp_4 : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have zModCastHom_3 : d ^ 24 ≤ 2 ^ (d * 24) := powBoundInProof_629 hd2Impl 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (powBoundInProof_629 h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := xLePow_35 (a := 2) (by norm_num) (by nlinarith)
  have hOneBound_31 : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * submoduleInProof_49 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mulLePow_133 h3 (mulLePow_133 hc1 (mulLePow_133 coeffFinsupp_4 hExpIdentity_3))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hOneBound_24 : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mulLePow_133 hPowEqBy_188 (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * submoduleInProof_49 (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add hOneBound_24 hOneBound_31
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hAddEqAddComm : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [hAddEqAddComm]; nlinarith

theorem bindBound_2 (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → MvPolynomialCarrier_2)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ l1InProof_2 (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (mvPolynomialInProof_180 ^ relInProof δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      l1InProof_2 (bind₁ lam (mvPolynomialInProof_180 ^ relInProof δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      l1InProof_2 (bind₁ lam (factorialMvPolynomial_3 (relInProof δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := lamBind (Fin 10) (Fin 10) (mvPolynomialInProof_180 ^ relInProof δ) lam
  have hsvImpl := lamBind (Fin 10) (Fin 10) (factorialMvPolynomial_3 (relInProof δ) c) lam
  have ht := powLeTotalDegree mvPolynomialInProof_180 (relInProof δ)
  have ht0Impl := totalDegreeBound_37
  have hvImpl := submoduleBound_109 (relInProof δ) c
  have submoduleZMod_125 := submoduleLePow_19 δ c hδ hc
  unfold relInProof at *
  have hTotalDegreeEqBy_20 : (mvPolynomialInProof_180 ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := ht0Impl.2; nlinarith [ht.2]
  have hMinpolyIdentity_2 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have pointsInProof_14 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have hPowEqZpowNeg : δ ^ 31 = δ * δ ^ 30 := by ring
  have hAddEqAddComm : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have hPowBound_74 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 hMinpolyIdentity_2).trans (hTotalDegreeEqBy_20.trans pointsInProof_14), ?_, (hsvImpl.2 hMinpolyIdentity_2).trans hvImpl.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : l1InProof_2 (mvPolynomialInProof_180 ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left ht0Impl.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (mvPolynomialInProof_180 ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hTotalDegreeEqBy_20)
    refine (mulLePow_133 h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← hAddEqAddComm, hPowEqZpowNeg]
    have h1Impl : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (hsvImpl.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (factorialMvPolynomial_3 (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hvImpl.2)
    refine (mulLePow_133 (hvImpl.1.trans submoduleZMod_125) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3Impl : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [hAddEqAddComm]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [hPowEqZpowNeg, h3Impl]; omega

end IsogenyEstimates.X.AddValuationMaxSynthPendingDepthTheory
