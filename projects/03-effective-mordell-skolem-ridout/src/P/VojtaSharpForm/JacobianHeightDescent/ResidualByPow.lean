module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial

namespace ArithmeticCondition_143

variable {Ω : Type} [Field Ω] {c : ℕ}

def cMulXEqMonomial (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j

lemma depInProof_22 (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    cMulXEqMonomial ρ (a + b) = cMulXEqMonomial ρ a + cMulXEqMonomial ρ b := by
  simp [cMulXEqMonomial, add_mul, Finset.sum_add_distrib]

lemma finsuppIdentity_30 (ρ : Fin c → Ω) (j : Fin c) : cMulXEqMonomial ρ (Finsupp.single j 1) = ρ j := by
  simp [cMulXEqMonomial, Finsupp.single_apply]

lemma valueEqZero_103 (ρ : Fin c → Ω) : cMulXEqMonomial ρ 0 = 0 := by simp [cMulXEqMonomial]

def residualByPow [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (cMulXEqMonomial ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma residualByPowEqMonomial [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    residualByPow D ρ (monomial α x) = monomial α (D x + cMulXEqMonomial ρ α * x) := by
  simp [residualByPow, MvPolynomial.monomial]

lemma residualByPowIdentity_7 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    residualByPow D ρ (C x) = C (D x) := by
  rw [C_apply, residualByPowEqMonomial, valueEqZero_103, zero_mul, add_zero, ← C_apply]

lemma residualByPowEqZero [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    residualByPow D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, residualByPowEqMonomial, Derivation.map_one_eq_zero, valueEqZero_103]
  simp

lemma residualByPowIdentity_8 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    residualByPow D ρ (f * g) = f * residualByPow D ρ g + g * residualByPow D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, residualByPowEqMonomial, residualByPowEqMonomial, residualByPowEqMonomial,
        monomial_mul_monomial, monomial_mul_monomial,
        add_comm b a, ← map_add, depInProof_22, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring

lemma residualByPowIdentity_2 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    residualByPow D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, residualByPow D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [residualByPowEqZero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, residualByPowIdentity_8, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma residualByPowEqCoeff [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (residualByPow D ρ f).coeff α = D (f.coeff α) + cMulXEqMonomial ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [residualByPowEqMonomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring

def mvPolynomialInProof_343 {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j

lemma mvPolynomialIdentity_28 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (mvPolynomialInProof_343 b₀ b) = mvPolynomialInProof_343 (f b₀) (fun j => f (b j)) := by
  simp [mvPolynomialInProof_343]

lemma residualByPowEqMvPolynomial [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    residualByPow D ρ (mvPolynomialInProof_343 b₀ b) = mvPolynomialInProof_343 (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [mvPolynomialInProof_343, map_add, map_sum, C_mul_X_eq_monomial, residualByPowEqMonomial, finsuppIdentity_30, residualByPowIdentity_7]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]

lemma mvPolynomialIdentity_186 (b₀ e₀ cMulXEqMonomial_3 t : Ω) (b e b' : Fin c → Ω) :
    mvPolynomialInProof_343 b₀ b + C t * mvPolynomialInProof_343 e₀ e - mvPolynomialInProof_343 cMulXEqMonomial_3 b' =
      mvPolynomialInProof_343 (b₀ + t * e₀ - cMulXEqMonomial_3) (fun j => b j + t * e j - b' j) := by
  simp only [mvPolynomialInProof_343, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring


section Valued

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

lemma valuationLtOne_17 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb

lemma valuationIffIsLocalRing_3 (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

variable {O} {N : ℕ} (𝒲 : ValuationSubringNeZeroUnitGermData O N)

open Classical in
def cMulXEqMonomial_2 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationSubringNeZeroUnitGermData O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0

lemma unfoldAbsurdEq {y : Ω} (hy : y ∈ 𝒲.H) : (cMulXEqMonomial_2 𝒲 y : Ω) = 𝒲.ch y := by
  unfold cMulXEqMonomial_2
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h

def isLocalRingResidueField_3 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationSubringNeZeroUnitGermData O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (cMulXEqMonomial_2 𝒲 y)

lemma yNeZero {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)

lemma valueEqZero_293 {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (valuationIffIsLocalRing_3 O _).1 ?_⟩
  rwa [unfoldAbsurdEq 𝒲 hH]

lemma mulEqAdd_63 {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (y * y') = isLocalRingResidueField_3 𝒲 y + isLocalRingResidueField_3 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (cMulXEqMonomial_2 𝒲 (y * y') - cMulXEqMonomial_2 𝒲 y - cMulXEqMonomial_2 𝒲 y') = 0 := by
    refine (valuationIffIsLocalRing_3 O _).1 ?_
    simpa [unfoldAbsurdEq 𝒲 hm, unfoldAbsurdEq 𝒲 hy, unfoldAbsurdEq 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold isLocalRingResidueField_3
  linear_combination h0

lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 1 = 0 := valueEqZero_293 𝒲 (map_one _)

lemma valueEqZero_449 : (-1 : Ω) ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (-1) = 0 :=
  valueEqZero_293 𝒲 (by rw [Valuation.map_neg, map_one])

lemma mulInvCancelOneMemMem {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 y⁻¹ = -isLocalRingResidueField_3 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (mulEqAdd_63 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (yNeZero 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h

lemma powEqMul_34 {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (y ^ k) = k * isLocalRingResidueField_3 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := mulEqAdd_63 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring

lemma prodEqSum_15 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, isLocalRingResidueField_3 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := mulEqAdd_63 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩

lemma valuationLtOne_188 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact valuationLtOne_17 O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact valuationLtOne_17 O hle (𝒲.unit b heq).2

lemma valuationLtOne_68 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = isLocalRingResidueField_3 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← unfoldAbsurdEq 𝒲 hH]
    refine (valuationIffIsLocalRing_3 O (T - cMulXEqMonomial_2 𝒲 b)).2 ?_
    rw [map_sub, hT, isLocalRingResidueField_3, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (valuationLtOne_17 O ((O.valuation_le_one_iff b).2 hb) h1)
    (valuationLtOne_188 𝒲 hb hH)

end Valued

section cMulXEqMonomial_4

variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)

lemma mulEqAdd_11 {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma derivationLeibnizInvEq_2 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

lemma powEqMul_15 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mulEqAdd_11 D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma prodEqSum_12 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      mulEqAdd_11 D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']

end cMulXEqMonomial_4

section DepSubalgebraEndDegreeDepData

variable {K : Type} [Field K] {c : ℕ}

lemma aevalIdentity_103 (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (mvPolynomialInProof_343 b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [mvPolynomialInProof_343]

lemma aevalEqSum_3 {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, mvPolynomialInProof_343 0 (a l) = mvPolynomialInProof_343 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [mvPolynomialInProof_343, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def mvPolynomialInProof_904 (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j

lemma aevalEqZero_196 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (mvPolynomialInProof_904 κ j₀) (mvPolynomialInProof_343 1 κ) = 0 := by
  rw [mvPolynomialInProof_343, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (mvPolynomialInProof_904 κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [mvPolynomialInProof_904, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [mvPolynomialInProof_904, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC

lemma mulIdentity_930 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (mvPolynomialInProof_904 κ j₀) (mvPolynomialInProof_343 b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, aevalIdentity_103, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (mvPolynomialInProof_904 κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [mvPolynomialInProof_904, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [mvPolynomialInProof_904, ← add_assoc] using h1
  have h0 := hx 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hb₀ : b j₀ = b₀ * κ j₀ := by
    field_simp at h0
    linear_combination -h0
  intro j
  by_cases hj : j = j₀
  · subst hj; exact hb₀
  have h1 := hx (Pi.single j 1)
  have hs1 : ∑ j' ∈ Finset.univ.erase j₀, κ j' * (Pi.single j (1 : K) : Fin c → K) j' = κ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  have hs2Impl : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, hs2Impl, hb₀] at h1
  field_simp at h1
  linear_combination h1

lemma sumEqZero_17 {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = mvPolynomialInProof_343 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = mvPolynomialInProof_343 b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, mvPolynomialInProof_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have hLbImpl : mvPolynomialInProof_343 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [aevalIdentity_103, map_zero] at this
    simp at this
  have hSubmoduleIdentity_7 : ∀ l ∉ S, aeval (mvPolynomialInProof_904 κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (mulIdentity_930 κ j₀ hκ b₀ b h)
  have hLogBound_47 : ∀ l ∉ S, L l ≠ 0 := fun l hl h => hSubmoduleIdentity_7 l hl (by rw [h, map_zero])
  set m := S.card
  have hprodImpl : ∏ k, L k = mvPolynomialInProof_343 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | hNeInProof
  · simp [hS0]
  have hpowImpl : mvPolynomialInProof_343 1 κ ^ m = mvPolynomialInProof_343 1 κ ^ (m - 1) * mvPolynomialInProof_343 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 hNeInProof)]
  have hIdealEqProdPos : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = mvPolynomialInProof_343 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ hLbImpl
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, hprodImpl, hpowImpl] at h1
    rw [h1]
    ring
  have hIdealEqProdPos_2 : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = mvPolynomialInProof_343 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (hLogBound_47 l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), hprodImpl, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, mvPolynomialInProof_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = mvPolynomialInProof_343 1 κ ^ (m - 1) *
      (mvPolynomialInProof_343 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        mvPolynomialInProof_343 1 κ * ∑ l ∈ Sᶜ, mvPolynomialInProof_343 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, mvPolynomialInProof_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, mvPolynomialInProof_343 0 (a l) * (mvPolynomialInProof_343 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [hIdealEqProdPos l hl]
    have e2 : ∑ l ∈ Sᶜ, mvPolynomialInProof_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, mvPolynomialInProof_343 0 (a l) * (mvPolynomialInProof_343 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [hIdealEqProdPos_2 l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← aevalEqSum_3, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [hpowImpl]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hLbImpl)
  have h3 := congrArg (aeval (mvPolynomialInProof_904 κ j₀)) h2
  rw [map_add, map_mul, map_mul, aevalEqZero_196 κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (mvPolynomialInProof_904 κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => hSubmoduleIdentity_7 l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using mulIdentity_930 κ j₀ hκ 0 _ h4 j₀

end DepSubalgebraEndDegreeDepData

end ArithmeticCondition_143

end Arithmetic.V.SharpForm
