module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition
public import P.AbcRelativeForms.MinimalPolynomialModels.MvPolynomialSmallAevalIsLeftDataMono

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide.PrimeCharPCondition
open MvPolynomial IntermediateField

section Constants

theorem supportCoeffLeNatAbs_4 {σ : Type} (c : ℤ) : supportCoeff (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold supportCoeff
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem mvPolynomialInProof_284 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : MatrixDerivationCondition X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [supportCoeffLeNatAbs_4]; exact h⟩

theorem natAbsLePow {X a : ℕ} {σ : Type} {c : ℤ} (h : MatrixDerivationCondition X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← supportCoeffLeNatAbs_4 (σ := σ)]; exact h.2

end Constants

section integersInProof
variable (scaleInProof_6 : MaxDerivationCondition) {X s : ℕ} (hX : 2 ≤ X)
include scaleInProof_6 hX

theorem lmulInProof {a b : ℕ} {y : integralClosureIntermediateField s} (hy : DerivationMvPolynomialCondition X a y) (hab : a ≤ b) : DerivationMvPolynomialCondition X b y :=
  (scaleInProof_6 s X a b y y hX).1 hy hab

theorem lmulInProof_2 {a b : ℕ} {y y' : integralClosureIntermediateField s} (hy : DerivationMvPolynomialCondition X a y) (hy' : DerivationMvPolynomialCondition X b y') : DerivationMvPolynomialCondition X (a + b) (y * y') :=
  (scaleInProof_6 s X a b y y' hX).2.2.2.1 hy hy'

theorem maxInProof_41 {a b : ℕ} {y y' : integralClosureIntermediateField s} (hy : DerivationMvPolynomialCondition X a y) (hy' : DerivationMvPolynomialCondition X b y') :
    DerivationMvPolynomialCondition X (max a b + 1) (y + y') :=
  (scaleInProof_6 s X a b y y' hX).2.2.1 hy hy'

theorem derivationInProof_56 {b : ℕ} {P : mvPolynomialFractionRing_2 s} (h : MatrixDerivationCondition X b P) : DerivationMvPolynomialCondition X b (derivationInProof_4 P) :=
  (scaleInProof_6 s X b b 0 0 hX).2.2.2.2.1 P h

theorem numberFieldEqZero_2 (a : ℕ) : DerivationMvPolynomialCondition X a (0 : integralClosureIntermediateField s) := by
  have h := derivationInProof_56 scaleInProof_6 hX (mvPolynomialInProof_284 (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h

theorem numberFieldEqOne_2 : DerivationMvPolynomialCondition X 0 (1 : integralClosureIntermediateField s) := by
  have h := derivationInProof_56 scaleInProof_6 hX (mvPolynomialInProof_284 (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h

theorem powSuccSuccMul {a : ℕ} {y : integralClosureIntermediateField s} (hy : DerivationMvPolynomialCondition X a y) : ∀ n : ℕ, DerivationMvPolynomialCondition X (n * a) (y ^ n)
  | 0 => by simpa using numberFieldEqOne_2 scaleInProof_6 hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact lmulInProof_2 scaleInProof_6 hX (powSuccSuccMul hy n) hy

theorem sumMemRange_5 {a : ℕ} (f : ℕ → integralClosureIntermediateField s) :
    ∀ n : ℕ, (∀ k < n, DerivationMvPolynomialCondition X a (f k)) → DerivationMvPolynomialCondition X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using numberFieldEqZero_2 scaleInProof_6 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := sumMemRange_5 f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := maxInProof_41 scaleInProof_6 hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this

end integersInProof

theorem derivationEqAlgebraMap_3 {s : ℕ} (P : mvPolynomialFractionRing_2 s) :
    ((derivationInProof_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) = algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem evalIdentity_105 (scaleInProof_6 : MaxDerivationCondition) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (mvPolynomialFractionRing_2 s))
    (hq : NatDegreeCoeffCondition X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : integralClosureIntermediateField s)
    (hτ : DerivationMvPolynomialCondition X β τ) :
    ∃ z : integralClosureIntermediateField s, DerivationMvPolynomialCondition X ((n + 1) * β + (n + 1)) z ∧ (z : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ∧
      ∀ (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp derivationInProof_4) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), derivationInProof_4 (q.coeff k) * derivationInProof_4 (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine sumMemRange_5 scaleInProof_6 hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := derivationInProof_56 scaleInProof_6 hX (hq.2 k)
    have h2 := powSuccSuccMul scaleInProof_6 hX (derivationInProof_56 scaleInProof_6 hX (mvPolynomialInProof_284 (σ := Fin s) hh)) (n - k)
    have h3 := powSuccSuccMul scaleInProof_6 hX hτ k
    refine lmulInProof scaleInProof_6 hX (lmulInProof_2 scaleInProof_6 hX (lmulInProof_2 scaleInProof_6 hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have hFixingSubgroupMembership : (τ : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : mvPolynomialFractionRing_2 s, ((derivationInProof_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ := fun P => by
      rw [derivationEqAlgebraMap_3]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem hFixingSubgroupMembership _)
  · intro χ c hc
    have hC : χ (derivationInProof_4 (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring

theorem kLeFiniteDimensional {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, hpmImpl⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, hpmImpl, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have hdegImpl : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hpmImpl.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ hdegImpl

section ValuationFilterCondition
variable {s r : ℕ} (e : Fin s → ℕ)

def matrixInProof_83 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def matrixInProof_414 : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem matrixInProof_373 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (matrixInProof_83 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrixInProof_83, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem matrixInProof_364 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (matrixInProof_83 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrixInProof_83, Matrix.mul_apply, Pi.single_apply]

theorem matrixInProof_356 : matrixInProof_83 (r := r) e * matrixInProof_414 (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [matrixInProof_373]
    simp [matrixInProof_414, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [matrixInProof_364]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [matrixInProof_414, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [matrixInProof_414, Matrix.one_apply, Pi.single_apply, eq_comm]

def finSumFinEquivFinCongr (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem matrixInProof_357 : matrixInProof_414 (r := r) e * matrixInProof_83 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finSumFinEquivFinCongr s r).symm).mp (matrixInProof_356 e)

theorem matrixInProof_365 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * matrixInProof_414 (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [matrixInProof_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem matrixInProof_366 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * matrixInProof_414 (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [matrixInProof_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem matrixInProof_378 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * matrixInProof_414 (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [matrixInProof_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end ValuationFilterCondition

end Arithmetic.WittVectorMethod.NumberFieldSide.PrimeCharPCondition
