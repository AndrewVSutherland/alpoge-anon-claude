import P.AbcPolynomialMethod.FinalStage.UnitsEqOneOr
import P.AbcPolynomialMethod.FinalStage.MonotoneConditionCondition
import P.AbcPolynomialMethod.FinalStage.MvPolynomialSmallAevalIsLeftDataMono
import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition

section

namespace ExplicitBounds.SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2

open MvPolynomial IntermediateField IntermediateFieldFiniteDimensional_6

section Constants

theorem mvPolynomialInProof_284 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    MatrixDerivationCondition X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (ExplicitBounds.supportCoeffLeNatAbs_4 c).trans_le h⟩

theorem natAbsLePow {X a : ℕ} {σ : Type} {c : ℤ}
    (h : MatrixDerivationCondition X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (ExplicitBounds.supportCoeffLeNatAbs_4 c).symm.trans_le h.2

end Constants

section integersInProof

variable (scaleInProof_6 : MaxDerivationCondition) {X s : ℕ} (hX : 2 ≤ X)
include scaleInProof_6 hX

private theorem sumMemRange_5 {a : ℕ} (f : ℕ → integralClosureIntermediateField s) :
    ∀ n : ℕ, (∀ k < n, DerivationMvPolynomialCondition X a (f k)) → DerivationMvPolynomialCondition X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using numberFieldEqZero_2 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using maxInProof_41 scaleInProof_6 hX
      (sumMemRange_5 f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end integersInProof

theorem derivationEqAlgebraMap_3 {s : ℕ} (P : mvPolynomialFractionRing_2 s) :
    ((derivationInProof_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem evalIdentity_105 (scaleInProof_6 : MaxDerivationCondition) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (mvPolynomialFractionRing_2 s)) (hq : NatDegreeCoeffCondition X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : integralClosureIntermediateField s) (hτ : DerivationMvPolynomialCondition X β τ) :
    ∃ z : integralClosureIntermediateField s, DerivationMvPolynomialCondition X ((n + 1) * β + (n + 1)) z ∧
      (z : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ ∧
      ∀ (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp derivationInProof_4) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), derivationInProof_4 (q.coeff k) * (h₀ : integralClosureIntermediateField s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine sumMemRange_5 scaleInProof_6 hX _ (n + 1) fun k hk => ?_
    refine lmulInProof scaleInProof_6 hX (lmulInProof_2 scaleInProof_6 hX (lmulInProof_2 scaleInProof_6 hX (derivationInProof_31 scaleInProof_6 hX (hq.2 k))
      (powSuccSuccMul scaleInProof_6 hX (mvPolynomialTotalDegreeC h₀ hh) (n - k))) (powSuccSuccMul scaleInProof_6 hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : mvPolynomialFractionRing_2 s) : ((derivationInProof_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(τ : algebraicClosureIntegralClosure s)⟯ := by
      rw [derivationEqAlgebraMap_3]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem kLeFiniteDimensional {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, hpmImpl⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, hpmImpl, by rwa [← Polynomial.aeval_def]⟩
  have hdegImpl : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hpmImpl.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ hdegImpl

section ValuationFilterCondition

variable {s r : ℕ} (e : Fin s → ℕ)

def matrixInProof_83 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def matrixInProof_414 : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem matrixInProof_373 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (matrixInProof_83 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrixInProof_83, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem matrixInProof_364 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (matrixInProof_83 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrixInProof_83, Matrix.mul_apply, Pi.single_apply]

theorem matrixInProof_356 : matrixInProof_83 (r := r) e * matrixInProof_414 (r := r) e = 1 := by
  ext (i | j) l
  · rw [matrixInProof_373]
    simp [matrixInProof_414, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [matrixInProof_364]
    cases j using Fin.cases <;> simp [matrixInProof_414, Matrix.one_apply, Pi.single_apply, eq_comm]

def finSumFinEquivFinCongr (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem matrixInProof_357 : matrixInProof_414 (r := r) e * matrixInProof_83 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finSumFinEquivFinCongr s r).symm).mp (matrixInProof_356 e)

theorem matrixInProof_365 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * matrixInProof_414 (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [matrixInProof_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem matrixInProof_366 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * matrixInProof_414 (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [matrixInProof_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem matrixInProof_378 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * matrixInProof_414 (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [matrixInProof_414, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end ValuationFilterCondition

end ExplicitBounds.SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2
