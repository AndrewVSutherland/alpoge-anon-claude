module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.WittTaylorExpansion.MvPolynomialExpBound
public import P.EffectiveVojtaInequality.SizeArithmetic.Matrix
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.V.UniformlyEncardCondition

namespace LiftCondition_57
open scoped Matrix
open Arithmetic.V.EffectiveForm.SizeCalculus.PolynomialMvPolynomialCondition_5 (boundedDegree_6 boundedDegree_3 boundedDegree boundedDegreeMvPolynomial_3 boundedDegreeMvPolynomial_2)

theorem boundedDegreeMembership_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound s f
  have h' : ∑ i ∈ s, Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem boundedDegreeMvPolynomial_104 {σ : Type} (n : ℕ) : Bounded n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using boundedDegreeMembership_2 (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => boundedDegreeMvPolynomial_2 0

theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem boundedDegree_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffIdentity P
  unfold Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff at h
  rw [h]
  exact hP.2

theorem boundedDegreeCard_6 {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Bounded a (A i j)) (hB : ∀ i j, Bounded b (B i j)) (i k : Fin N) : Bounded (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using boundedDegreeMembership_2 Finset.univ (fun j => A i j * B j k) fun j _ => boundedDegree_3 (hA i j) (hB j k)

def mvPolynomialInProof_619 (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def matrixMvPolynomial_37 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def matrixMvPolynomial_25 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * mvPolynomialInProof_619 N k) * (matrixMvPolynomial_37 N ^ k) i j

def mvPolynomialInProof_959 (N E : ℕ) : MvPolynomial (Fin N) ℤ := (matrixMvPolynomial_25 N ^ E).trace

theorem boundedDegreeMvPolynomial_81 (N k : ℕ) : Bounded 1 (mvPolynomialInProof_619 N k) := by
  unfold mvPolynomialInProof_619
  split_ifs
  · exact boundedDegreeMvPolynomial _
  · exact boundedDegreeMvPolynomial_2 1

theorem boundedDegree_117 (N : ℕ) (i k : Fin N) : Bounded 1 (matrixMvPolynomial_37 N i k) := by
  unfold matrixMvPolynomial_37
  split_ifs
  · exact boundedDegreeMvPolynomial_2 1
  · exact boundedDegree_5 (boundedDegreeMvPolynomial k)
  · exact boundedDegreeMvPolynomial_3 1

theorem boundedDegree_119 (N k : ℕ) (i j : Fin N) :
    Bounded (k * (N + 1)) ((matrixMvPolynomial_37 N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact boundedDegreeMvPolynomial_2 _
    · exact boundedDegreeMvPolynomial_3 _
  | succ k ih =>
    rw [pow_succ]
    have h := boundedDegreeCard_6 (fun i j => ih i j) (boundedDegree_117 N) i j
    exact boundedDegree (by ring_nf; omega) h

theorem boundedDegree_128 (N : ℕ) (i j : Fin N) :
    Bounded ((N + 1) * (N + 1) + (N + 1)) (matrixMvPolynomial_25 N i j) := by
  unfold matrixMvPolynomial_25
  have h := boundedDegreeMembership_2 (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * mvPolynomialInProof_619 N k) * (matrixMvPolynomial_37 N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine boundedDegree ?_ (boundedDegree_3 (boundedDegree_3 (boundedDegreeMvPolynomial_104 k) (boundedDegreeMvPolynomial_81 N k))
        (boundedDegree_119 N k i j))
      nlinarith
  simpa using h

theorem boundedDegree_100 (N E : ℕ) (i j : Fin N) :
    Bounded (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((matrixMvPolynomial_25 N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact boundedDegreeMvPolynomial_2 _
    · exact boundedDegreeMvPolynomial_3 _
  | succ E ih =>
    rw [pow_succ]
    have h := boundedDegreeCard_6 (fun i j => ih i j) (boundedDegree_128 N) i j
    exact boundedDegree (by ring_nf; omega) h

theorem boundedDegreeMvPolynomial_97 (N E : ℕ) : Bounded (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (mvPolynomialInProof_959 N E) := by
  unfold mvPolynomialInProof_959 Matrix.trace
  simpa using boundedDegreeMembership_2 Finset.univ (fun i => (matrixMvPolynomial_25 N ^ E).diag i) fun i _ =>
    boundedDegree_100 N E i i


theorem algebraMapEqNatDegree_2 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvPolynomialInProof_619 N k) * t ^ k = 0) :
    (matrixMvPolynomial_37 N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (matrixMvPolynomial_37 N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have hNeInProof : (i : ℕ) + 1 ≠ k := by omega
      simp only [matrixMvPolynomial_37, hNeInProof, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (mvPolynomialInProof_619 N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (mvPolynomialInProof_619 N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mvPolynomialInProof_619, k.isLt]
    have hN : mvPolynomialInProof_619 N N = 1 := by simp [mvPolynomialInProof_619]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [matrixMvPolynomial_37, pow_succ,        mul_comm]
    · intro k _ hk
      have hNeInProof : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [matrixMvPolynomial_37, hNeInProof, hd]
    · simp

theorem powIdentity_612 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvPolynomialInProof_619 N k) * t ^ k = 0) (k : ℕ) :
    ((matrixMvPolynomial_37 N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, algebraMapEqNatDegree_2 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem powEqRange_22 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvPolynomialInProof_619 N k) * t ^ k = 0) :
    (matrixMvPolynomial_25 N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (mvPolynomialInProof_619 N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (powIdentity_612 φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [matrixMvPolynomial_25, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem powEqRange_12 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvPolynomialInProof_619 N k) * t ^ k = 0) (E : ℕ) :
    ((matrixMvPolynomial_25 N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (mvPolynomialInProof_619 N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, powEqRange_22 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem traceEqSum_6 {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
    (hx : Function.Injective x) (M : Matrix (Fin N) (Fin N) R) (w : Fin N → R)
    (hM : ∀ i, M *ᵥ (fun k : Fin N => x i ^ (k : ℕ)) = w i • fun k : Fin N => x i ^ (k : ℕ)) :
    M.trace = ∑ i, w i := by
  set V : Matrix (Fin N) (Fin N) R := (Matrix.vandermonde x).transpose
  have hV : M * V = V * Matrix.diagonal w := by
    ext k i
    have h := congrFun (hM i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, h]
    ring
  have hdetImpl : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ hdetImpl ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem polynomialEqRange_8 {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem mvPolynomialAeval_53 (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (mvPolynomialInProof_959 N E) = ∑ i, expBound (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have hdegImpl : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (mvPolynomialInProof_619 N k) = g.coeff k := by
    intro k hk
    unfold mvPolynomialInProof_619
    split_ifs with h
    · simp [ψ]
    · have hkN : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [hdegImpl] at h1
      rw [hkN, map_one, h1]
  have oneLeExpExp : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (mvPolynomialInProof_619 N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have finrankInProof_23 : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (mvPolynomialInProof_619 N k) *
      MvPolynomial.X i ^ k = expBound MvPolynomial.X i := by
    intro i
    rw [expBound, polynomialEqRange_8 g hdegImpl.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have htrImpl : ψ (mvPolynomialInProof_959 N E) = (((matrixMvPolynomial_25 N).map ψ) ^ E).trace := by
    rw [mvPolynomialInProof_959, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (mvPolynomialInProof_959 N E) = _
  rw [htrImpl]
  refine traceEqSum_6 _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [powEqRange_12 ψ _ (oneLeExpExp i), finrankInProof_23 i]

theorem mvPolynomialInProof_872 (N E : ℕ) : MvPolynomialAevalCondition_6 E (mvPolynomialInProof_959 N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have realInProof_113 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := MvPolynomialAevalCondition_25.coeffIdentity_60 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [realInProof_113, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, mvPolynomialAeval_53]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := MvPolynomialAevalCondition_25.expBoundIdentity (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem cardLePow (N E : ℕ) :
    E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := by
  rcases Nat.eq_zero_or_pos (N + E) with h | h
  · have hN : N = 0 := by omega
    have hE : E = 0 := by omega
    simp [hN, hE]
  · have h1 : (N + 1) * (N + 1) + (N + 1) + N ≤ (N + E + 2) * (N + E + 2) := by nlinarith
    have h2 : E * ((N + 1) * (N + 1) + (N + 1) + N) ≤ (N + E) * ((N + E + 2) * (N + E + 2)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ 3 := by
      have h4 : (N + E + 2) ^ 3 = (N + E) * ((N + E + 2) * (N + E + 2)) + 2 * ((N + E + 2) * (N + E + 2)) := by ring
      rw [h4]
      nlinarith
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

end LiftCondition_57

open LiftCondition_57 in
theorem liftCondition_29 : LiftCondition_57 := by
  intro G G' hG N E
  refine ⟨mvPolynomialInProof_959 N E, Arithmetic.V.EffectiveForm.SizeCalculus.PolynomialMvPolynomialCondition_5.boundedDegree ?_ (boundedDegreeMvPolynomial_97 N E), mvPolynomialInProof_872 N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := cardLePow N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ jump G (N + E) := ValuationCondition.xLeJump hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end Arithmetic.V.EffectiveForm.ModelProximityRelations
