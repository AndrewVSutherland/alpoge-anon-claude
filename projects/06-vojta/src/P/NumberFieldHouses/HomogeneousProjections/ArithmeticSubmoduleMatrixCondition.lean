import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.SubmoduleInProof3Add

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial
open D (MatrixDetCondition mvPolynomialInProof_77 submoduleInProof_3 aevalIdentity_25 vandermondeGtDet)

namespace PrimeCharPCondition_142

section
variable {K : Type} [Field K]

theorem eNNRealLeMul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem homogeneousSubmoduleLeSubmodule {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := eNNRealLeMul hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem mvPolynomialIdentity_275 {L : Type} [Field L] (f : MatrixDetCondition K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      aevalIdentity_25 (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [aevalIdentity_25, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := homogeneousSubmoduleLeSubmodule (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem mvPolynomialEqProd_2 {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * aevalIdentity_25 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := mvPolynomialIdentity_275 (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem isWeightedHomogeneousSubMembership (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := homogeneousSubmoduleLeSubmodule (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : MatrixDetCondition K) ^ k).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (k * subMembership (subMembership_5 a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (subMembership (subMembership_5 a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [subMembership, subMembership_5]
  simp
  ring

theorem mvPolynomialDivisibility_3 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : MatrixDetCondition K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := homogeneousSubmoduleLeSubmodule hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem valueEqZero_83 (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem addIdentity_176 (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem monomialEqMvPolynomial_3 (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : MatrixDetCondition K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem addIdentity_807 (a N : ℕ) (G H : K[X][X]) : mvPolynomialInProof_125 a N (G + H) = mvPolynomialInProof_125 a N G + mvPolynomialInProof_125 a N H := by
  unfold mvPolynomialInProof_125
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem monomialEqMvPolynomial_2 (a N i j : ℕ) (k : K) :
    mvPolynomialInProof_125 a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold mvPolynomialInProof_125
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem addIdentity_97 (u v : K[X][X]) : vandermondeGtDet (u + v) = vandermondeGtDet u + vandermondeGtDet v := by
  unfold vandermondeGtDet
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem monomialIdentity_56 (i : ℕ) (c : K[X]) : vandermondeGtDet (monomial i c) = monomial i (derivative c) := by
  unfold vandermondeGtDet
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem mvPolynomialEqMul_10 (a N : ℕ) (G : K[X][X]) : mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G) = hom a N (2 * N * (a * N)) G := by
  rw [mvPolynomialInProof_125, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.mvPolynomialInProof_77, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem mvPolynomialEqDerivative_3 (a N : ℕ) (G : K[X][X]) :
    mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_125 a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [addIdentity_807, map_add, map_add, hG, hH, derivative_add, addIdentity_176]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, addIdentity_807, map_add, map_add, hc, hd, derivative_add, addIdentity_176]
    | monomial j k =>
      have hmkImpl : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [monomialEqMvPolynomial_2, derivative_monomial, hmkImpl]
      rcases n with _ | n
      · simp [valueEqZero_83]
      · rw [Nat.add_sub_cancel, monomialEqMvPolynomial_3]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.mvPolynomialInProof_77, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem mvPolynomialEqMul_11 (a N : ℕ) (G : K[X][X]) :
    mvPolynomialInProof_77 K (MvPolynomial.pderiv 0 (mvPolynomialInProof_125 a N G)) = hom a N (2 * N * (a * N) - 2 * N) (vandermondeGtDet G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [addIdentity_807, map_add, map_add, hG, hH, addIdentity_97, addIdentity_176]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, addIdentity_807, map_add, map_add, hc, hd, ← addIdentity_176, ← addIdentity_97]
    | monomial j k =>
      rw [monomialEqMvPolynomial_2, monomialIdentity_56, derivative_monomial]
      rcases j with _ | j
      · simp [valueEqZero_83]
      · rw [Nat.add_sub_cancel, monomialEqMvPolynomial_3]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.mvPolynomialInProof_77, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem isWeightedHomogeneous_15 {a N : ℕ} {G : K[X][X]} (hG : submoduleInProof_3 a (a * N : ℕ) G) :
    (mvPolynomialInProof_125 a N G).IsWeightedHomogeneous (subMembership_5 a N) (2 * N * (a * N)) := by
  rw [mvPolynomialInProof_125, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast eNNRealLeMul hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (subMembership_5 a N) (k * subMembership_5 a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (subMembership_5 a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [subMembership_5]
  simp
  rw [hm]
  ring

theorem mvPolynomialIdentity_391 {L : Type} [CommRing L] (f : MatrixDetCondition K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (mvPolynomialInProof_77 K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.mvPolynomialInProof_77]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.mvPolynomialInProof_77]

theorem aevalIdentityEqMvPolynomial_3 {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    aevalIdentity_25 ((mvPolynomialAeval_21 C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_21, aevalIdentity_25]
  | add p q hp hq =>
    rw [mvPolynomialAeval_21, map_add, Polynomial.map_add, ← mvPolynomialAeval_21, ← mvPolynomialAeval_21, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [aevalIdentity_25]
  | mul_X p j hp =>
    rw [mvPolynomialAeval_21, map_mul, Polynomial.map_mul, ← mvPolynomialAeval_21, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [aevalIdentity_25, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem mvPolynomialIdentity_477 {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev ArithmeticSubmoduleMatrixCondition (K : Type) [Field K] := FractionRing (MatrixDetCondition K)

theorem injectiveAlgebraMap_13 : Function.Injective (algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K)) := IsFractionRing.injective _ _

theorem algebraMapNeZero_17 (v : Fin 3 × Fin 2) : algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K)), injectiveAlgebraMap_13.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem mvPolynomialIdentity_288 {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (subMembership_5 a N) e)
    (hw : submoduleInProof_3 a n (mvPolynomialAeval_21 C0)) (he : 2 * (N : ℤ) * n ≤ e) : mvPolynomialInProof_77 K C0 = hom a N e (mvPolynomialAeval_21 C0) := by
  apply injectiveAlgebraMap_13
  have hX := algebraMapNeZero_17 (K := K) (2, 0)
  rw [mvPolynomialIdentity_275 _ hw he hX, aevalIdentityEqMvPolynomial_3, mvPolynomialIdentity_391]
  set W := algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K) (MvPolynomial.X (2, 0))
  have hptImpl : (fun j : Fin 3 => algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ subMembership_5 a N j * ![algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (MatrixDetCondition K) (ArithmeticSubmoduleMatrixCondition K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [subMembership_5, W] <;> field_simp
  rw [hptImpl, mvPolynomialIdentity_477 _ hC]

theorem mulEqAntidiagonal {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : submoduleInProof_3 a n u) (hvImpl : submoduleInProof_3 a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (heImpl : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : submoduleInProof_3 a (n + n') (u * v) := (D.submoduleMono_3 K a).1 _ _ _ _ hu hvImpl
  apply injectiveAlgebraMap_13
  have hX := algebraMapNeZero_17 (K := K) (2, 0)
  rw [map_mul, mvPolynomialIdentity_275 _ huv (by push_cast; linarith) hX, mvPolynomialIdentity_275 _ hu he hX, mvPolynomialIdentity_275 _ hvImpl heImpl hX,
    Polynomial.map_mul]
  simp only [aevalIdentity_25, Polynomial.eval_mul]
  ring

theorem addEqMvPolynomial_2 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply injectiveAlgebraMap_13
  have hX := algebraMapNeZero_17 (K := K) (2, 0)
  rw [map_mul, mvPolynomialIdentity_275 _ hu (by push_cast; linarith) hX, mvPolynomialIdentity_275 _ hu he hX, map_pow]
  ring

theorem mvPolynomialIdentity_47 {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (subMembership_5 a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0) -
      (e : MatrixDetCondition K) * MvPolynomial.X (2, 1) * mvPolynomialInProof_77 K W ^ p =
      MvPolynomial.X (2, 0) ^ p * mvPolynomialInProof_77 K C0 + mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        mvPolynomialInProof_77 K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have hnatImpl : ∀ n : ℕ, ((n : MatrixDetCondition K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hE0 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, subMembership_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at hE0
  have hE := congrArg (mvPolynomialInProof_77 K) hE0
  simp only [map_add, map_mul, map_natCast, D.mvPolynomialInProof_77, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hnatImpl] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.mvPolynomialInProof_77]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end PrimeCharPCondition_142

end Arithmetic.IntegralPoints
