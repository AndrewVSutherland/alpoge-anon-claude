import Mathlib
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.LongLineOfPowEqOneTheory

section
open Matrix

variable {n : ℕ} (L : LieLattice n)

abbrev subgroupEquiv_3 (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem subgroupEquivIdentity_10 (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • subgroupEquiv_3 L R i := rfl

theorem cardIdentityIdentity_4 (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem addIdentity_2 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem matrixMapSmulEq (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sumIdentity_2 (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, addIdentity_2, ih]

theorem subgroupEquivIdentity_12 (R : Type) [CommRing R] (i j : Fin n) :
    subgroupEquiv_3 L R i * subgroupEquiv_3 L R j - subgroupEquiv_3 L R j * subgroupEquiv_3 L R i = ∑ k, (L.c i k j : R) • subgroupEquiv_3 L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [subgroupEquiv_3, Int.cast_smul_eq_zsmul] using h

theorem sumIdentity_846 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, cardIdentityIdentity_4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem subgroupEquivIdentity_9 (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = subgroupEquiv_3 L R i * subgroupEquiv_3 L R j - subgroupEquiv_3 L R j * subgroupEquiv_3 L R i := by
  rw [subgroupEquivIdentity_12]; rfl

theorem mulIdentity_977 (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [sumIdentity_846, sumIdentity_2]
  simp only [sumIdentity_2, matrixMapSmulEq, subgroupEquivIdentity_9]
  rw [subgroupEquivIdentity_10, subgroupEquivIdentity_10, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • subgroupEquiv_3 L R i) * (x j • subgroupEquiv_3 L R j) = ∑ i, ∑ j, (z j • subgroupEquiv_3 L R j) * (x i • subgroupEquiv_3 L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem valueEqZero_166 (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, cardIdentityIdentity_4, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem subgroupEquivIdentity_11 (R : Type) [CommRing R] (a b : Fin n) : isKillingDistinct L R a b = (subgroupEquiv_3 L R a * subgroupEquiv_3 L R b).trace := by
  simp only [isKillingDistinct, Matrix.of_apply, subgroupEquiv_3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem vecMulTransposeDotProductMulVecEq (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * isKillingDistinct L R = -(isKillingDistinct L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, subgroupEquivIdentity_11, cardIdentityIdentity_4]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (subgroupEquiv_3 L R k * subgroupEquiv_3 L R b).trace =
      ∑ i, x i * ((subgroupEquiv_3 L R i * subgroupEquiv_3 L R a - subgroupEquiv_3 L R a * subgroupEquiv_3 L R i) * subgroupEquiv_3 L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subgroupEquivIdentity_12, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (subgroupEquiv_3 L R a * subgroupEquiv_3 L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (subgroupEquiv_3 L R a * (subgroupEquiv_3 L R i * subgroupEquiv_3 L R b - subgroupEquiv_3 L R b * subgroupEquiv_3 L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subgroupEquivIdentity_12, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (subgroupEquiv_3 L R a * (subgroupEquiv_3 L R b * subgroupEquiv_3 L R i)).trace = (subgroupEquiv_3 L R i * (subgroupEquiv_3 L R a * subgroupEquiv_3 L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((subgroupEquiv_3 L R i * subgroupEquiv_3 L R a - subgroupEquiv_3 L R a * subgroupEquiv_3 L R i) * subgroupEquiv_3 L R b).trace +
      (subgroupEquiv_3 L R a * (subgroupEquiv_3 L R i * subgroupEquiv_3 L R b - subgroupEquiv_3 L R b * subgroupEquiv_3 L R i)).trace = 0 := by
    have e3Impl : (subgroupEquiv_3 L R i * subgroupEquiv_3 L R a * subgroupEquiv_3 L R b).trace = (subgroupEquiv_3 L R i * (subgroupEquiv_3 L R a * subgroupEquiv_3 L R b)).trace := by
      rw [Matrix.mul_assoc]
    have e4 : (subgroupEquiv_3 L R a * subgroupEquiv_3 L R i * subgroupEquiv_3 L R b).trace = (subgroupEquiv_3 L R a * (subgroupEquiv_3 L R i * subgroupEquiv_3 L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, e3Impl, e4, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem powIdentity_703 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem aevalIdentity_708 (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, powIdentity_703 G A h, mul_smul_comm]

theorem mulIdentity_1505 (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem aevalEqZero_121 (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (hvImpl : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := aevalIdentity_708 G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := aevalIdentity_708 G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [mulIdentity_1505, mulIdentity_1505, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra hNeInProof
    have := hG.dotProduct_mulVec_pos hNeInProof
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, hvImpl]; simp
  apply pos
  rw [mulIdentity_1505, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem squarefreeMinpoly (A : Matrix (Fin n) (Fin n) ℚ)
    (hkerImpl : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have rEqZero : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have hvImpl : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (hkerImpl r _ hvImpl) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd rEqZero
  have hrh : r * h ≠ 0 := by
    intro e; apply rEqZero; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd hrh
  have hr0 : r ≠ 0 := by rintro rfl; simp at rEqZero
  have listHeightLog : h ≠ 0 := by rintro rfl; simp at rEqZero
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 listHeightLog), Polynomial.natDegree_mul hr0 listHeightLog] at this
  have hdegImpl : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at hdegImpl
  obtain ⟨c, rfl⟩ := hdegImpl
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section subsemiringMvPolynomial
variable {K : Type} [Field K] (p : ℕ)

def subsemiringMvPolynomial : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem zMembership_31 (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ subsemiringMvPolynomial (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem dvdMulElim_2 (hp : p.Prime) {z w : K} (hz : z ∈ subsemiringMvPolynomial (K := K) p) (hw : w ∈ subsemiringMvPolynomial (K := K) p) :
    z + w ∈ subsemiringMvPolynomial (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, algebraMapInProof_149⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) algebraMapInProof_149)

theorem dvdMulElim (hp : p.Prime) {z w : K} (hz : z ∈ subsemiringMvPolynomial (K := K) p) (hw : w ∈ subsemiringMvPolynomial (K := K) p) :
    z * w ∈ subsemiringMvPolynomial (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, algebraMapInProof_149⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz algebraMapInProof_149

theorem mulNegNegMem {z : K} (hz : z ∈ subsemiringMvPolynomial (K := K) p) : -z ∈ subsemiringMvPolynomial (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem subEqAddNeg_9 (hp : p.Prime) {z w : K} (hz : z ∈ subsemiringMvPolynomial (K := K) p) (hw : w ∈ subsemiringMvPolynomial (K := K) p) :
    z - w ∈ subsemiringMvPolynomial (K := K) p := by
  rw [sub_eq_add_neg]; exact dvdMulElim_2 hp hz (mulNegNegMem hw)

theorem inductionOnEmpty_8 (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ subsemiringMvPolynomial (K := K) p) :
    ∑ i ∈ s, f i ∈ subsemiringMvPolynomial (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zMembership_31 hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact dvdMulElim_2 hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem denDvdZero [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ subsemiringMvPolynomial (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have hb0Impl : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0Impl
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end subsemiringMvPolynomial

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem integralClosureMembership (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem addDistinct_13 (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ subsemiringMvPolynomial (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have hsIImpl : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have hIntegralClosureEqAddMem : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem hsIImpl ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have hprodImpl : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (integralClosureMembership τ ha) hy)
        (mul_mem (mul_mem hsIImpl (integralClosureMembership τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := hprodImpl Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with rangePolynomial_2
  have mulRingNorm : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq1Impl : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq1Impl
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set z : ℤ := 1 + p * t with hz
  have hqt : q = (z : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at ht
    rw [hz]; push_cast; rw [ht]; field_simp; ring
  have hnd : ¬ (p : ℤ) ∣ z := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) t)).mp h
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have hq0Impl : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [rangePolynomial_2, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact hq0Impl ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have hAlgebraMapEqUniv : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [rangePolynomial_2, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => integralClosureMembership σ hIntegralClosureEqAddMem
  have hAdjoinMembership_2 : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← hAdjoinMembership_2, hAlgebraMapEqUniv, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← hAdjoinMembership_2, hAlgebraMapEqUniv, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem numberFieldEqOne_3 {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have hvImpl : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) hvImpl
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section mvPolynomialInProof_96
variable {K : Type} [Field K]

theorem sMemT {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (hValueNonneg_29 : G) (hk : k hValueNonneg_29 ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set PpImpl : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set tendstoGtAtTop : K := -(a hValueNonneg_29)⁻¹
  have hr0 : 1 + tendstoGtAtTop * a hValueNonneg_29 = 0 := by simp [tendstoGtAtTop, ha0 hValueNonneg_29]
  have hConstantZeroIdentity : ∀ σ, σ ≠ hValueNonneg_29 → 1 + tendstoGtAtTop * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a hValueNonneg_29 := by
      have h0 := ha0 hValueNonneg_29
      simp only [tendstoGtAtTop, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have hNeInProof : PpImpl - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval tendstoGtAtTop) h
    simp only [eval_sub, eval_zero, sub_eq_zero, PpImpl, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have z1Impl : ∏ σ, (1 + tendstoGtAtTop * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ hValueNonneg_29) (by rw [hr0]; exact zero_pow (by omega))
      have z2Impl : ∏ σ, (1 + tendstoGtAtTop * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = hValueNonneg_29
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (hConstantZeroIdentity σ hσ)
      exact z2Impl (e.trans z1Impl)
    · have z1Impl : ∏ σ, (1 + tendstoGtAtTop * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ hValueNonneg_29) (by rw [hr0]; exact zero_pow (by omega))
      have z2Impl : ∏ σ, (1 + tendstoGtAtTop * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = hValueNonneg_29
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (hConstantZeroIdentity σ hσ)
      exact z2Impl (e.symm.trans z1Impl)
  refine ⟨(PpImpl - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hNeInProof, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [PpImpl, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end mvPolynomialInProof_96
end

section
open Polynomial

section IntermediateFieldFiniteDimensional_16
variable {K : Type} [Field K] [DecidableEq K]

def endInProof_3 (hValuePos_44 : Finset K) (ν : K) : K := ∏ μ ∈ hValuePos_44.erase ν, (ν - μ)
def valuationSubringInProof (hValuePos_44 : Finset K) (ν : K) : K[X] := ∏ μ ∈ hValuePos_44.erase ν, (X - C μ)
def univGtPow (hValuePos_44 : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ hValuePos_44, C ((c ν - 1) * (endInProof_3 hValuePos_44 ν)⁻¹) * valuationSubringInProof hValuePos_44 ν

variable {hValuePos_44 : Finset K}

theorem valueNeZero_555 {ν : K} : endInProof_3 hValuePos_44 ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem valuationSubringEqErase (ν ν' : K) : (valuationSubringInProof hValuePos_44 ν).eval ν' = ∏ μ ∈ hValuePos_44.erase ν, (ν' - μ) := by
  simp [valuationSubringInProof, eval_prod]

theorem valuationSubringIdentity_45 (ν : K) : (valuationSubringInProof hValuePos_44 ν).eval ν = endInProof_3 hValuePos_44 ν := by rw [valuationSubringEqErase]; rfl

theorem valuationSubringEqZero_11 {ν ν' : K} (hν' : ν' ∈ hValuePos_44) (h : ν' ≠ ν) : (valuationSubringInProof hValuePos_44 ν).eval ν' = 0 := by
  rw [valuationSubringEqErase]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem evalIdentity_430 (c : K → K) {ν' : K} (hν' : ν' ∈ hValuePos_44) : (univGtPow hValuePos_44 c).eval ν' = c ν' := by
  simp only [univGtPow, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [valuationSubringIdentity_45]; have := valueNeZero_555 (hValuePos_44 := hValuePos_44) (ν := ν'); field_simp; ring
  · intro ν _ hNeInProof; rw [valuationSubringEqZero_11 hν' (Ne.symm hNeInProof), mul_zero]
  · intro h; exact absurd hν' h

theorem valuationSubringIdentity_37 (σ : K ≃+* K) (mvPowerSeriesPderiv : ∀ ν, ν ∈ hValuePos_44 ↔ σ ν ∈ hValuePos_44) (ν : K) :
    (valuationSubringInProof hValuePos_44 ν).map (σ : K →+* K) = valuationSubringInProof hValuePos_44 (σ ν) := by
  simp only [valuationSubringInProof, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (mvPowerSeriesPderiv μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [mvPowerSeriesPderiv]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem mapProdMapSubEq (σ : K ≃+* K) (mvPowerSeriesPderiv : ∀ ν, ν ∈ hValuePos_44 ↔ σ ν ∈ hValuePos_44) (ν : K) : σ (endInProof_3 hValuePos_44 ν) = endInProof_3 hValuePos_44 (σ ν) := by
  simp only [endInProof_3, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (mvPowerSeriesPderiv μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [mvPowerSeriesPderiv]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem polynomialMapAddEq_3 (σ : K ≃+* K) (mvPowerSeriesPderiv : ∀ ν, ν ∈ hValuePos_44 ↔ σ ν ∈ hValuePos_44) (c : K → K)
    (hc : ∀ ν ∈ hValuePos_44, σ (c ν) = c (σ ν)) : (univGtPow hValuePos_44 c).map (σ : K →+* K) = univGtPow hValuePos_44 c := by
  simp only [univGtPow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (mvPowerSeriesPderiv ν).mp hν
  · intro ν hν; rw [mvPowerSeriesPderiv]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [valuationSubringIdentity_37 σ mvPowerSeriesPderiv]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, mapProdMapSubEq σ mvPowerSeriesPderiv]

theorem valuationSubringMemPolynomial (mvPowerSeriesPderiv : ∀ μ ∈ hValuePos_44, μ ∈ integralClosure ℤ K) (ν : K) :
    valuationSubringInProof hValuePos_44 ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, mvPowerSeriesPderiv μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end IntermediateFieldFiniteDimensional_16
end

section
open Polynomial
variable {K : Type} [Field K]

theorem zModEqAddMonoidAlgebra [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
    ∃ ℓ : K →ₗ[ℚ] ℚ, ∀ x ∈ S, ℓ x ≠ 0 := by
  classical
  let b := Module.finBasis ℚ K
  let P : K → ℚ[X] := fun x => ∑ i, C (b.repr x i) * X ^ (i : ℕ)
  have hP : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx h
    apply hS
    have hr : b.repr x = 0 := by
      ext i
      have h2 := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · intro h3; exact absurd (Finset.mem_univ i) h3
    have hx0 : x = 0 := b.repr.injective (hr.trans (map_zero _).symm)
    rw [hx0] at hx; exact hx
  have hprodImpl : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have logHeightLeFinrank : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots hprodImpl, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← logHeightLeFinrank]; exact h0)

theorem mulEqZ_7 (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem existsEraseDen [Algebra ℚ K] [FiniteDimensional ℚ K] (hValuePos_44 : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ hValuePos_44, ∀ y ∈ hValuePos_44, x + y ∈ hValuePos_44 → e (x + y) = e x + e y) ∧
      (∀ x ∈ hValuePos_44, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := zModEqAddMonoidAlgebra (hValuePos_44.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ hValuePos_44, (ℓ x).den with hN
  have inlInr : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set hMap_8 : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with hDecIdentity
  have hcast : ∀ x ∈ hValuePos_44, ((⌊hMap_8 x⌋ : ℤ) : ℚ) = hMap_8 x := fun x hx => by
    obtain ⟨z, hz⟩ := mulEqZ_7 (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : hMap_8 x = z := by simp only [hDecIdentity, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊hMap_8 x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : hMap_8 x = (N : ℚ) * ℓ x := by simp [hDecIdentity]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact inlInr h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem coeffEqOne [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have fIdentity : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
    intro σ τ h
    have key := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := K) (K := K)
      (S := (⊤ : IntermediateField ℚ K)) (s := {α}) (hS := hα.symm)
      (φ₁ := (σ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (φ₂ := (τ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (h := fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h)
    ext x
    have := AlgHom.congr_fun key ⟨x, IntermediateField.mem_top⟩
    simpa using this
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy0, hyI⟩ := halg.exists_integral_multiple
  by_cases hα0 : α = 0
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => fIdentity σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => fIdentity σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem integralClosureDistinct (hValuePos_44 : Finset K) (hint : ∀ ν ∈ hValuePos_44, ν ∈ integralClosure ℤ K) :
    ∃ D0Impl : ℤ, D0Impl ≠ 0 ∧ ∀ ν ∈ hValuePos_44, (D0Impl : K) * (endInProof_3 hValuePos_44 ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have hIntegralClosureIdentity : ∀ ν ∈ hValuePos_44, endInProof_3 hValuePos_44 ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ hValuePos_44, endInProof_3 hValuePos_44 ν with hPdef
  have qParamInProof_5 : P ∈ integralClosure ℤ K := prod_mem hIntegralClosureIdentity
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => valueNeZero_555
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp qParamInProof_5)
  obtain ⟨D0Impl, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (D0Impl : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨D0Impl, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have ePImpl : P = endInProof_3 hValuePos_44 ν * ∏ μ ∈ hValuePos_44.erase ν, endInProof_3 hValuePos_44 μ := (Finset.mul_prod_erase _ _ hν).symm
    have hNeInProof : endInProof_3 hValuePos_44 ν ≠ 0 := valueNeZero_555
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (endInProof_3 hValuePos_44 ν)⁻¹ =
        (∏ μ ∈ hValuePos_44.erase ν, endInProof_3 hValuePos_44 μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [ePImpl]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => hIntegralClosureIdentity μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => integralClosureMembership σ qParamInProof_5)

end NF

section IsGoodRule
variable (p : ℕ) (s : K)
def ValuationCondition (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ subsemiringMvPolynomial (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ subsemiringMvPolynomial (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem valuationCondition_15 (hp : p.Prime) : ValuationCondition p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, zMembership_31 hp (zero_mem _), by simp⟩, ⟨0, zMembership_31 hp (zero_mem _), by simp⟩⟩
theorem valuationCondition_4 (hp : p.Prime) (hs : s ∈ subsemiringMvPolynomial (K := K) p) {z w : K} (hz : ValuationCondition p s z) (hw : ValuationCondition p s w) :
    ValuationCondition p s (z * w) := by
  obtain ⟨hz0Impl, ⟨a, ha, singleIdentity⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, evalIdentity⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero hz0Impl hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact dvdMulElim_2 hp (dvdMulElim_2 hp ha hb) (dvdMulElim hp (dvdMulElim hp hs ha) hb)
  · rw [singleIdentity, evalIdentity]; ring
  · exact dvdMulElim_2 hp (dvdMulElim_2 hp ha' hb') (dvdMulElim hp (dvdMulElim hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem valuationCondition_9 {z : K} (hz : ValuationCondition p s z) : ValuationCondition p s z⁻¹ := by
  obtain ⟨hz0Impl, h1, h2⟩ := hz
  exact ⟨inv_ne_zero hz0Impl, h2, by rw [inv_inv]; exact h1⟩
theorem valuationConditionFinsupp (hp : p.Prime) (hs : s ∈ subsemiringMvPolynomial (K := K) p) {z : K} (hz : ValuationCondition p s z) (k : ℕ) :
    ValuationCondition p s (z ^ k) := by
  induction k with
  | zero => simpa using valuationCondition_15 hp
  | succ k ih => rw [pow_succ]; exact valuationCondition_4 hp hs ih hz
theorem valuationConditionEqNatOrNeg (hp : p.Prime) (hs : s ∈ subsemiringMvPolynomial (K := K) p) {z : K} (hz : ValuationCondition p s z) (k : ℤ) :
    ValuationCondition p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using valuationConditionFinsupp hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact valuationCondition_9 (valuationConditionFinsupp hp hs hz m)
theorem valuationConditionProd (hp : p.Prime) (hs : s ∈ subsemiringMvPolynomial (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, ValuationCondition p s (f i)) : ValuationCondition p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using valuationCondition_15 hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact valuationCondition_4 hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end IsGoodRule
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem maximalIdealLeIdeal {p : ℕ} (hp : p.Prime) (hValuePos_44 : Finset K) (h0 : (0 : K) ∈ hValuePos_44)
    (hint : ∀ ν ∈ hValuePos_44, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ hValuePos_44 ↔ σ ν ∈ hValuePos_44) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ hValuePos_44, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ hValuePos_44, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ hValuePos_44, ∀ b ∈ hValuePos_44, a + b ∈ hValuePos_44 → c (a + b) = c a * c b) ∧
      (∀ ν ∈ hValuePos_44, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ hValuePos_44, (c ν - 1) * (endInProof_3 hValuePos_44 ν)⁻¹ ∈ subsemiringMvPolynomial (K := K) p ∧ ((c ν)⁻¹ - 1) * (endInProof_3 hValuePos_44 ν)⁻¹ ∈ subsemiringMvPolynomial (K := K) p) := by
  classical
  obtain ⟨e, he0, haddImpl, hNeInProof⟩ := existsEraseDen hValuePos_44
  obtain ⟨x0, hTorsionOrder_4, hPowerSeriesDistinct_3, hinj⟩ := coeffEqOne (K := K)
  obtain ⟨D0Impl, hIntegralNonnegOfAeIdentity, hD0⟩ := integralClosureDistinct hValuePos_44 hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ hValuePos_44.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨realInProof_32, hMemErase_3⟩ := Finset.mem_erase.mp hν
    exact sMemT (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr hPowerSeriesDistinct_3)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using hNeInProof ν hMemErase_3 realInProof_32))
  choose! T torsionOrderInProof using hT
  have mulRingNorm : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hInjOnGtElimInr : Function.Injective (fun j : ℕ => (p : K) * ((D0Impl * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((D0Impl * (j : ℤ) : ℤ) : K) = ((D0Impl * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ mulRingNorm h
    have h2 : D0Impl * (j : ℤ) = D0Impl * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ hIntegralNonnegOfAeIdentity h2
  obtain ⟨_, ⟨j, rfl⟩, hValuationEqBy_6⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective hInjOnGtElimInr) ((hValuePos_44.erase 0).biUnion T)
  set m : ℤ := D0Impl * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have hMapMulIdentity : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ subsemiringMvPolynomial (K := K) p :=
    fun σ => addDistinct_13 hp m (integralClosureMembership σ hTorsionOrder_4)
  have hSMemR : s ∈ subsemiringMvPolynomial (K := K) p :=
    zMembership_31 hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have hgood : ∀ σ : K ≃ₐ[ℚ] K, ValuationCondition p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := hMapMulIdentity σ
    refine ⟨h1, ⟨σ x0, zMembership_31 hp (integralClosureMembership σ hTorsionOrder_4), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, dvdMulElim hp (mulNegNegMem (zMembership_31 hp (integralClosureMembership σ hTorsionOrder_4))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have hValuationConditionIdentity_9 : ∀ ν, ValuationCondition p s (c ν) := fun ν =>
    valuationConditionProd hp hSMemR _ _ fun σ _ => valuationConditionEqNatOrNeg hp hSMemR (hgood σ) _
  refine ⟨c, ?_, fun ν _ => (hValuationConditionIdentity_9 ν).1, ?_, ?_, ?_, ?_⟩
  · simp [c, he0]
  · intro τ ν hν
    simp only [c, map_prod, map_zpow₀]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, τ (1 + s * σ x0) = 1 + s * (τ * σ) x0 := by
      intro σ; simp [hs, AlgEquiv.mul_apply]
    have hinv : ∀ σ : K ≃ₐ[ℚ] K, (τ * σ)⁻¹ (τ ν) = σ⁻¹ ν := by
      intro σ
      rw [mul_inv_rev, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply]
    simp only [h1]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rw [Equiv.coe_mulLeft, hinv])
  · intro a ha b hb hab
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, haddImpl _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (hMapMulIdentity σ).1]
  · intro ν hν realInProof_32 k hk hpowImpl
    have hW1Impl : c ν ^ NumberField.Units.torsionOrder K = 1 := numberFieldEqOne_3 hk hpowImpl
    have hν' : ν ∈ hValuePos_44.erase 0 := Finset.mem_erase.mpr ⟨realInProof_32, hν⟩
    have hprodImpl : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, hW1Impl]
    exact hValuationEqBy_6 (Finset.mem_biUnion.mpr ⟨ν, hν', torsionOrderInProof ν hν' s (fun σ => (hMapMulIdentity σ).1) hprodImpl⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, erImpl⟩, ⟨r', hr', hHr_5⟩⟩ := hValuationConditionIdentity_9 ν
    have hD : (D0Impl : K) * (endInProof_3 hValuePos_44 ν)⁻¹ ∈ subsemiringMvPolynomial (K := K) p := zMembership_31 hp (hD0 ν hν)
    have key : ∀ r ∈ subsemiringMvPolynomial (K := K) p, (s * r) * (endInProof_3 hValuePos_44 ν)⁻¹ ∈ subsemiringMvPolynomial (K := K) p := by
      intro r hr
      have : (s * r) * (endInProof_3 hValuePos_44 ν)⁻¹ = ((p : K) * (j : K)) * r * ((D0Impl : K) * (endInProof_3 hValuePos_44 ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact dvdMulElim hp (dvdMulElim hp (zMembership_31 hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [erImpl, add_sub_cancel_left]; exact key r hr
    · rw [hHr_5, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem submodulePhiReplace_3 (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aevalEqEval_35 (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
    (h : A *ᵥ v = κ • v) : aeval A P *ᵥ v = P.eval κ • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = κ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_monomial]
    rw [submodulePhiReplace_3, hk, smul_smul]

def submoduleInProof_23 (hValuePos_44 : Finset K) (ν : K) : K[X] := C (endInProof_3 hValuePos_44 ν)⁻¹ * valuationSubringInProof hValuePos_44 ν

theorem submoduleIdentity_229 {hValuePos_44 : Finset K} {ν ν' : K} (hν' : ν' ∈ hValuePos_44) :
    (submoduleInProof_23 hValuePos_44 ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold submoduleInProof_23
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, valuationSubringIdentity_45]; exact inv_mul_cancel₀ valueNeZero_555
  · rw [eval_mul, valuationSubringEqZero_11 hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω hValuePos_44 : Finset K)
  (hZImpl : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ hValuePos_44)
include hZImpl hsub

theorem aevalEqOne_13 : ∑ ν ∈ hValuePos_44, aeval A (submoduleInProof_23 hValuePos_44 ν) = 1 := by
  have h := hZImpl (∑ ν ∈ hValuePos_44, submoduleInProof_23 hValuePos_44 ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => submoduleIdentity_229 (hsub hν')),
      Finset.sum_ite_eq hValuePos_44 ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem projEqEval (P : K[X]) {ν : K} (hν : ν ∈ hValuePos_44) :
    aeval A P * aeval A (submoduleInProof_23 hValuePos_44 ν) = P.eval ν • aeval A (submoduleInProof_23 hValuePos_44 ν) := by
  have h := hZImpl ((P - C (P.eval ν)) * submoduleInProof_23 hValuePos_44 ν) (fun ν' hν' => by
    rw [eval_mul, submoduleIdentity_229 (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem xEqAeval_2 (x : Fin n → K) : x = ∑ ν ∈ hValuePos_44, aeval A (submoduleInProof_23 hValuePos_44 ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, aevalEqOne_13 A Ω hValuePos_44 hZImpl hsub, Matrix.one_mulVec]

theorem aevalEqEval_72 (P : K[X]) {ν : K} (hν : ν ∈ hValuePos_44) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (submoduleInProof_23 hValuePos_44 ν) *ᵥ x) = P.eval ν • (aeval A (submoduleInProof_23 hValuePos_44 ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, projEqEval A Ω hValuePos_44 hZImpl hsub P hν, submodulePhiReplace_3]

theorem aevalIdentity_576 {ν : K} (hν : ν ∈ hValuePos_44) (x : Fin n → K) :
    A *ᵥ (aeval A (submoduleInProof_23 hValuePos_44 ν) *ᵥ x) = ν • (aeval A (submoduleInProof_23 hValuePos_44 ν) *ᵥ x) := by
  have := aevalEqEval_72 A Ω hValuePos_44 hZImpl hsub X hν x
  simpa using this

theorem wEqZero_15 {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := hZImpl (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := aevalEqEval_35 A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have hNeInProof : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left hNeInProof

theorem aevalEqColIdentity (c : K → K) (hmul : ∀ a ∈ hValuePos_44, ∀ b ∈ hValuePos_44, a + b ∈ Ω → c (a + b) = c a * c b)
    (colIdentity : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hderImpl : ∀ x y, A *ᵥ colIdentity x y = colIdentity (A *ᵥ x) y + colIdentity x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (univGtPow hValuePos_44 c) *ᵥ colIdentity x y = colIdentity (aeval A (univGtPow hValuePos_44 c) *ᵥ x) (aeval A (univGtPow hValuePos_44 c) *ᵥ y) := by
  set θ := aeval A (univGtPow hValuePos_44 c)
  set π := fun ν => aeval A (submoduleInProof_23 hValuePos_44 ν)
  have hx := xEqAeval_2 A Ω hValuePos_44 hZImpl hsub x
  have hy := xEqAeval_2 A Ω hValuePos_44 hZImpl hsub y
  have hθπ : ∀ ν ∈ hValuePos_44, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [aevalEqEval_72 A Ω hValuePos_44 hZImpl hsub _ hν, evalIdentity_430 c hν]
  have term : ∀ a ∈ hValuePos_44, ∀ b ∈ hValuePos_44, θ *ᵥ colIdentity (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • colIdentity (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ colIdentity (π a *ᵥ x) (π b *ᵥ y) = (a + b) • colIdentity (π a *ᵥ x) (π b *ᵥ y) := by
      rw [hderImpl, aevalIdentity_576 A Ω hValuePos_44 hZImpl hsub ha, aevalIdentity_576 A Ω hValuePos_44 hZImpl hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [aevalEqEval_35 A _ _ _ hw, evalIdentity_430 c (hsub hab), hmul a ha b hb hab]
    · rw [wEqZero_15 A Ω hValuePos_44 hZImpl hsub hw hab]; simp
  have singleIdentity_8 : ∀ f g : K → Fin n → K, colIdentity (∑ a ∈ hValuePos_44, f a) (∑ b ∈ hValuePos_44, g b) = ∑ a ∈ hValuePos_44, ∑ b ∈ hValuePos_44, colIdentity (f a) (g b) := by
    intro f g
    rw [show colIdentity (∑ a ∈ hValuePos_44, f a) = ∑ a ∈ hValuePos_44, colIdentity (f a) from map_sum colIdentity f hValuePos_44, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (colIdentity (f a)) g hValuePos_44
  have e1 : θ *ᵥ colIdentity x y = ∑ a ∈ hValuePos_44, ∑ b ∈ hValuePos_44, (c a * c b) • colIdentity (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [singleIdentity_8, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : colIdentity (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ hValuePos_44, ∑ b ∈ hValuePos_44, (c a * c b) • colIdentity (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, singleIdentity_8]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem aevalEqOne_5 (c : K → K) (hc : ∀ ν ∈ hValuePos_44, c ν ≠ 0) :
    aeval A (univGtPow hValuePos_44 c) * aeval A (univGtPow hValuePos_44 (fun ν => (c ν)⁻¹)) = 1 := by
  have h := hZImpl (univGtPow hValuePos_44 c * univGtPow hValuePos_44 (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, evalIdentity_430 c (hsub hν), evalIdentity_430 _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem aevalIff_17 (c : K → K) (h0 : (0 : K) ∈ hValuePos_44) (hc0 : c 0 = 1)
    (oneLeExpExp : ∀ ν ∈ hValuePos_44, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (univGtPow hValuePos_44 c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ hValuePos_44, μ ≠ 0 → aeval A (submoduleInProof_23 hValuePos_44 μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (submoduleInProof_23 hValuePos_44 μ) * aeval A (univGtPow hValuePos_44 c) ^ k = (c μ) ^ k • aeval A (submoduleInProof_23 hValuePos_44 μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, projEqEval A Ω hValuePos_44 hZImpl hsub _ hμ, eval_pow, evalIdentity_430 c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, submodulePhiReplace_3] at e2
      have e3Impl : ((c μ) ^ k - 1) • (aeval A (submoduleInProof_23 hValuePos_44 μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp e3Impl).resolve_left (sub_ne_zero.mpr (oneLeExpExp μ hμ hμ0 k hk))
    have ha : a = aeval A (submoduleInProof_23 hValuePos_44 0) *ᵥ a := by
      conv_lhs => rw [xEqAeval_2 A Ω hValuePos_44 hZImpl hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, aevalIdentity_576 A Ω hValuePos_44 hZImpl hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (univGtPow hValuePos_44 c) *ᵥ a = a := by
      rw [aevalEqEval_35 A _ a 0 (by rw [h, zero_smul]), evalIdentity_430 c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem ofIdEqAlgebraMap {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem aevalIdentity_784 {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← ofIdEqAlgebraMap, Polynomial.aeval_algHom_apply, ofIdEqAlgebraMap]

theorem minpolyEqZero_3 {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (splitsMinpoly : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set submoduleZMod_8 := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have hmonImpl : submoduleZMod_8.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : submoduleZMod_8.roots.Nodup := nodup_roots hsep.map
  have hprodImpl : submoduleZMod_8 = (submoduleZMod_8.roots.map fun a => X - C a).prod := splitsMinpoly.eq_prod_roots_of_monic hmonImpl
  have rEqZero : aeval (A.map (algebraMap ℚ K)) submoduleZMod_8 = 0 := by
    rw [hfK, aevalIdentity_784, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : submoduleZMod_8 ∣ P := by
    rw [hprodImpl]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, rEqZero, zero_mul]

theorem algebraMapIff_38 {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem integralClosureMembership_3 {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have rEqZero : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map rEqZero, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : LieLattice n)

theorem algebraMapIdentity_2 (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [cardIdentityIdentity_4, Matrix.map_apply, map_sum, map_mul]

theorem castInProof_52 (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [cardIdentityIdentity_4, Matrix.map_apply]

theorem qMembership_10 {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ subsemiringMvPolynomial (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem sMemEval (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (hsfImpl : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
    ∃ g g' : ℚ[X], aeval (ad L ℚ (fun i => (t i : ℚ))) g * aeval (ad L ℚ (fun i => (t i : ℚ))) g' = 1 ∧
      g.eval 0 = 1 ∧ g'.eval 0 = 1 ∧ (∀ k, ¬ p ∣ (g.coeff k).den) ∧ (∀ k, ¬ p ∣ (g'.coeff k).den) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ v)) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ v)) ∧
      (∀ m : ℕ, 0 < m → ∀ a, aeval (ad L ℚ (fun i => (t i : ℚ))) g ^ m *ᵥ a = a ↔
        ad L ℚ (fun i => (t i : ℚ)) *ᵥ a = 0) := by
  classical
  set A := ad L ℚ (fun i => (t i : ℚ)) with hA
  set f := minpoly ℚ A with hfdefImpl
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr hsfImpl
    | exact separable_iff_squarefree.mpr hsfImpl
    | exact Polynomial.separable_iff_squarefree.mpr hsfImpl
  have rEqZero : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with mvPowerSeriesPderiv
  set hValuePos_44 : Finset K := insert 0 Ω with hValuePos_34
  have hsub : Ω ⊆ hValuePos_44 := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ hValuePos_44 := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ hValuePos_44 ↔ σ ν ∈ hValuePos_44 := by
    intro σ ν
    simp only [hValuePos_34, mvPowerSeriesPderiv, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← algebraMapIff_38 f rEqZero σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ hValuePos_44, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact castInProof_52 L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [mvPowerSeriesPderiv, hfdefImpl] using h
      exact integralClosureMembership_3 (ad L ℤ t) ν h'
  obtain ⟨c, hc0, hcneImpl, hceq, hMulLeMulOfNonnegLeftIdentity_15, hHstab_6, hcR⟩ := maximalIdealLeIdeal hp hValuePos_44 h0 hint hstab
  have logHeightLeNum : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ hValuePos_44, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = univGtPow hValuePos_44 c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (univGtPow hValuePos_44 c').map (σ.toRingEquiv : K →+* K) = univGtPow hValuePos_44 c' :=
      fun σ => polynomialMapAddEq_3 σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : univGtPow hValuePos_44 c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (univGtPow hValuePos_44 c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have hTorsionOrder : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ hValuePos_44, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, hceq σ ν hν]
  obtain ⟨matrixGeneralLinearGroup_3, hgQImpl⟩ := logHeightLeNum c hceq
  obtain ⟨hTorsionOrder_2, hPowIdentity_233⟩ := logHeightLeNum _ hTorsionOrder
  have hcoefImpl : ∀ c' : K → K, (∀ ν ∈ hValuePos_44, (c' ν - 1) * (endInProof_3 hValuePos_44 ν)⁻¹ ∈ subsemiringMvPolynomial (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = univGtPow hValuePos_44 c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply denDvdZero (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (univGtPow hValuePos_44 c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [univGtPow, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine dvdMulElim_2 hp ?_ (inductionOnEmpty_8 hp _ _ fun ν hν => dvdMulElim hp (hc' ν hν) (zMembership_31 hp ?_))
    · split_ifs
      · exact zMembership_31 hp (one_mem _)
      · exact zMembership_31 hp (zero_mem _)
    · have hl := valuationSubringMemPolynomial (hValuePos_44 := hValuePos_44) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have hZImpl := minpolyEqZero_3 (K := K) A hsep (SplittingField.splits f)
  set algebraMapInProof_219 := A.map (algebraMap ℚ K) with algebraMapInProof_203
  have hAK : algebraMapInProof_219 = ad L K (fun i => (t i : K)) := by
    rw [algebraMapInProof_203, hA, algebraMapIdentity_2]; congr 1 <;> (try funext i) <;> (try simp)
  let colIdentity : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [addIdentity_2, Matrix.add_mulVec])
      (fun a x y => by simp only [matrixMapSmulEq]; exact submodulePhiReplace_3 a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have hbrImpl : ∀ x y, colIdentity x y = ad L K x *ᵥ y := fun x y => rfl
  have hderImpl : ∀ x y, algebraMapInProof_219 *ᵥ colIdentity x y = colIdentity (algebraMapInProof_219 *ᵥ x) y + colIdentity x (algebraMapInProof_219 *ᵥ y) := by
    intro x y
    simp only [hbrImpl]
    rw [hAK, mulIdentity_977, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ hValuePos_44, ∀ b ∈ hValuePos_44, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => hMulLeMulOfNonnegLeftIdentity_15 a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ hValuePos_44, ∀ b ∈ hValuePos_44, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [hMulLeMulOfNonnegLeftIdentity_15 a ha b hb (hsub hab), mul_inv]
  have hInjectiveIdentity_5 : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have algebraMapInProof_147 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have hMulIdentity_20 : (aeval A matrixGeneralLinearGroup_3).map (algebraMap ℚ K) = aeval algebraMapInProof_219 (univGtPow hValuePos_44 c) := by
    rw [← hgQImpl, algebraMapInProof_203, aevalIdentity_784]
  have realInProof_93 : (aeval A hTorsionOrder_2).map (algebraMap ℚ K) = aeval algebraMapInProof_219 (univGtPow hValuePos_44 (fun ν => (c ν)⁻¹)) := by
    rw [← hPowIdentity_233, algebraMapInProof_203, aevalIdentity_784]
  have hAlgebraMapIdentity_271 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = univGtPow hValuePos_44 c' →
      (∀ a ∈ hValuePos_44, ∀ b ∈ hValuePos_44, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply hInjectiveIdentity_5
    have hIrreducibleIdentity : (aeval A q).map (algebraMap ℚ K) = aeval algebraMapInProof_219 (univGtPow hValuePos_44 c') := by rw [← hq, algebraMapInProof_203, aevalIdentity_784]
    simp only [algebraMapInProof_147, algebraMapIdentity_2, hIrreducibleIdentity]
    have := aevalEqColIdentity algebraMapInProof_219 Ω hValuePos_44 hZImpl hsub c' hm colIdentity hderImpl (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [hbrImpl] at this
    rw [this]
  have hMvPolynomialIdentity_10 : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = univGtPow hValuePos_44 c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      evalIdentity_430 c' h0, h1]
  refine ⟨matrixGeneralLinearGroup_3, hTorsionOrder_2, ?_, hMvPolynomialIdentity_10 matrixGeneralLinearGroup_3 c hgQImpl hc0, hMvPolynomialIdentity_10 hTorsionOrder_2 _ hPowIdentity_233 (by simp [hc0]),
    hcoefImpl c (fun ν hν => (hcR ν hν).1) matrixGeneralLinearGroup_3 hgQImpl, hcoefImpl _ (fun ν hν => (hcR ν hν).2) hTorsionOrder_2 hPowIdentity_233,
    hAlgebraMapIdentity_271 matrixGeneralLinearGroup_3 c hgQImpl hmul, hAlgebraMapIdentity_271 hTorsionOrder_2 _ hPowIdentity_233 hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, hMulIdentity_20, realInProof_93, aevalEqOne_5 algebraMapInProof_219 Ω hValuePos_44 hZImpl hsub c hcneImpl, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← hInjectiveIdentity_5.eq_iff, ← hInjectiveIdentity_5.eq_iff (b := 0)]
    simp only [algebraMapInProof_147, Matrix.map_pow, hMulIdentity_20]
    have := aevalIff_17 algebraMapInProof_219 Ω hValuePos_44 hZImpl hsub c h0 hc0 hHstab_6 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [algebraMapInProof_203] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : LieLattice n)

theorem valueEqZero_1141 (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem singleIdentity_64 (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = subgroupEquiv_3 L R l := by
  rw [subgroupEquivIdentity_10]; simp [Pi.single_apply]

theorem traceIdentity_112 (a b : Fin n → ℝ) : a ⬝ᵥ (isKillingDistinct L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [subgroupEquivIdentity_10, subgroupEquivIdentity_10, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, subgroupEquivIdentity_11, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem mulEqTrace_2 (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * isKillingDistinct L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← traceIdentity_112]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem mulIdentity_1365 (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem mulIdentity_1056 (θ : Matrix (Fin n) (Fin n) ℚ) (hMulIdentity_16 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set torsionOrderInProof_2 := θ.map rR
  have hb : ∀ i, torsionOrderInProof_2 * subgroupEquiv_3 L ℝ i = ad L ℝ (fun k => torsionOrderInProof_2 k i) * torsionOrderInProof_2 := by
    intro i
    have h := congrArg (fun M => M.map rR) (hMulIdentity_16 (Pi.single i 1))
    simp only [mulIdentity_1365, algebraMapIdentity_2] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => torsionOrderInProof_2 k i := by
      funext k; simp [torsionOrderInProof_2, Matrix.mulVec_single_one]
    rw [e1, e2, singleIdentity_64] at h
    exact h
  have hAevalIdentity_30 : torsionOrderInProof_2 *ᵥ x = ∑ i, x i • (fun k => torsionOrderInProof_2 k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [subgroupEquivIdentity_10 L ℝ x, hAevalIdentity_30, sumIdentity_2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrixMapSmulEq, mul_smul_comm, smul_mul_assoc, hb]

theorem powIdentity_209 (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem ptsMembership_6 (θ β : Matrix (Fin n) (Fin n) ℚ) (hMulEqOne_10 : θ * β = 1) (hMulEqOne_8 : β * θ = 1)
    (hMulIdentity_16 : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (hJImpl : J ∈ pts L) :
    θ.map rR *ᵥ J ∈ pts L := by
  set torsionOrderInProof_2 := θ.map rR with hCardIdentity_57
  set commutesInProof_2 := β.map rR with hMulBound_33
  have h1 : torsionOrderInProof_2 * commutesInProof_2 = 1 := by rw [hCardIdentity_57, hMulBound_33, ← mulIdentity_1365, hMulEqOne_10, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : commutesInProof_2 * torsionOrderInProof_2 = 1 := by rw [hCardIdentity_57, hMulBound_33, ← mulIdentity_1365, hMulEqOne_8, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (torsionOrderInProof_2 *ᵥ x) = torsionOrderInProof_2 * ad L ℝ x * commutesInProof_2 := by
    intro x
    calc ad L ℝ (torsionOrderInProof_2 *ᵥ x) = ad L ℝ (torsionOrderInProof_2 *ᵥ x) * (torsionOrderInProof_2 * commutesInProof_2) := by rw [h1, Matrix.mul_one]
      _ = torsionOrderInProof_2 * ad L ℝ x * commutesInProof_2 := by rw [← Matrix.mul_assoc, ← mulIdentity_1056      L θ hMulIdentity_16 x]
  have hK : torsionOrderInProof_2ᵀ * isKillingDistinct L ℝ * torsionOrderInProof_2 = isKillingDistinct L ℝ := by
    ext i j
    rw [mulEqTrace_2, subgroupEquivIdentity_11]
    have e : ∀ l, (fun k => torsionOrderInProof_2 k l) = torsionOrderInProof_2 *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, singleIdentity_64, singleIdentity_64]
    have : torsionOrderInProof_2 * subgroupEquiv_3 L ℝ i * commutesInProof_2 * (torsionOrderInProof_2 * subgroupEquiv_3 L ℝ j * commutesInProof_2) = torsionOrderInProof_2 * (subgroupEquiv_3 L ℝ i * subgroupEquiv_3 L ℝ j * commutesInProof_2) := by
      calc torsionOrderInProof_2 * subgroupEquiv_3 L ℝ i * commutesInProof_2 * (torsionOrderInProof_2 * subgroupEquiv_3 L ℝ j * commutesInProof_2) = torsionOrderInProof_2 * subgroupEquiv_3 L ℝ i * (commutesInProof_2 * torsionOrderInProof_2) * subgroupEquiv_3 L ℝ j * commutesInProof_2 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hIsIntegralEqTowerTop : isKillingDistinct L ℝ * torsionOrderInProof_2 = commutesInProof_2ᵀ * isKillingDistinct L ℝ := by
    calc isKillingDistinct L ℝ * torsionOrderInProof_2 = (torsionOrderInProof_2 * commutesInProof_2)ᵀ * (isKillingDistinct L ℝ * torsionOrderInProof_2) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = commutesInProof_2ᵀ * (torsionOrderInProof_2ᵀ * isKillingDistinct L ℝ * torsionOrderInProof_2) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = commutesInProof_2ᵀ * isKillingDistinct L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := hJImpl
  refine ⟨?_, ?_⟩
  · rw [hconj, powIdentity_209 _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, powIdentity_209 _ _ _ h1 h2]
    have e : -(isKillingDistinct L ℝ * (1 + (2 : ℝ) • (torsionOrderInProof_2 * ad L ℝ J ^ 2 * commutesInProof_2))) =
        commutesInProof_2ᴴ * (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * commutesInProof_2 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (torsionOrderInProof_2 * ad L ℝ J ^ 2 * commutesInProof_2) =
          torsionOrderInProof_2 * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * commutesInProof_2 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIsIntegralEqTowerTop]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => torsionOrderInProof_2 *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem hyConnectedComponentInMem (y₀ y : Fin n → ℝ) (hy : y ∈ hermitianDomain L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (hpts : ∀ J ∈ pts L, F J ∈ pts L) (hfix : F y = y) : ∀ y' ∈ hermitianDomain L y₀, F y' ∈ hermitianDomain L y₀ := by
  intro y' hy'
  have hd : hermitianDomain L y₀ = connectedComponentIn (pts L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ pts L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (pts L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (pts L) y ⊆ pts L := by
    rintro _ ⟨z, hz, rfl⟩; exact hpts z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (pts L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem squarefreeGt (y : Fin n → ℝ) (hy : y ∈ pts L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set LamIsAlgebraicCondition := A.map rR with supportCoeff_37
  have hTryIdentity : LamIsAlgebraicCondition = ad L ℝ (fun i => (t i : ℝ)) := by rw [supportCoeff_37, algebraMapIdentity_2]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : LamIsAlgebraicCondition * ad L ℝ y = ad L ℝ y * LamIsAlgebraicCondition := by
    have h := mulIdentity_977 L ℝ y (fun i => (t i : ℝ))
    rw [ht, valueEqZero_1141] at h
    rw [hTryIdentity]; exact (sub_eq_zero.mp h.symm).symm
  have hAevalIdentity_90 : LamIsAlgebraicConditionᵀ * G = -(G * LamIsAlgebraicCondition) := by
    have hk := vecMulTransposeDotProductMulVecEq L ℝ (fun i => (t i : ℝ))
    rw [← hTryIdentity] at hk
    have hc2Impl : LamIsAlgebraicCondition * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * LamIsAlgebraicCondition := by
      have hc : Commute LamIsAlgebraicCondition (ad L ℝ y) := hcomm
      exact (Commute.one_right LamIsAlgebraicCondition).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, hc2Impl, Matrix.mul_assoc]
    exact neg_neg _
  apply squarefreeMinpoly
  intro r v hvImpl
  have hAevalIdentity_96 : (aeval A r).map rR = aeval LamIsAlgebraicCondition r := by
    rw [supportCoeff_37, ← aevalIdentity_784 (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have algebraMapInProof_147 : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) hvImpl
  simp only [algebraMapInProof_147, hAevalIdentity_96, map_zero] at hv'
  have := aevalEqZero_121 G LamIsAlgebraicCondition hG hAevalIdentity_90 r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [algebraMapInProof_147, hAevalIdentity_96]
  ext i; simpa using congrFun this i

end Dom

end PureShimura.PowerSeriesExpansions.LongLineOfPowEqOneTheory

namespace PureShimura.PowerSeriesExpansions
open Matrix Polynomial

theorem ptsConnectedComponentInSubset : PrimeSubgroupZModCondition_4 := by
  intro D p hp y hy t differentiableOnBall_4
  classical
  set A := ad D.L ℚ (zeroLocusGt t) with hA
  have isIntegralInProof_181 : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have hPtsEqConnectedComponentInSubset_2 : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  have normAddLe : (fun i => (algebraMap ℚ ℝ) (zeroLocusGt t i)) = fun i => (t i : ℝ) := by funext i; simp [zeroLocusGt]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := differentiableOnBall_4
    simp only [AdelicGaloisAction.HdImpl] at h
    have e : isAdicCompleteIdeal (zeroLocusGt t) = fun i => (t i : ℝ) := by funext i; simp [isAdicCompleteIdeal, zeroLocusGt]
    rwa [e] at h
  have hsfImpl := LongLineOfPowEqOneTheory.squarefreeGt D.L y hPtsEqConnectedComponentInSubset_2 t ht
  obtain ⟨g, g', hMulEqOne_10, hg0, hHgIdentity, hgcImpl, hConnectedComponentIn_7, hMulIdentity_16, hTorsionOrder_3, hfix⟩ := LongLineOfPowEqOneTheory.sMemEval D.L p hp t hsfImpl
  have hMulEqOne_8 : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp hMulEqOne_10
  have hNormLeX : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ LongLineOfPowEqOneTheory.subsemiringMvPolynomial (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine LongLineOfPowEqOneTheory.inductionOnEmpty_8 hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine LongLineOfPowEqOneTheory.dvdMulElim hp (LongLineOfPowEqOneTheory.qMembership_10 (hq k)) (LongLineOfPowEqOneTheory.zMembership_31 hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [isIntegralInProof_181, LongLineOfPowEqOneTheory.castInProof_52]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact LongLineOfPowEqOneTheory.denDvdZero hp _ hmem
    | exact LongLineOfPowEqOneTheory.denDvdZero hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have isRelPrimeBind : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have hMvPolynomialIdentity_49 : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := LongLineOfPowEqOneTheory.mulEqZ_7 q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have hFinrankIdentity_4 : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have hNormLePadicAlgCl : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have hMatrix_17 : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have hAy : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, LongLineOfPowEqOneTheory.algebraMapIdentity_2, LongLineOfPowEqOneTheory.valueEqZero_166, normAddLe, ht, neg_zero]
  have hOfAddIdentity_2 : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← LongLineOfPowEqOneTheory.aevalIdentity_784, LongLineOfPowEqOneTheory.aevalEqEval_35 _ _ y 0 (by rw [hAy, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have hconstInProof : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨hMatrix_17 M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact LongLineOfPowEqOneTheory.hyConnectedComponentInMem D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J hJImpl => LongLineOfPowEqOneTheory.ptsMembership_6 D.L M M' h1 h2 (hMatrix_17 M hM) J hJImpl) (by rw [hMq]; exact hOfAddIdentity_2 q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, hconstInProof θ β g rfl hg0 hMulEqOne_10 hMulEqOne_8 hMulIdentity_16, β, hconstInProof β θ g' rfl hHgIdentity hMulEqOne_8 hMulEqOne_10 hTorsionOrder_3, hMulEqOne_8, hMulEqOne_10,
    fun i j => ⟨hMvPolynomialIdentity_49 _ _ (hFinrankIdentity_4 i j), hMvPolynomialIdentity_49 _ _ (hNormLePadicAlgCl j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨isRelPrimeBind _ (hNormLeX g hgcImpl i j), isRelPrimeBind _ (hNormLeX g' hConnectedComponentIn_7 i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end PureShimura.PowerSeriesExpansions
