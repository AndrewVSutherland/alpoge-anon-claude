import Mathlib

noncomputable section

namespace ExplicitBounds

open Polynomial Module

section
variable {R : Type} [CommRing R]

def polynomialMonomial_3 {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem polynomialMonomialIdentity {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polynomialMonomial_3 v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [polynomialMonomial_3, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

theorem polynomialMonomialEqP_2 {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polynomialMonomial_3 (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [polynomialMonomialIdentity]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeffEqZero_48 {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def addCasesInProof (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def matrixInProof_245 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (addCasesInProof e D δ φ j).coeff i

theorem matrixIdentity_222 {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (matrixInProof_245 e D δ φ).map f = matrixInProof_245 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [matrixInProof_245, addCasesInProof, ← coeff_map, Polynomial.map_mul]

theorem addCasesEqPolynomialMonomial (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • addCasesInProof e D δ φ j =
      polynomialMonomial_3 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomialMonomial_3 (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, addCasesInProof, Fin.addCases_left, Fin.addCases_right,
    polynomialMonomial_3, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

theorem matrixEqAddCases (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (matrixInProof_245 e D δ φ).mulVec c i = (∑ j, c j • addCasesInProof e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, matrixInProof_245, finsetSum_coeff, mul_comm]

theorem addCasesEqZero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (addCasesInProof e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [addCasesInProof, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

private theorem matrixIffPolynomialMonomial {e D : ℕ} {δ φ : R[X]}
    (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e) (c : Fin (e + D) → R) :
    (matrixInProof_245 e D δ φ).mulVec c = 0 ↔
      polynomialMonomial_3 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomialMonomial_3 (fun j : Fin D => c (Fin.natAdd e j)) * φ = 0 := by
  rw [← addCasesEqPolynomialMonomial]
  refine ⟨fun hc ↦ ?_, fun hc ↦ funext fun i ↦ by simp [matrixEqAddCases, hc]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < e + D
  · simpa [matrixEqAddCases] using congrFun hc ⟨i, hi⟩
  · simp [finsetSum_coeff, addCasesEqZero hδ hφ _ (not_lt.1 hi)]

private theorem coeffEqZero_79 {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

private def linearMapLcoeff (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

section
variable {K : Type} [Field K]

theorem natDegreeLeAdd_2 {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (hValueNonneg : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (matrixInProof_245 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have listHeightLog : h ≠ 0 := left_ne_zero_of_mul hValueNonneg
  have hValueNonneg_5 : δ' ≠ 0 := right_ne_zero_of_mul hValueNonneg
  set k := h.natDegree
  have hAddBound_22 : k + δ'.natDegree ≤ D := (natDegree_mul listHeightLog hValueNonneg_5).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | hEqOrNe_2
    · simp
    · have := (natDegree_mul listHeightLog hEqOrNe_2).symm.le.trans hφ
      exact coeffEqZero_48 (fun _ ↦ coeffEqZero_79 hw) le_rfl i (by omega)
  have hvImpl : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
    coeffEqZero_48 (fun _ ↦ coeffEqZero_79 hw) (natDegree_neg δ').le i
      (by omega)
  let Ψ : degreeLT K k →ₗ[K] Fin (e + D) → K :=
    LinearMap.pi (Fin.addCases
      (fun j : Fin e ↦ lcoeff K j ∘ₗ LinearMap.mulRight K φ' ∘ₗ (degreeLT K k).subtype)
      (fun j : Fin D ↦ lcoeff K j ∘ₗ LinearMap.mulRight K (-δ') ∘ₗ (degreeLT K k).subtype))
  have hkerImpl :
      LinearMap.range Ψ ≤ LinearMap.ker (matrixInProof_245 e D (h * δ') (h * φ')).mulVecLin := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrixIffPolynomialMonomial hδ hφ]
    simp only [Ψ, LinearMap.pi_apply, Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply,
      lcoeff_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    rw [polynomialMonomialEqP_2 (hu w hw), polynomialMonomialEqP_2 (hvImpl w hw)]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ hw0
    have : w * -δ' = 0 := by
      ext i
      rcases lt_or_ge i D with hi | hi
      · rw [coeff_zero]
        have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simpa only [Ψ, LinearMap.pi_apply, Fin.addCases_right, LinearMap.comp_apply, lcoeff_apply,
          LinearMap.mulRight_apply, Submodule.subtype_apply, Pi.zero_apply, mul_neg, coeff_neg,
          neg_eq_zero] using this
      · exact hvImpl w hw i hi
    simpa [hValueNonneg_5, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono hkerImpl)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (matrixInProof_245 e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

theorem addLeGcd [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D)
    (hValueNonneg : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (matrixInProof_245 e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ hValueNonneg ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd hValueNonneg
  have hMulBound_32 : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have hValueNonneg_5 : δ / g ≠ 0 := fun h ↦ hValueNonneg (by rw [← hMulBound_32, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 hValueNonneg_5, hMulBound_32, hδ]
  let Θ :
      LinearMap.ker (matrixInProof_245 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (linearMapLcoeff D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hvImpl : polynomialMonomial_3 (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← polynomialMonomialEqP_2 (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, coeffEqZero_79 hr (by omega), neg_zero]]
      refine congrArg polynomialMonomial_3 (funext fun j ↦ ?_)
      simpa [Θ, linearMapLcoeff, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (matrixIffPolynomialMonomial hδ.le hφ c).1 hc
    rw [hvImpl] at hu
    set u := polynomialMonomial_3 (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * hMulBound_32 - hu⟩
      by_contra hNeInProof
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) hNeInProof
      have := (natDegree_lt_iff_degree_lt hNeInProof).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [hValueNonneg] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, polynomialMonomialIdentity] using congrArg (coeff · j) hu0
      | right j => simpa [polynomialMonomialIdentity] using congrArg (coeff · j) hvImpl
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixInProof_245 e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end ExplicitBounds
