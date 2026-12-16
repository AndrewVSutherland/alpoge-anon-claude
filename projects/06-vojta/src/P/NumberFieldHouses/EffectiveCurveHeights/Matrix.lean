import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section degreeLTInProof_3
variable {R : Type} [CommRing R]

def mvPolynomialPolynomial_5 : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem finsuppEqAdd_16 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem addEqQ {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n := by
  rw [← finsuppEqAdd_16]
  exact hP (MvPolynomial.mem_support_iff.1 hm)

theorem coeffEqOptionEquivLeft (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvPolynomialPolynomial_5 P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  rw [mvPolynomialPolynomial_5, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
  rw [Polynomial.coeff_C_mul_X_pow]

theorem coeffIdentity_122 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) : (mvPolynomialPolynomial_5 P).coeff (m 1) = P.coeff m := by
  rw [coeffEqOptionEquivLeft]
  have key : ∀ b ∈ P.support, m 1 = b 1 → b = m := by
    intro b hb hbmImpl
    have := addEqQ hP hb
    ext i
    fin_cases i <;> simp <;> omega
  by_cases hmem : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun b hb hbmImpl => if_neg fun h => hbmImpl (key b hb h))
      (fun h => absurd hmem h), if_pos rfl]
  · have h0 : P.coeff m = 0 := by
      by_contra h
      exact hmem (MvPolynomial.mem_support_iff.2 h)
    rw [h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · rw [key b hb h] at hb
      exact absurd hb hmem
    · rfl

theorem coeffIdentity_51 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (k : ℕ) :
    ∃ m, (mvPolynomialPolynomial_5 P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have := coeffIdentity_122 hP (Finsupp.single 0 (n - k) + Finsupp.single 1 k)
      (by simp; omega)
    simpa using this
  · rw [coeffEqOptionEquivLeft]
    have h1 : P.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k) = 0 := by
      by_contra h
      have := addEqQ hP (MvPolynomial.mem_support_iff.2 h)
      simp at this
      omega
    rw [h1]
    refine Finset.sum_eq_zero fun b hb => if_neg fun h => ?_
    have := addEqQ hP hb
    omega

theorem pEqQ_3 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : mvPolynomialPolynomial_5 P = mvPolynomialPolynomial_5 Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeffIdentity_122 hP m hm, ← coeffIdentity_122 hQ m hm, h]
  · have h1 : P.coeff m = 0 := by
      by_contra h'
      exact hm (addEqQ hP (MvPolynomial.mem_support_iff.2 h'))
    have h2 : Q.coeff m = 0 := by
      by_contra h'
      exact hm (addEqQ hQ (MvPolynomial.mem_support_iff.2 h'))
    rw [h1, h2]

theorem mvPolynomialEqCoeff_5 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (mvPolynomialPolynomial_5 P).coeff n := by
  rw [MvPolynomial.eval_eq', coeffEqOptionEquivLeft]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := addEqQ hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  by_cases h0 : m 0 = 0
  · rw [h0, pow_zero, mul_one, if_pos (by omega)]
  · rw [zero_pow h0, mul_zero, if_neg (by omega)]

theorem natDegreeLeTotalDegree_2 (P : MvPolynomial (Fin 2) R) :
    (mvPolynomialPolynomial_5 P).natDegree ≤ P.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeffEqOptionEquivLeft]
  refine Finset.sum_eq_zero fun m hm => if_neg fun h => ?_
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
  omega

theorem mvPolynomialIdentity_61 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (mvPolynomialPolynomial_5 P).map f = mvPolynomialPolynomial_5 (MvPolynomial.map f P) := by
  have h : (Polynomial.mapRingHom f).comp mvPolynomialPolynomial_5 = mvPolynomialPolynomial_5.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPolynomialPolynomial_5]
    · intro i
      fin_cases i <;> simp [mvPolynomialPolynomial_5]
  exact RingHom.congr_fun h P

end degreeLTInProof_3

section Homogenize
variable {K : Type} [Field K]

theorem totalDegreeLeNatDegree {Δ h : subringInProof_4 K} {n : ℕ} (hΔ : Δ.IsHomogeneous n)
    (h01Impl : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) : h.totalDegree ≤ (mvPolynomialPolynomial_5 h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  have hNeInProof : h * q ≠ 0 := fun h0 => h01Impl (by rw [h0, map_zero])
  have listHeightLog : h ≠ 0 := left_ne_zero_of_mul hNeInProof
  have hq0Impl : q ≠ 0 := right_ne_zero_of_mul hNeInProof
  have hc : (mvPolynomialPolynomial_5 (h * q)).coeff n ≠ 0 := by rwa [← mvPolynomialEqCoeff_5 hΔ]
  have hdegImpl : (mvPolynomialPolynomial_5 (h * q)).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegreeLeTotalDegree_2 _).trans hΔ.totalDegree_le) hc
  have coeffInProof_52 : (h * q).totalDegree = n := hΔ.totalDegree hNeInProof
  rw [MvPolynomial.totalDegree_mul_of_isDomain listHeightLog hq0Impl] at coeffInProof_52
  have hne' : mvPolynomialPolynomial_5 (h * q) ≠ 0 := fun h0 => hc (by rw [h0, Polynomial.coeff_zero])
  rw [map_mul] at hdegImpl hne'
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hdegImpl
  have := natDegreeLeTotalDegree_2 h
  have := natDegreeLeTotalDegree_2 q
  omega

def aevalIdentity_19 (k : ℕ) (g : K[X]) : subringInProof_4 K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) * MvPolynomial.X 1 ^ i

theorem aevalIdentityIsHomogeneous (k : ℕ) (g : K[X]) : (aevalIdentity_19 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (k - i))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) i)
  convert this using 1
  omega

theorem aevalIdentityEqP {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    mvPolynomialPolynomial_5 (aevalIdentity_19 k g) = g := by
  rw [aevalIdentity_19, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mvPolynomialPolynomial_5, Polynomial.C_mul_X_pow_eq_monomial]

theorem aevalIdentityDvdP {P : subringInProof_4 K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]} (hg : g ∣ mvPolynomialPolynomial_5 P) :
    aevalIdentity_19 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : mvPolynomialPolynomial_5 P = 0
  · have : P = 0 := pEqQ_3 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by rw [h0, map_zero])
    rw [this]
    exact dvd_zero _
  have hg0 : g ≠ 0 := fun h => h0 (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have hdegImpl : g.natDegree + r.natDegree ≤ n := by
    rw [← Polynomial.natDegree_mul hg0 hr0, ← hr]
    exact (natDegreeLeTotalDegree_2 P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * aevalIdentity_19 r.natDegree r, ?_⟩
  refine pEqQ_3 hP ?_ ?_
  · have := (aevalIdentityIsHomogeneous g.natDegree g).mul
      ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (n - g.natDegree - r.natDegree)).mul
        (aevalIdentityIsHomogeneous r.natDegree r))
    convert this using 1
    omega
  · rw [map_mul, map_mul, map_pow, aevalIdentityEqP le_rfl, aevalIdentityEqP le_rfl, hr]
    simp [mvPolynomialPolynomial_5]

theorem gcdStrictBound [DecidableEq K] {Δ Φ : subringInProof_4 K} {D e c μ : ℕ} (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : subringInProof_4 K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ) (hNeInProof : mvPolynomialPolynomial_5 Δ ≠ 0) :
    (gcd (mvPolynomialPolynomial_5 Φ) (mvPolynomialPolynomial_5 Δ)).natDegree + c < μ := by
  set g := gcd (mvPolynomialPolynomial_5 Φ) (mvPolynomialPolynomial_5 Δ) with hgdef
  have hg0 : g ≠ 0 := fun h => hNeInProof (by rw [hgdef, gcd_eq_zero_iff] at h; exact h.2)
  have hne' : aevalIdentity_19 g.natDegree g ≠ 0 := by
    intro h
    apply hg0
    rw [← aevalIdentityEqP (le_refl g.natDegree), h, map_zero]
  have := hR _ (aevalIdentityDvdP hΔ (gcd_dvd_right _ _)) (aevalIdentityDvdP hΦ (gcd_dvd_left _ _))
  rwa [(aevalIdentityIsHomogeneous g.natDegree g).totalDegree hne'] at this

end Homogenize

section PreorderMatrixRankBoundElimLamData
variable {R : Type} [CommRing R]

def polynomialMonomial_4 {n : ℕ} (v : Fin n → R) : R[X] := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem polynomialMonomialIdentity_2 {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polynomialMonomial_4 v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  rw [polynomialMonomial_4, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun (e : (b : ℕ) = i) => h (e ▸ b.2)

theorem polynomialMonomialEqP {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polynomialMonomial_4 (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [polynomialMonomialIdentity_2]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeffEqZero_48 {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0) (hq : q.natDegree ≤ b)
    (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def addCasesInProof (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def matrixInProof_245 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (addCasesInProof e D δ φ j).coeff i

theorem matrixIdentity_222 {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (matrixInProof_245 e D δ φ).map f = matrixInProof_245 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Matrix.map_apply, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_left]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  | right j =>
    simp only [Matrix.map_apply, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_right]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem addCasesEqPolynomialMonomial (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • addCasesInProof e D δ φ j = polynomialMonomial_4 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
      polynomialMonomial_4 (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  rw [Fin.sum_univ_add]
  simp only [addCasesInProof, Fin.addCases_left, Fin.addCases_right, polynomialMonomial_4, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] <;> ring

theorem matrixEqAddCases (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (matrixInProof_245 e D δ φ).mulVec c i = (∑ j, c j • addCasesInProof e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, matrixInProof_245, Polynomial.finsetSum_coeff, mul_comm]

theorem addCasesEqZero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e)
    (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) : (addCasesInProof e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases with
  | left j =>
    have := j.2
    rw [addCasesInProof, Fin.addCases_left, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  | right j =>
    have := j.2
    rw [addCasesInProof, Fin.addCases_right, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

end PreorderMatrixRankBoundElimLamData

section degreeLTInProof_4
variable {K : Type} [Field K]

theorem natDegreeLeAdd_2 {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (hValueNonneg : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (matrixInProof_245 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have listHeightLog : h ≠ 0 := left_ne_zero_of_mul hValueNonneg
  have hValueNonneg_5 : δ' ≠ 0 := right_ne_zero_of_mul hValueNonneg
  set k := h.natDegree with hk
  have hNatDegreeBound_3 : k + δ'.natDegree ≤ D := by rw [← Polynomial.natDegree_mul listHeightLog hValueNonneg_5]; exact hδ
  have hw : ∀ w : degreeLT K k, ∀ i, k ≤ i → (w : K[X]).coeff i = 0 := fun w i hi =>
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 w.2) (by exact_mod_cast hi))
  have hu : ∀ w : degreeLT K k, ∀ i, e ≤ i → ((w : K[X]) * φ').coeff i = 0 := by
    intro w i hi
    by_cases h0 : φ' = 0
    · rw [h0, mul_zero, Polynomial.coeff_zero]
    · have : k + φ'.natDegree ≤ e := by rw [← Polynomial.natDegree_mul listHeightLog h0]; exact hφ
      exact coeffEqZero_48 (hw w)               le_rfl i (by omega)
  have hvImpl : ∀ w : degreeLT K k, ∀ i, D ≤ i → ((w : K[X]) * -δ').coeff i = 0 := by
    intro w i hi
    rw [mul_neg, Polynomial.coeff_neg, coeffEqZero_48 (hw w) le_rfl i (by omega), neg_zero]
  let Ψ : degreeLT K k →ₗ[K] (Fin (e + D) → K) :=
    { toFun := fun w => Fin.addCases (fun j : Fin e => ((w : K[X]) * φ').coeff j)
        (fun j : Fin D => ((w : K[X]) * -δ').coeff j)
      map_add' := by
        intro w w'
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_add, add_mul, Polynomial.coeff_add,
          Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      map_smul' := by
        intro a w
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_smul, smul_mul_assoc, Polynomial.coeff_smul,
          Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply] }
  have hLinearMapEqBy_2 : ∀ w, Ψ w ∈ LinearMap.ker (matrixInProof_245 e D (h * δ') (h * φ')).mulVecLin := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [matrixEqAddCases, addCasesEqPolynomialMonomial]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]
    rw [polynomialMonomialEqP (hu w), polynomialMonomialEqP (hvImpl w)]
    have : (w : K[X]) * φ' * (h * δ') + (w : K[X]) * -δ' * (h * φ') = 0 := by ring
    rw [this, Polynomial.coeff_zero, Pi.zero_apply]
  have hInjectiveEqBy_8 : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    have hz : (w : K[X]) * -δ' = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < D
      · have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.zero_apply] at this
        exact this
      · exact hvImpl w i (not_lt.1 hi)
    have : (w : K[X]) = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · exact h'
      · exact absurd (neg_eq_zero.1 h') hValueNonneg_5
    exact Subtype.ext this
  have hle : Module.finrank K (degreeLT K k) ≤
      Module.finrank K (LinearMap.ker (matrixInProof_245 e D (h * δ') (h * φ')).mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective (f := Ψ.codRestrict _ hLinearMapEqBy_2)
      (fun a b hab => hInjectiveEqBy_8 (congrArg Subtype.val hab))
  rw [(Polynomial.degreeLTEquiv K k).finrank_eq, Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixInProof_245 e D (h * δ') (h * φ')).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

theorem addLeGcd [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D) (hValueNonneg : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) : e + D ≤ (gcd φ δ).natDegree + (matrixInProof_245 e D δ φ).rank := by
  set g := gcd φ δ with hg
  have hg0 : g ≠ 0 := fun h => hValueNonneg (((gcd_eq_zero_iff _ _).1 h).2)
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd hValueNonneg
  have hMulBound_32 : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have hMulZeroDistinct_3 : δ / g ≠ 0 := fun h => hValueNonneg (by rw [← hMulBound_32, h, mul_zero])
  have hdegImpl : g.natDegree + (δ / g).natDegree = D := by rw [← Polynomial.natDegree_mul hg0 hMulZeroDistinct_3, hMulBound_32, hδ]
  set s := (δ / g).natDegree with hs
  have hkerImpl : ∀ c ∈ LinearMap.ker (matrixInProof_245 e D δ φ).mulVecLin,
      polynomialMonomial_4 (fun j : Fin e => c (Fin.castAdd D j)) * δ + polynomialMonomial_4 (fun j : Fin D => c (Fin.natAdd e j)) * φ
        = 0 := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [← addCasesEqPolynomialMonomial]
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < e + D
    · have := congrFun hc ⟨i, hi⟩
      rwa [matrixEqAddCases] at this
    · rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.coeff_smul, addCasesEqZero hδ.le hφ j (not_lt.1 hi), smul_zero]
  let Θ : LinearMap.ker (matrixInProof_245 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] (Fin D → K) :=
    { toFun := fun x j => (x.1 : Fin (e + D) → K) (Fin.natAdd e j) + (x.2 : K[X]).coeff j
      map_add' := by
        intro x y
        funext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Polynomial.coeff_add]
        ring
      map_smul' := by
        intro a x
        funext j
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, Polynomial.coeff_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hr' : ∀ i, s ≤ i → r.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hr) (by exact_mod_cast hi))
    have hV : polynomialMonomial_4 (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      have hfunImpl : (fun j : Fin D => c (Fin.natAdd e j)) = fun j : Fin D => (-r).coeff j := by
        funext j
        have := congrFun hx j
        simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [Polynomial.coeff_neg]
        exact eq_neg_of_add_eq_zero_left this
      rw [hfunImpl, polynomialMonomialEqP (fun i hi => by rw [Polynomial.coeff_neg, hr' i (by omega), neg_zero])]
    have hU := hkerImpl c hc
    rw [hV] at hU
    have h1 : δ / g ∣ r * (φ / g) := by
      refine ⟨polynomialMonomial_4 (fun j : Fin e => c (Fin.castAdd D j)), ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (r * (φ / g)) = r * (g * (φ / g)) := by ring
        _ = r * φ := by rw [hφg]
        _ = polynomialMonomial_4 (fun j : Fin e => c (Fin.castAdd D  j)) * δ := by linear_combination (-1 : K[X]) * hU
        _ = g * (δ / g * polynomialMonomial_4 (fun j : Fin e => c (Fin.castAdd D j))) := by nth_rw 1 [← hMulBound_32]; ring
    have h2 : δ / g ∣ r := hcop.symm.dvd_of_dvd_mul_right h1
    have hr0 : r = 0 := by
      by_contra hNeInProof
      have h3 := Polynomial.natDegree_le_of_dvd h2 hNeInProof
      have h4 : r.natDegree < s := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hNeInProof]
        exact Polynomial.mem_degreeLT.1 hr
      omega
    rw [hr0, neg_zero] at hV
    rw [hr0, neg_zero, zero_mul, add_zero] at hU
    have hU0Impl : polynomialMonomial_4 (fun j : Fin e => c (Fin.castAdd D j)) = 0 := by
      rcases mul_eq_zero.1 hU with h' | h'
      · exact h'
      · exact absurd h' hValueNonneg
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j =>
        have := congrArg (fun p => p.coeff j) hU0Impl
        simpa [polynomialMonomialIdentity_2] using this
      | right j =>
        have := congrArg (fun p => p.coeff j) hV
        simpa [polynomialMonomialIdentity_2] using this
    subst hc0 hr0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  rw [Module.finrank_prod, Module.finrank_fin_fun, (Polynomial.degreeLTEquiv K s).finrank_eq,
    Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixInProof_245 e D δ φ).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

end degreeLTInProof_4

end Arithmetic.D
