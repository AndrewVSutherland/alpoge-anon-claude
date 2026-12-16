module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem isWeightedHomogeneous_14 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem isWeightedHomogeneous_13 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem sumMemIsWeightedHomogeneous {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem isWeightedHomogeneous_19 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem isWeightedHomogeneous_18 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem isWeightedHomogeneous_21 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem isWeightedHomogeneous_17 {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem pderivIsWeightedHomogeneous_2 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem expandIsWeightedHomogeneous (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sumMemIsWeightedHomogeneous _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem finsuppEqAdd_4 (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (Arithmetic.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]

theorem isWeightedHomogeneous_10 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (mvPolynomialInProof_232 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    isWeightedHomogeneous_19 (expandIsWeightedHomogeneous p h) (by simpa using h.pow p)
  unfold mvPolynomialInProof_232
  exact sumMemIsWeightedHomogeneous _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def rangeCoeff_25 (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem rangeCoeffEqZero_2 {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : rangeCoeff_25 T u v Q j = 0 := by
  unfold rangeCoeff_25
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem polynomialEqRange_9 {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (rangeCoeff_25 T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have hiTImpl : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel hiTImpl]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rangeCoeff_25, map_sum, Finset.sum_mul]

def polynomialInProof_107 (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := rangeCoeff_25 T u v Q j
  map_add' Q₁ Q₂ := by simp only [rangeCoeff_25, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [rangeCoeff_25, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section isWeightedHomogeneous_56
variable (p : ℕ) [Fact p.Prime]

theorem powEqAlgebraMap_20 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ContainsSpecialLinearCardCondition_3 p l m Ψ ^ p = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Ψ) ^ p +
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Ψ) ^ p := by
  have : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t) : intermediateFieldFrame p) ^ p = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [ContainsSpecialLinearCardCondition_3, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem polynomialIdentity_64 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    polynomialAlgebraMap p a b l m Ψ = Polynomial.C (ContainsSpecialLinearCardCondition_3 p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Ψ) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Ψ)) := by
  rw [powEqAlgebraMap_20]
  simp only [polynomialAlgebraMap, polynomialPderiv, polynomialPderiv_2, map_add, map_sub, map_mul]
  ring

theorem existsIsWeightedHomogeneous_2 {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (hcaseImpl : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (ContainsSpecialLinearCardCondition_3 p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) g ∧
      (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ)).IsWeightedHomogeneous
          (Arithmetic.Roth.wt a b) (p * g + p * (a + b)) := by
  have hP : (castRingHomInProof p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := isWeightedHomogeneous_17 _ hΦ
  have hX : (pderiv 0 (castRingHomInProof p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ - a) := by
    simpa [Arithmetic.Roth.wt] using pderivIsWeightedHomogeneous_2 hP 0
  have hY : (pderiv 1 (castRingHomInProof p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ - b) := by
    simpa [Arithmetic.Roth.wt] using pderivIsWeightedHomogeneous_2 hP 1
  have hc : (castRingHomMvPolynomial p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * δ) :=
    isWeightedHomogeneous_17 _ (isWeightedHomogeneous_10 p hΦ)
  have hA : (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * b + p * δ) :=
    isWeightedHomogeneous_14
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 1).pow p)).mul hc)
      (by simp [Arithmetic.Roth.wt])
  have hB : (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * a + p * δ) :=
    isWeightedHomogeneous_14
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 0).pow p)).mul hc)
      (by simp [Arithmetic.Roth.wt])
  rcases hcaseImpl with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [ContainsSpecialLinearCardCondition_3]
      exact (isWeightedHomogeneous_21 hX _).add
        (isWeightedHomogeneous_21 (isWeightedHomogeneous_14 hY (by rw [hab])) _)
    · refine isWeightedHomogeneous_19
        (isWeightedHomogeneous_21 (isWeightedHomogeneous_14 hA ?_) _)
        (isWeightedHomogeneous_21 (isWeightedHomogeneous_14 hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [ContainsSpecialLinearCardCondition_3]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact isWeightedHomogeneous_21 hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact isWeightedHomogeneous_18 (isWeightedHomogeneous_21
          (isWeightedHomogeneous_14 hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [ContainsSpecialLinearCardCondition_3]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact isWeightedHomogeneous_21 hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact isWeightedHomogeneous_21 (isWeightedHomogeneous_14 hA (by zify [ha]; ring)) _

theorem isUnitInProof_92 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : intermediateFieldFrame p}
    (hh : h.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) 0) (hNeInProof : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [finsuppEqAdd_4] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => hNeInProof (by rw [hC, h0, map_zero])).map C

def eeInProof (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem injectiveInProof_21 : Function.Injective eeInProof := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [eeInProof] at h0 h1
  exact Prod.ext h0 h1

def evalIdentity_65 (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev ArithmeticRelativeFormCarrier (a b E T : ℕ) : Type := (j : Fin (T + 1)) → evalIdentity_65 p a b E j → intermediateFieldAlgebraicClosure p

def polynomialInProof_52 (a b E T : ℕ) (f : ArithmeticRelativeFormCarrier p a b E T) (j : Fin (T + 1)) : intermediateFieldFrame p :=
  ∑ q : evalIdentity_65 p a b E j, monomial (eeInProof q.1) (f j q)

def ofCoords (a b E T : ℕ) : ArithmeticRelativeFormCarrier p a b E T →ₗ[intermediateFieldAlgebraicClosure p] submoduleBinaryPolynomial p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (polynomialInProof_52 p a b E T f j)
  map_add' f g := by simp [polynomialInProof_52, Finset.sum_add_distrib]
  map_smul' c f := by simp [polynomialInProof_52, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem ofCoordsEqPolynomial {a b E T : ℕ} (f : ArithmeticRelativeFormCarrier p a b E T) (j : Fin (T + 1)) :
    (ofCoords p a b E T f).coeff j = polynomialInProof_52 p a b E T f j := by
  simp only [ofCoords, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem ofCoordsEqZero {a b E T : ℕ} (f : ArithmeticRelativeFormCarrier p a b E T) {j : ℕ} (hj : T < j) :
    (ofCoords p a b E T f).coeff j = 0 := by
  simp only [ofCoords, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem ofCoords_2 {a b E T : ℕ} (f : ArithmeticRelativeFormCarrier p a b E T) : CoeffIsWeightedHomogeneousCondition p a b E (ofCoords p a b E T f) := by
  intro j
  by_cases hjT : j < T + 1
  · have hc : (ofCoords p a b E T f).coeff j = polynomialInProof_52 p a b E T f ⟨j, hjT⟩ := ofCoordsEqPolynomial f ⟨j, hjT⟩
    rw [hc]
    constructor
    · refine sumMemIsWeightedHomogeneous _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold evalIdentity_65 at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [finsuppEqAdd_4, ← hq.2]
        simp [eeInProof, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold evalIdentity_65 at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [ofCoordsEqZero f (by omega)]
    exact ⟨isWeightedHomogeneous_13 rfl _, fun _ => rfl⟩

theorem ofCoordsLeT {a b E T : ℕ} (f : ArithmeticRelativeFormCarrier p a b E T) : (ofCoords p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => ofCoordsEqZero f (by exact_mod_cast hj)

theorem ofCoordsNeZero {a b E T : ℕ} {f : ArithmeticRelativeFormCarrier p a b E T} (hf : f ≠ 0) : ofCoords p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : submoduleBinaryPolynomial p => (P.coeff j).coeff (eeInProof q.1)) h0
  simp only [ofCoordsEqPolynomial, Polynomial.coeff_zero, MvPolynomial.coeff_zero, polynomialInProof_52, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (injectiveInProof_21 he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem finrankEqRange (a b E T : ℕ) : Module.finrank (intermediateFieldAlgebraicClosure p) (ArithmeticRelativeFormCarrier p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then rangeFilter a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (evalIdentity_65 p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold evalIdentity_65 rangeFilter
  split_ifs <;> simp

theorem rangeCoeffIsWeightedHomogeneous {a b E T isUnitInProof j : ℕ} {u v : intermediateFieldFrame p} {Q : submoduleBinaryPolynomial p} (hQ : CoeffIsWeightedHomogeneousCondition p a b E Q)
    (hu : u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) isUnitInProof)
    (hvImpl : v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b))) (hj : j ≤ T) :
    (rangeCoeff_25 T u v Q j).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E + T * isUnitInProof - j * (isUnitInProof + p * (a + b))) := by
  unfold rangeCoeff_25
  refine sumMemIsWeightedHomogeneous _ _ fun i hi => ?_
  have hiTImpl : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact isWeightedHomogeneous_13 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact isWeightedHomogeneous_13 (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : intermediateFieldFrame p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) 0 := by
    rw [← map_natCast (C : intermediateFieldAlgebraicClosure p →+* intermediateFieldFrame p)]
    exact isWeightedHomogeneous_C _ _
  refine isWeightedHomogeneous_14 ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((isWeightedHomogeneous_18 hvImpl).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * isUnitInProof ≤ T * isUnitInProof := Nat.mul_le_mul_right isUnitInProof hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (isUnitInProof + p * (a + b)) ≤ E + T * isUnitInProof := by nlinarith
  zify [hE, hiTImpl, hji, h3]
  ring

end isWeightedHomogeneous_56

theorem xDistinct_8 {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem hcaseHcount (isWeightedHomogeneous_50 : PrimeCoprimeCondition_5) (isWeightedHomogeneous_45 : PrimeIsUnitCondition_3) (isWeightedHomogeneous_46 : PrimeIsRelPrimeCondition) : PrimeZModCondition_33 := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ hNeInProof hrel hcaseImpl hcountImpl
  have hh : (castRingHomInProof p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := isWeightedHomogeneous_17 _ hΦ
  have hlt : Module.finrank (intermediateFieldAlgebraicClosure p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → intermediateFieldAlgebraicClosure p) <
      Module.finrank (intermediateFieldAlgebraicClosure p) (ArithmeticRelativeFormCarrier p a b E T) := by
    rw [finrankEqRange, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact hcountImpl
  by_cases hu : IsUnit (castRingHomInProof p Φ)
  · obtain ⟨f, hf, -⟩ := xDistinct_8
      (0 : ArithmeticRelativeFormCarrier p a b E T →ₗ[intermediateFieldAlgebraicClosure p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → intermediateFieldAlgebraicClosure p)) hlt
    exact ⟨ofCoords p a b E T f, ofCoordsNeZero hf, ofCoords_2 f, ofCoordsLeT f,
      0, 0, 0, fun _ => 0, isWeightedHomogeneous_13 rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (isUnitInProof_92 p ha hb (h0 ▸ hh) hNeInProof)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have hAddStrictBound_2 : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have hLeTransIdentity_47 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, hvImpl⟩ := existsIsWeightedHomogeneous_2 p l m hΦ hAddStrictBound_2 hLeTransIdentity_47 hcaseImpl
  rw [polynomialIdentity_64]
  have hugImpl : (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p * g) := by
    simpa using hg.pow p
  have hEvalIdentity_2 : IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) (castRingHomInProof p Φ) := hrel.pow_left
  generalize ContainsSpecialLinearCardCondition_3 p l m Φ ^ p = u at hugImpl hEvalIdentity_2 ⊢
  generalize (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ) -
    C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ)) = v at hvImpl ⊢
  choose L hL using fun j : Fin (T + 1) => isWeightedHomogeneous_50 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (castRingHomInProof p Φ) ha hb hab hdvd hNeInProof hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((polynomialInProof_107 T u v j).restrictScalars (intermediateFieldAlgebraicClosure p)).comp (ofCoords p a b E T))
  obtain ⟨f, hf, hF⟩ := xDistinct_8 F hlt
  refine ⟨ofCoords p a b E T f, ofCoordsNeZero hf, ofCoords_2 f, ofCoordsLeT f,
    u ^ T, T * (p * g), T, fun j => rangeCoeff_25 T u v (ofCoords p a b E T f) j,
    by simpa using hugImpl.pow T, hEvalIdentity_2.pow_left, fun j => ?_,
    polynomialEqRange_9 u v (ofCoordsLeT f)⟩
  beta_reduce
  by_cases hjT : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (rangeCoeffIsWeightedHomogeneous (ofCoords_2 f) hugImpl hvImpl hjT) hz
    rw [← mul_tsub]
    exact this
  · rw [rangeCoeffEqZero_2 (by omega)]
    exact dvd_zero _

end Arithmetic.Roth.WittDerivationOperator
