import P.BombieriLangHeights.HeightTransferSites.IsCMConditionCoeffConditionCondition

noncomputable section

namespace Arithmetic.LogarithmicHeights

open MvPolynomial

section Jacobian

variable {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)

def arithmeticEqMvPolynomial (u : Fin n → K) : K := (Matrix.of fun i j => D j (u i)).det

def integralIdentity (u : Fin n → K) : K := (Matrix.of fun i j => D j (u i) / u i).det

theorem integralIdentityEqProd (u : Fin n → K) : integralIdentity D u = arithmeticEqMvPolynomial D u * (∏ i, u i)⁻¹ := by
  have h : (Matrix.of fun i j => D j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => D j (u i) := by
    ext i j
    simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [integralIdentity, h, Matrix.det_mul, Matrix.det_diagonal, arithmeticEqMvPolynomial, Finset.prod_inv_distrib, mul_comm]

theorem mvPolynomialIdentity_9 (δ : Derivation ℚ K K) (w : Fin n → K) (P : MvPolynomial (Fin n) ℚ) :
    δ (aeval w P) = ∑ k, aeval w (pderiv k P) * δ (w k) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using δ.map_algebraMap a
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval w), map_zero, mul_ite, ite_mul, mul_one,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    have e : ∀ k, w j * (aeval w (pderiv k p) * δ (w k)) = aeval w (pderiv k p) * w j * δ (w k) :=
      fun k => by ring
    simp only [e]
    ring_nf

end Jacobian

section DepSubalgebraEndDegreeDepData

variable {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)

theorem aevalMemAdjoin (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) {w : Fin n → K} (hw : ∀ l, w l ∈ O)
    (P : MvPolynomial (Fin n) ℚ) : aeval w P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p j hp => simpa using mul_mem hp (hw j)

theorem valuationEqOne_178 (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) {c : ℚ} (hc : c ≠ 0) :
    O.valuation (algebraMap ℚ K c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have hNeInProof : O.valuation (algebraMap ℚ K c) ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using hc)
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hNeInProof)).1 h2)

theorem monicEqZero (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) (htop : O ≠ ⊤) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) {w : Fin n → K} (hw : ∀ l, w l ∈ O) :
    ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ O.valuation (aeval w P) < 1 := by
  by_contra hcon
  push Not at hcon
  have hvalImpl : ∀ P : MvPolynomial (Fin n) ℚ, P ≠ 0 → O.valuation (aeval w P) = 1 := fun P hP =>
    le_antisymm ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O hO hw P)) (hcon P hP)
  have hind : AlgebraicIndependent ℚ w := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    have h1 := hvalImpl P hP0
    rw [hP, map_zero] at h1
    exact zero_ne_one h1
  have hbasis : IsTranscendenceBasis ℚ w :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le
  have hL : ∀ y ∈ IntermediateField.adjoin ℚ (Set.range w), y ∈ O := by
    intro y hy
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    show aeval w P / aeval w Q ∈ O
    by_cases hQ : Q = 0
    · simp [hQ]
    · rw [← O.valuation_le_one_iff, map_div₀, hvalImpl Q hQ, div_one, O.valuation_le_one_iff]
      exact aevalMemAdjoin O hO hw P
  let L := IntermediateField.adjoin ℚ (Set.range w)
  have halg : Algebra.IsAlgebraic L K := hbasis.isAlgebraic_field
  let : Algebra L O := ((algebraMap L K).codRestrict O fun y => hL y y.2).toAlgebra
  have : IsScalarTower L O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply htop
  rw [eq_top_iff]
  intro a _
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((halg.isAlgebraic a).isIntegral.tower_top (A := O))
  exact hy ▸ y.2

theorem mvPolynomialLtTotalDegree {P : MvPolynomial (Fin n) ℚ} {i : Fin n} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨m, hm, hdegImpl⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.2
    (mt support_eq_empty.1 h)) fun s : Fin n →₀ ℕ => s.sum fun _ e => e
  rw [totalDegree, hdegImpl]
  have hc : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    have h1 := mem_support_iff.1 hm
    rw [coeff_pderiv] at h1
    exact left_ne_zero_of_mul h1
  have h2 := le_totalDegree (mem_support_iff.2 hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem fEqAlgebraMap {P : MvPolynomial (Fin n) ℚ} (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [hs]
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hs (Finsupp.ext h').symm
    have key := coeff_pderiv (i := i) P (s - Finsupp.single i 1)
    rw [h i, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at key
    change (0 : ℚ) = P.coeff s * _ at key
    have hNeInProof : ((s - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.1 key.symm).resolve_right hNeInProof

theorem supportCoeffEqOne_6 (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) {w : Fin n → K} (hw : ∀ l, w l ∈ O)
    {P₀ : MvPolynomial (Fin n) ℚ} (hP₀ : P₀ ≠ 0) (hv₀ : O.valuation (aeval w P₀) < 1) :
    ∃ (P : MvPolynomial (Fin n) ℚ) (i : Fin n), O.valuation (aeval w P) < 1 ∧
      O.valuation (aeval w (pderiv i P)) = 1 := by
  classical
  have hS : ∃ d, ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ O.valuation (aeval w P) < 1 ∧ P.totalDegree = d :=
    ⟨_, P₀, hP₀, hv₀, rfl⟩
  obtain ⟨P, hP, hPv, hNatDegreeLeN⟩ := Nat.find_spec hS
  have hminImpl : ∀ Q : MvPolynomial (Fin n) ℚ, Q ≠ 0 → Q.totalDegree < P.totalDegree →
      O.valuation (aeval w Q) = 1 := fun Q hQ hlt =>
    le_antisymm ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O hO hw Q))
      (not_lt.1 fun h => Nat.find_min hS (by rw [← hNatDegreeLeN]; exact hlt) ⟨Q, hQ, h, rfl⟩)
  obtain ⟨i, hi⟩ : ∃ i, pderiv i P ≠ 0 := by
    by_contra h
    push Not at h
    have hc := fEqAlgebraMap h
    have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP (by rw [hc, h0, C_0])
    rw [hc, aeval_C, valuationEqOne_178 O hO hc0] at hPv
    exact lt_irrefl _ hPv
  exact ⟨P, i, hPv, hminImpl _ hi (mvPolynomialLtTotalDegree hi)⟩

variable (D : Fin n → Derivation ℚ K K)

theorem integralIdentityNeValuation (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) (htop : O ≠ ⊤) [IsDiscreteValuationRing O]
    {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) {π : O} (hπ : Irreducible π) {w : Fin n → K}
    (hw : ∀ l, w l ∈ O) (hJImpl : arithmeticEqMvPolynomial D w ≠ 0) :
    ∃ u : Fin n → K, integralIdentity D u ≠ 0 ∧ O.valuation (arithmeticEqMvPolynomial D w) ≤ O.valuation (π : K) * O.valuation (integralIdentity D u) := by
  classical
  obtain ⟨P₀, hP₀, hv₀⟩ := monicEqZero O hO htop hz hw
  obtain ⟨P, i, hPv, hci⟩ := supportCoeffEqOne_6 O hO hw hP₀ hv₀
  let c : Fin n → K := fun k => aeval w (pderiv k P)
  let u := Function.update w i (aeval w P)
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun a j => D j (w a)
  have mulLeAdd : (Matrix.of fun a j => D j (u a)) = A.updateRow i (∑ k, c k • A k) := by
    ext a j
    by_cases hai : a = i
    · subst hai
      simp [u, A, c, mvPolynomialIdentity_9, Finset.sum_apply]
    · simp [u, A, hai]
  have formallyUnramifiedInProof_5 : arithmeticEqMvPolynomial D u = c i * arithmeticEqMvPolynomial D w := by
    rw [arithmeticEqMvPolynomial, mulLeAdd, Matrix.det_updateRow_sum, smul_eq_mul]
    rfl
  have hMatrixDetDistinct_3 : arithmeticEqMvPolynomial D u ≠ 0 := by
    rw [formallyUnramifiedInProof_5]
    refine mul_ne_zero (fun h0 => ?_) hJImpl
    change aeval w (pderiv i P) = 0 at h0
    rw [h0, map_zero] at hci
    exact zero_ne_one hci
  have hu0 : ∀ l, u l ≠ 0 := by
    intro l hl
    exact hMatrixDetDistinct_3 (Matrix.det_eq_zero_of_row_eq_zero l fun j => by simp [hl])
  have hprodImpl : ∏ l, u l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hu0 l
  have hvol : arithmeticEqMvPolynomial D u = integralIdentity D u * ∏ l, u l := by rw [integralIdentityEqProd, inv_mul_cancel_right₀ hprodImpl]
  refine ⟨u, by rw [integralIdentityEqProd]; exact mul_ne_zero hMatrixDetDistinct_3 (inv_ne_zero hprodImpl), ?_⟩
  have hs : aeval w P ∈ O := aevalMemAdjoin O hO hw P
  have pullInProof_24 : O.valuation (aeval w P) ≤ O.valuation (π : K) := by
    have hmax : (⟨aeval w P, hs⟩ : O) ∈ IsLocalRing.maximalIdeal O := (O.valuation_lt_one_iff _).2 hPv
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ, Ideal.mem_span_singleton'] at hmax
    obtain ⟨t, ht⟩ := hmax
    have ht' : (t : K) * π = aeval w P := by simpa using congrArg Subtype.val ht
    rw [← ht', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one t)
  have hP : O.valuation (∏ l, u l) ≤ O.valuation (π : K) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    have hrestImpl : ∏ l ∈ Finset.univ.erase i, u l ∈ O :=
      prod_mem fun l hl => by
        rw [show u l = w l from Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _]
        exact hw l
    refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hrestImpl)).trans ?_
    simpa [u] using pullInProof_24
  calc O.valuation (arithmeticEqMvPolynomial D w) = O.valuation (arithmeticEqMvPolynomial D u) := by rw [formallyUnramifiedInProof_5, map_mul, hci, one_mul]
    _ = O.valuation (∏ l, u l) * O.valuation (integralIdentity D u) := by    rw [hvol, map_mul, mul_comm]
    _ ≤ O.valuation (π : K) * O.valuation (integralIdentity D u) := mul_le_mul_left hP _

end DepSubalgebraEndDegreeDepData

end Arithmetic.LogarithmicHeights
