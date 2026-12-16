module
public import P.SmallPlaneModels.FunctionFieldReduction.FinrankGtPow
public import P.SmallPlaneModels.FunctionFieldReduction.RangeMembership

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [IsScalarTower F K L] [Algebra.IsPushout F K k L] in
private theorem mvPolynomialEqCoeff_7 (π : k →ₗ[F] F) (p : k[X]) : ∃ q : F[X], ∀ i, q.coeff i = π (p.coeff i) := by
  classical
  refine ⟨∑ i ∈ p.support, monomial i (π (p.coeff i)), fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, map_zero]

omit [Algebra F L] [IsScalarTower F k L] [IsScalarTower F K L] [Algebra.IsPushout F K k L] in
private theorem aevalIdentity_596 {π : k →ₗ[F] F} {ρ : L →ₗ[K] K}
    (hρ : ∀ c : k, ρ (algebraMap k L c) = algebraMap F K (π c)) (p : k[X]) (q : F[X])
    (hq : ∀ i, q.coeff i = π (p.coeff i)) (x u : K) :
    ρ (aeval (algebraMap K L x) p * algebraMap K L u) = aeval x q * u := by
  have hdegImpl : q.natDegree < p.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    rw [hq, coeff_eq_zero_of_natDegree_lt hN, map_zero]
  rw [aeval_eq_sum_range' (Nat.lt_succ_self _), aeval_eq_sum_range' hdegImpl, Finset.sum_mul, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq, Algebra.smul_def, Algebra.smul_def, mul_assoc, mul_assoc, ← map_pow, ← map_mul, mul_comm,
    ← Algebra.smul_def, LinearMap.map_smul, hρ, smul_eq_mul, mul_comm]

variable (F) in
theorem OrthonormalCondition.aevalIdentity_60 [submoduleInProof_4 k L] (h : R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j))
    (f : K) : ∃ (B : F[X]) (c : ι → F[X]), B ≠ 0 ∧ aeval x B * f = ∑ j, aeval x (c j) * y j := by
  classical
  set periodPairWeierstrassP_2 := algebraMap K L x
  have hmem : algebraMap K L f ∈ Submodule.span k⟮periodPairWeierstrassP_2⟯ (Set.range fun j => algebraMap K L (y j)) := by
    rw [h.submoduleEqTop_6]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  have hValuationIdentity : ∀ j, ∃ r s : k[X], s ≠ 0 ∧ aeval periodPairWeierstrassP_2 s * (a j : L) = aeval periodPairWeierstrassP_2 r := by
    intro j
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k _).mp (a j).2
    by_cases hs : aeval periodPairWeierstrassP_2 s = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hrs, hs]⟩
    · exact ⟨r, s, fun h0 => hs (by rw [h0, map_zero]), by rw [hrs, mul_div_cancel₀ _ hs]⟩
  choose r s hs hrs using hValuationIdentity
  have hB0 : (∏ j, s j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  have e0 : aeval periodPairWeierstrassP_2 (∏ j, s j) * algebraMap K L f =
      ∑ j, aeval periodPairWeierstrassP_2 (r j * ∏ i ∈ Finset.univ.erase j, s i) * algebraMap K L (y j) := by
    rw [← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← Finset.mul_prod_erase _ s (Finset.mem_univ j),
      map_mul, map_mul, ← hrs j]
    ring
  set b := (∏ j, s j).leadingCoeff
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have e1 : aeval periodPairWeierstrassP_2 (C b⁻¹ * ∏ j, s j) * algebraMap K L f =
      ∑ j, aeval periodPairWeierstrassP_2 (C b⁻¹ * (r j * ∏ i ∈ Finset.univ.erase j, s i)) * algebraMap K L (y j) := by
    simp only [map_mul (aeval periodPairWeierstrassP_2) (C b⁻¹), aeval_C, mul_assoc, e0, Finset.mul_sum]
  have h1 : (C b⁻¹ * ∏ j, s j).coeff (∏ j, s j).natDegree = 1 := by
    rw [coeff_C_mul, ← leadingCoeff, inv_mul_cancel₀ hb]
  obtain ⟨π, ρ, primrecSuccPolynomial, hρ⟩ := algebraMapIdentity_55 F K k L
  obtain ⟨B, hB⟩ := mvPolynomialEqCoeff_7 π (C b⁻¹ * ∏ j, s j)
  choose c hc using fun j => mvPolynomialEqCoeff_7 π (C b⁻¹ * (r j * ∏ i ∈ Finset.univ.erase j, s i))
  refine ⟨B, c, fun h0 => ?_, ?_⟩
  · have := hB (∏ j, s j).natDegree
    rw [h0, coeff_zero, h1, primrecSuccPolynomial] at this
    exact zero_ne_one this
  · have e2 := congrArg ρ e1
    rw [aevalIdentity_596 hρ _ B hB x f, map_sum] at e2
    rw [e2]
    exact Finset.sum_congr rfl fun j _ => aevalIdentity_596 hρ _ (c j) (hc j) x (y j)

variable (F) in
theorem OrthonormalCondition.existsBaseChangeToAffine (h : R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j)) {f : K}
    {c : ι → k[X]} (hc : algebraMap K L f = ∑ j, aeval (algebraMap K L x) (c j) * algebraMap K L (y j)) :
    ∃ c' : ι → F[X], ∀ j, (c' j).map (algebraMap F k) = c j := by
  classical
  have hli : LinearIndependent k fun q : ℕ × ι => algebraMap K L (x ^ q.1 * y q.2) := by
    simpa only [map_mul, map_pow] using h.powGt_22.linearIndependentInProof_16
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, (c j).natDegree < N :=
    ⟨Finset.univ.sup (fun j => (c j).natDegree) + 1,
      fun j => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) (Finset.mem_univ j))⟩
  have hsum : algebraMap K L f = ∑ q ∈ Finset.range N ×ˢ Finset.univ,
      (c q.2).coeff q.1 • algebraMap K L (x ^ q.1 * y q.2) := by
    rw [hc, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_eq_sum_range' (hN j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, smul_mul_assoc]
  have hcoeff : ∀ j n, (c j).coeff n ∈ Set.range (algebraMap F k) := by
    intro j n
    by_cases hn : n < N
    · exact rangeMembership_27 F hli (c := fun q => (c q.2).coeff q.1) (i := (n, j)) hsum
        (Finset.mk_mem_product (Finset.mem_range.mpr hn) (Finset.mem_univ j))
    · rw [coeff_eq_zero_of_natDegree_lt ((hN j).trans_le (not_lt.mp hn))]
      exact ⟨0, map_zero _⟩
  choose c' hc' using fun j => (mem_lifts (c j)).mp ((lifts_iff_coeff_lifts (c j)).mpr (hcoeff j))
  exact ⟨c', hc'⟩

variable (F) in
theorem OrthonormalCondition.algebraMapEqOne_3 [submoduleInProof_4 k L]
    (h : R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j)) {f : K} (hf : f ≠ 0) :
    ∃ c : F, R.valuationValueGroup (algebraMap K L (c • f)) = 1 := by
  classical
  obtain ⟨B, c, hB, e⟩ := h.aevalIdentity_60 F f
  have htrImpl : Transcendental k (algebraMap K L x) := transcendentalInProof h.spanEqTop_2.transcendental
  have e' : aeval (algebraMap K L x) (B.map (algebraMap F k)) * algebraMap K L f =
      ∑ j, aeval (algebraMap K L x) ((c j).map (algebraMap F k)) * algebraMap K L (y j) := by
    simpa only [aeval_map_algebraMap, aeval_algebraMap_apply, map_mul, map_sum] using
      congrArg (algebraMap K L) e
  have hB' : B.map (algebraMap F k) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).mpr hB
  have hordle : aeval (algebraMap K L x) (B.map (algebraMap F k)) ≠ 0 :=
    fun h0 => hB' (transcendental_iff.mp htrImpl _ h0)
  have hFLNePolynomial : algebraMap K L f ≠ 0 := (_root_.map_ne_zero _).mpr hf
  have hprodImpl := mul_ne_zero hordle hFLNePolynomial
  have hNeInProof : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Finset.univ_eq_empty, Finset.sum_empty] at e'
    exact hprodImpl e'
  obtain ⟨-, i, hi⟩ := algebraMapIdentity_51 h.spanEqTop_2.transcendental (B.map (algebraMap F k))
  obtain ⟨j, i', hj⟩ := h.aevalEqAlgebraMap_31 fun j => (c j).map (algebraMap F k)
  have hj' : R.valuationValueGroup (aeval (algebraMap K L x) (B.map (algebraMap F k)) * algebraMap K L f) =
      R.valuationValueGroup (algebraMap k L (((c j).map (algebraMap F k)).coeff i')) := by
    rw [e']
    exact hj
  simp only [coeff_map, ← IsScalarTower.algebraMap_apply] at hi hj'
  have h1 : R.valuationValueGroup (algebraMap F L (B.coeff i)) * R.valuationValueGroup (algebraMap K L f) =
      R.valuationValueGroup (algebraMap F L ((c j).coeff i')) := by
    rw [← hi, ← map_mul, hj']
  have hd : R.valuationValueGroup (algebraMap F L ((c j).coeff i')) ≠ 0 := by
    rw [← hj']
    exact (Valuation.ne_zero_iff _).mpr hprodImpl
  refine ⟨B.coeff i / (c j).coeff i', ?_⟩
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_div₀, map_mul, map_div₀,
    div_mul_eq_mul_div, h1, div_self hd]

variable (F) in
theorem AlgebraMapGenusIdentityGenusSpanEq.algebraMapEqOne_3 [submoduleInProof_4 k L] [submoduleInProof_4 cardFactorial FrameCondition] (h : R.AlgebraMapGenusIdentityGenusSpanEq K) {f : K} (hf : f ≠ 0) :
    ∃ c : F, R.valuationValueGroup (algebraMap K L (c • f)) = 1 := by
  obtain ⟨x, n, y, hy⟩ := h.existsMatrixFinrank_2
  exact hy.algebraMapEqOne_3 F hf

theorem MemTranscendentalTranscendentalData.algebraMapEqOne_3 [submoduleInProof_4 k L] [submoduleInProof_4 cardFactorial FrameCondition] {t : L} (h : R.MemTranscendentalTranscendentalData t) {f : L}
    (hf : f ≠ 0) : ∃ c : k, R.valuationValueGroup (c • f) = 1 := by
  obtain ⟨n, y, hy⟩ := h.existsMatrixFinrank_2
  have hy' : R.OrthonormalCondition (algebraMap L L t) fun j => algebraMap L L (y j) := hy
  obtain ⟨c, hc⟩ := hy'.algebraMapEqOne_3 k (K := L) hf
  exact ⟨c, hc⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
