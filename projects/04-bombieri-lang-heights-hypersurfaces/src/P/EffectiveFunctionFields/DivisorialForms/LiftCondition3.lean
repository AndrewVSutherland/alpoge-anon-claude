import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace liftCondition_135

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem eNNRealEqProd_5 (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    eNNReal_2 d u = arithmeticEqMvPolynomial d u * ∏ k, (u k)⁻¹ := by
  unfold eNNReal_2 arithmeticEqMvPolynomial
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem aevalMemAdjoin {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ArithmeticCondition_2 O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem aevalMemO_20 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem aevalIdentity_42 (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : ArithmeticCondition_11 D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem derivationEqAlgebraMap_4 (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have hdegImpl : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra hNeInProof
    push Not at hNeInProof
    exact hdegImpl ((totalDegree_eq_zero_iff _ q).mpr hNeInProof)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem univMembership (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem eNNRealMemO (hCoeffMemL : CharZeroValuationSubringCondition_10) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : ArithmeticCondition_11 D z) (ha : ArithmeticCondition_46 O z i) (u : Fin n → K) : z i * eNNReal_2 D u ∈ O := by
  have hb := fun x => hCoeffMemL K O n z D i hz hD ha x
  unfold eNNReal_2
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have hdetImpl : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [hdetImpl]
  apply univMembership
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem fieldIdentity (hF : EtaleCoordinatesAlgOfSizeCondition) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : arithmeticEqMvPolynomial D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      ArithmeticCondition_11 D' z ∧ ∀ u, eNNReal_2 D u = eNNReal_2 D' u * arithmeticEqMvPolynomial D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [eNNRealEqProd_5, eNNRealEqProd_5, h3]
  ring

theorem isTranscendenceBasisIntermediate_6 (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem updateAeval (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (hDegreeOfNeZero : degreeOf i q ≠ 0) (hC : ArithmeticCondition_2 O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    ArithmeticCondition_46 O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with ratFunc_83
  have hzO : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using aevalMemAdjoin O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, hzO⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with hBEqMatrix
  set a := c.divMonomial (Finsupp.single i 1) with hAEqAdd_2
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have hb0Impl : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have hbiImpl : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (hbiImpl m (mem_support_iff.mpr hm))
    simp [z, hji]
  have hPrimeNatAbs : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply hb0Impl
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have hq0Impl : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) hq0Impl hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (hbiImpl m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ hPrimeNatAbs
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have ha1Impl := (O.valuation_le_one_iff _).mpr (aevalMemO_20 O z hzO a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl ha1Impl
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end liftCondition_135

theorem liftCondition_135 : LiftCondition_146 := by
  intro hAD hCoeffMemL hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have hSpanGtWithLp : ArithmeticCondition_11 (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := liftCondition_135.derivationEqAlgebraMap_4 q hq
    set z := Function.update X.τ i (aeval X.τ q) with ratFunc_83
    have hjacImpl : arithmeticEqMvPolynomial (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 hSpanGtWithLp i _, liftCondition_135.aevalIdentity_42 _ _ hSpanGtWithLp]
    have hMapZeroDistinct_2 : arithmeticEqMvPolynomial (⇑X.D) z ≠ 0 := by
      rw [hjacImpl]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := liftCondition_135.fieldIdentity hF _ z hMapZeroDistinct_2
    have htbImpl := liftCondition_135.isTranscendenceBasisIntermediate_6 X.τ z X.basis hzi
    have ltIffLeAndNe := liftCondition_135.updateAeval O X.τ q i hdi hC hlt hu
    have hZcLeLog_2 : z i = aeval X.τ q := by simp [z]
    have hz0Impl : z i ≠ 0 := by
      rw [hZcLeLog_2]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i hz0Impl ltIffLeAndNe, fun u => ?_⟩
    have hmem := liftCondition_135.eNNRealMemO hCoeffMemL O z D' i htbImpl hD' ltIffLeAndNe u
    rw [hrel u, hjacImpl, ← hZcLeLog_2, ← mul_assoc]
    exact mul_mem hmem (liftCondition_135.aevalMemAdjoin O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with ratFunc_83
    have inlInProof_60 : X.τ l ≠ 0 := hτ.ne_zero l
    have hzlImpl : z l = (X.τ l)⁻¹ := by simp [z]
    have hjacImpl : arithmeticEqMvPolynomial (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 hSpanGtWithLp l _, Derivation.leibniz_inv, hSpanGtWithLp l l, hzlImpl]
      simp
    have hz0Impl : z l ≠ 0 := by rw [hzlImpl]; exact inv_ne_zero inlInProof_60
    have hMapZeroDistinct_2 : arithmeticEqMvPolynomial (⇑X.D) z ≠ 0 := by rw [hjacImpl]; simp [hz0Impl]
    obtain ⟨hzi, D', hD', hrel⟩ := liftCondition_135.fieldIdentity hF _ z hMapZeroDistinct_2
    have htbImpl := liftCondition_135.isTranscendenceBasisIntermediate_6 X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l hz0Impl hl, fun u => ?_⟩
    have hmem := liftCondition_135.eNNRealMemO hCoeffMemL O z D' l htbImpl hD' hl u
    have hzO : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, hjacImpl]
    have he : eNNReal_2 (fun a => D' a) u * -z l ^ 2 = (z l * eNNReal_2 D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ hzO)

end Arithmetic.MilnorWood.TupleHeightInequality
