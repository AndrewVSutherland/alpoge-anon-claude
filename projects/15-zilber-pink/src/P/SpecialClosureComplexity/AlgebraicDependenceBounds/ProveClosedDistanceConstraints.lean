import P.SpecialClosureComplexity.AlgebraicDependenceBounds.CoeffXSubCMulLmul
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.OptionEquivLeftSingleZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.W.CardDvdOfInjectiveClosureUnionTheory
open MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

theorem adjoinLeSubmodule (δ : Derivation ℚ ℂ ℂ) {K S : Subfield ℂ} (h : ∀ a ∈ K, a ∈ S ∧ δ a ∈ S) {x : ℂ} (hx : x ∈ S) (hi : IsIntegral K x) :
    δ x ∈ S := by
  have h0 : ∀ p : Polynomial K, Polynomial.aeval x p ∈ S := fun p => by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (h _ (p.coeff i).2).1 (pow_mem hx i)
  have h1 : ∀ p : Polynomial K, δ (Polynomial.aeval x p) - Polynomial.aeval x p.derivative * δ x ∈ S := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; convert add_mem hp hq using 1; ring
    | monomial n a =>
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow, map_mul, map_natCast]
      convert mul_mem (pow_mem hx n) (show δ (algebraMap K ℂ a) ∈ S from (h _ a.2).2) using 1
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  have h2 := mul_mem (inv_mem (h0 (minpoly K x).derivative)) (neg_mem (h1 (minpoly K x)))
  rwa [minpoly.aeval, map_zero, zero_sub, neg_neg, inv_mul_cancel_left₀
    ((minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))] at h2

variable {e : ℕ} {t : Fin e → ℂ} {δ : Fin e → Derivation ℚ ℂ ℂ} {O : ValuationSubring ℂ}
theorem subfieldIffMvPolynomial {x : ℂ} : x ∈ subfieldInProof_5 t ↔ ∃ p q : MvPolynomial (Fin e) AlgebraicNumbersImpl, x = aeval t p / aeval t q := by
  rw [← IntermediateField.mem_adjoin_range_iff, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    Subfield.closure_union, show Set.range (algebraMap AlgebraicNumbersImpl ℂ) = (AlgebraicNumbersImpl : Set ℂ) from Subtype.range_coe, Subfield.closure_eq]
  rfl
theorem natAbsEqFactorial (hd : Dual t δ) (j : Fin e) (p : MvPolynomial (Fin e) AlgebraicNumbersImpl) : δ j (aeval t p) = aeval t (pderiv j p) := by
  simpa using EqZeroOfDvdOfEvalOfRealLeOneTheory.inrLeCard (δ j) t j j 0 (fun o => by
    rw [hd j o]
    by_cases e : o = j
    · simp [e]
    · rw [if_neg (Ne.symm e), pderiv_X_of_ne e]; simp) p
theorem adjugateEqDet (hO : InvariantKernel.MvPolynomialAevalCondition_7 t O) (p : MvPolynomial (Fin e) AlgebraicNumbersImpl) (ρ : ℂ) : ρ * aeval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O := by
  have := hO (map AlgebraicNumbersImpl.subtype p) (fun μ => by rw [coeff_map]; exact (_ : AlgebraicNumbersImpl).2) ρ
  rw [eval_map] at this
  simp only [coeff_map] at this
  exact this
theorem subfieldMembership_4 (hd : Dual t δ) (j : Fin e) (x : ℂ) (hx : x ∈ subfieldInProof_5 t) : δ j x ∈ subfieldInProof_5 t := by
  obtain ⟨p, q, rfl⟩ := subfieldIffMvPolynomial.1 hx
  have h : ∀ p : MvPolynomial (Fin e) AlgebraicNumbersImpl, aeval t p ∈ subfieldInProof_5 t := fun p => subfieldIffMvPolynomial.2 ⟨p, 1, by simp⟩
  rw [Derivation.leibniz_div, natAbsEqFactorial hd, natAbsEqFactorial hd]
  exact mul_mem (pow_mem (inv_mem (h _)) _) (sub_mem (mul_mem (h _) (h _)) (mul_mem (h _) (h _)))
theorem algebraMapIdentity (hd : Dual t δ) : InvariantKernel.AlgebraicIndependentUnivCondition_2 t δ 1 (subfieldInProof_5 t) := by
  intro O hO f hf j
  obtain ⟨p, q, rfl⟩ := subfieldIffMvPolynomial.1 hf
  have h : ∀ p : MvPolynomial (Fin e) AlgebraicNumbersImpl, aeval t p ≠ 0 → (aeval t p)⁻¹ * δ j (aeval t p) ∈ O := fun p p0 => by
    rw [natAbsEqFactorial hd, adjugateEqDet hO]
    intro μ
    have := mul_mem ((adjugateEqDet hO p _).1 (by rw [inv_mul_cancel₀ p0]; exact one_mem O) (μ + Finsupp.single j 1)) (natCast_mem O (μ j + 1))
    simpa [coeff_pderiv, mul_assoc] using this
  by_cases p0 : aeval t p = 0
  · simp [p0]
  by_cases q0 : aeval t q = 0
  · simp [q0]
  convert sub_mem (h p p0) (h q q0) using 1
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  simp

theorem rtImpl {c : ℂ} (hc : c ∈ AlgebraicNumbersImpl) {d : ℕ} (d0 : 0 < d) : ∃ b ∈ AlgebraicNumbersImpl, b ^ d = c := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c d0
  exact ⟨b, IsIntegral.of_pow d0 hc, rfl⟩
theorem fMemTop_2 (hO : InvariantKernel.MvPolynomialAevalCondition_7 t O) {x : ℂ} (hx : x ∈ subfieldInProof_5 t) : ∃ c ∈ AlgebraicNumbersImpl, O.valuation c = O.valuation x := by
  have h : ∀ p : MvPolynomial (Fin e) AlgebraicNumbersImpl, ∃ c ∈ AlgebraicNumbersImpl, O.valuation c = O.valuation (aeval t p) := fun p => by
    by_cases p0 : aeval t p = 0
    · exact ⟨0, zero_mem _, by rw [p0]⟩
    obtain ⟨ν, n1, n2Impl⟩ := p.support.exists_max_image (fun μ => O.valuation (p.coeff μ : ℂ))
      (support_nonempty.2 fun h => p0 (by rw [h, map_zero]))
    have le : ∀ a b : ℂ, a ≠ 0 → (a⁻¹ * b ∈ O ↔ O.valuation b ≤ O.valuation a) := fun a b a0 => by
      rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0))]
    have c0 : (p.coeff ν : ℂ) ≠ 0 := by simpa using mem_support_iff.1 n1
    refine ⟨_, (p.coeff ν).2, le_antisymm ((le _ _ p0).1 ((adjugateEqDet hO p _).1 ((le _ _ p0).2 le_rfl) ν))
      ((le _ _ c0).1 ((adjugateEqDet hO p _).2 fun μ => (le _ _ c0).2 ?_))⟩
    by_cases hμ : μ ∈ p.support
    · exact n2Impl μ hμ
    · simp [notMem_support_iff.1 hμ]
  obtain ⟨p, q, rfl⟩ := subfieldIffMvPolynomial.1 hx
  obtain ⟨a, a1, a2⟩ := h p
  obtain ⟨b, b1Impl, b2Impl⟩ := h q
  exact ⟨a / b, div_mem a1 b1Impl, by rw [map_div₀, map_div₀, a2, b2Impl]⟩
theorem val (hO : InvariantKernel.MvPolynomialAevalCondition_7 t O) {x : ℂ} (hx : IsIntegral (subfieldInProof_5 t) x) : ∃ c ∈ AlgebraicNumbersImpl, O.valuation c = O.valuation x := by
  classical
  by_cases x0 : x = 0
  · exact ⟨0, zero_mem _, by rw [x0]⟩
  obtain ⟨p, p0, hp⟩ := hx.isAlgebraic
  have key : ∀ i d, 0 < d → p.coeff (i + d) ≠ 0 → O.valuation ((p.coeff i : ℂ) * x ^ i) =
      O.valuation ((p.coeff (i + d) : ℂ) * x ^ (i + d)) → ∃ c ∈ AlgebraicNumbersImpl, O.valuation c = O.valuation x := fun i d d0 h0 h => by
    obtain ⟨c, c1, c2⟩ := fMemTop_2 hO (div_mem (p.coeff i).2 (p.coeff (i + d)).2)
    obtain ⟨b, b1Impl, rfl⟩ := rtImpl c1 d0
    refine ⟨b, b1Impl, (pow_left_inj₀ zero_le' zero_le' d0.ne').1 ?_⟩
    rw [add_comm i d, pow_add, add_comm d i, ← mul_assoc, map_mul, map_mul, map_mul] at h
    rw [← map_pow, c2, map_div₀, mul_right_cancel₀ ((map_ne_zero _).2 (pow_ne_zero _ x0)) h,
      mul_div_cancel_left₀ _ ((map_ne_zero _).2 (by simpa using h0)), map_pow]
  obtain ⟨k, n1, n2Impl⟩ := p.support.exists_max_image (fun i => O.valuation ((p.coeff i : ℂ) * x ^ i)) (Polynomial.support_nonempty.2 p0)
  by_contra hn
  have h1 := O.valuation.map_sum_eq_of_lt (f := fun i => (p.coeff i : ℂ) * x ^ i) n1 fun i hi => by
    obtain ⟨i1Impl, i2Impl⟩ := Finset.mem_sdiff.1 hi
    refine lt_of_le_of_ne (n2Impl i i1Impl) fun h => hn ?_
    rcases lt_or_gt_of_ne (Finset.notMem_singleton.1 i2Impl) with h' | h' <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h'
    · exact key i (d + 1) d.succ_pos (Polynomial.mem_support_iff.1 n1) h
    · exact key k (d + 1) d.succ_pos (Polynomial.mem_support_iff.1 i1Impl) h.symm
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hp
  rw [show ∑ i ∈ p.support, (p.coeff i : ℂ) * x ^ i = 0 from hp, map_zero, eq_comm, map_eq_zero] at h1
  exact mul_ne_zero (by simpa using Polynomial.mem_support_iff.1 n1) (pow_ne_zero _ x0) h1

theorem polynomialIdentity_2 (hd : Dual t δ) (E : IntermediateField (subfieldInProof_5 t) ℂ) (L : IntermediateField E ℂ) [FiniteDimensional (subfieldInProof_5 t) E]
    [FiniteDimensional E L] [IsGalois E L] {ν : ℕ} (h : InvariantKernel.AlgebraicIndependentUnivCondition_2 t δ ν E.toSubfield) :
    InvariantKernel.AlgebraicIndependentUnivCondition_2 t δ (ν * Module.finrank E L) L.toSubfield := by
  intro O hO f hf j
  have vIdentity_4 : ∀ a ∈ subfieldInProof_5 t, a ∈ E := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have IdealIsAdicCompleteCondition : ∀ a ∈ E, a ∈ L := fun a ha => L.algebraMap_mem ⟨a, ha⟩
  have rangeNatDegree_23 : ∀ a ∈ AlgebraicNumbersImpl, a ∈ E := fun a ha => vIdentity_4 a ((le_sup_left : AlgebraicNumbersImpl ≤ subfieldInProof_5 t) ha)
  have al : ∀ x ∈ L, IsIntegral (subfieldInProof_5 t) x := fun x hx =>
    isIntegral_trans (A := E) x ((IsIntegral.of_finite E (⟨x, hx⟩ : L)).map L.val)
  have contDiffAtInProof : ∀ x ∈ E, δ j x ∈ E := fun x hx =>
    adjoinLeSubmodule (δ j) (S := E.toSubfield) (fun a ha => ⟨vIdentity_4 a ha, vIdentity_4 _ (subfieldMembership_4 hd j a ha)⟩) hx (al x (IdealIsAdicCompleteCondition x hx))
  have matrixIdentityToLieHom : ∀ x ∈ L, δ j x ∈ L := fun x hx =>
    adjoinLeSubmodule (δ j) (S := L.toSubfield) (fun a ha => ⟨IdealIsAdicCompleteCondition _ (vIdentity_4 a ha), IdealIsAdicCompleteCondition _ (vIdentity_4 _ (subfieldMembership_4 hd j a ha))⟩) hx (al x hx)
  have key : ∀ ε ∈ E, ε⁻¹ ∉ O → ∀ u ∈ L, u ∈ O → Module.finrank E L * ε * (ν * δ j u) ∈ O := fun ε e1 e2 u u1 primrecGtUnpair => by
    let A := O.comap (algebraMap E ℂ)
    let _ : Algebra A L := ((algebraMap E L).comp (algebraMap A E)).toAlgebra
    have := IsScalarTower.of_algebraMap_eq' (R := A) (S := E) (A := L) rfl
    let D : L →+ L := AddMonoidHom.mk' (fun x => ⟨ν * δ j x, mul_mem (natCast_mem L ν) (matrixIdentityToLieHom _ x.2)⟩) fun x y =>
      Subtype.ext (by simp [mul_add])
    exact IsTorsionFreeIffTorsionEqBotCoeffTheory.algebraMapMemV (A := A) (K := E) (V := O.comap (algebraMap L ℂ)) (fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩) D
      (fun x y => Subtype.ext (by
        show (ν : ℂ) * δ j (x * y) = x * (ν * δ j y) + y * (ν * δ j x)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring))
      (fun a => ⟨⟨⟨ν * δ j a.1, mul_mem (natCast_mem E ν) (contDiffAtInProof _ a.1.2)⟩, by
        show (ν : ℂ) * δ j a.1 ∈ O
        by_cases a0 : (a.1 : ℂ) = 0
        · simp [a0]
        · simpa [mul_assoc, a0] using mul_mem (h O hO _ a.1.2 j) (show (a.1 : ℂ) ∈ O from a.2)⟩, rfl⟩)
      (ε := ⟨ε, e1⟩) (fun ⟨a, ha⟩ => e2 ((show (a.1 : ℂ) = ε⁻¹ from congrArg Subtype.val ha) ▸ (show (a.1 : ℂ) ∈ O from a.2)))
      (u := ⟨u, u1⟩) primrecGtUnpair
  by_cases pairIdentity : f = 0
  · simp [pairIdentity]
  obtain ⟨c, c1, c2⟩ := val hO (al f hf)
  have v0 : O.valuation f ≠ 0 := (map_ne_zero _).2 pairIdentity
  have c0 : c ≠ 0 := (map_ne_zero O.valuation).1 (c2 ▸ v0)
  generalize hw : ((ν * Module.finrank E L : ℕ) : ℂ) * (δ j f / f) = w
  have hMinpolyIdentity_7 : w ∈ L := hw ▸ mul_mem (natCast_mem L _) (div_mem (matrixIdentityToLieHom f hf) hf)
  obtain ⟨b', b4Impl, b2Impl⟩ := val hO (al w hMinpolyIdentity_7)
  obtain ⟨b, b1Impl, rfl⟩ := rtImpl b4Impl two_pos
  by_contra hn
  have b3Impl : b ∉ O := fun hb => hn (by rw [← O.valuation_le_one_iff, ← b2Impl, O.valuation_le_one_iff]; exact pow_mem hb 2)
  have b0Impl : b ≠ 0 := fun h => b3Impl (h ▸ zero_mem O)
  have h1 := mul_mem (key b⁻¹ (inv_mem (rangeNatDegree_23 b b1Impl)) (by rwa [inv_inv]) (c⁻¹ * f) (mul_mem (inv_mem (IdealIsAdicCompleteCondition _ (rangeNatDegree_23 c c1))) hf)
    (by rw [← O.valuation_le_one_iff, map_mul, map_inv₀, c2, inv_mul_cancel₀ v0]))
    (show c / f ∈ O by rw [← O.valuation_le_one_iff, map_div₀, c2, div_self v0])
  have h2 : δ j (c⁻¹ * f) = c⁻¹ * δ j f := by
    rw [Derivation.leibniz, EqZeroOfDvdOfEvalOfRealLeOneTheory.aevalElim (δ j) ⟨c⁻¹, inv_mem c1⟩, smul_zero, add_zero, smul_eq_mul]
  rw [show (_ : ℂ) * _ = b⁻¹ * w by rw [h2, ← hw]; push_cast; field_simp, ← O.valuation_le_one_iff, map_mul, ← b2Impl, ← map_mul, sq,
    inv_mul_cancel_left₀ b0Impl, O.valuation_le_one_iff] at h1
  exact b3Impl h1

theorem existsGaloisClosureFinrankDvdFactorial {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (E : IntermediateField K ℂ) [FiniteDimensional K E] :
    ∃ L : IntermediateField K ℂ, E ≤ L ∧ FiniteDimensional K L ∧ IsGalois K L ∧
      Module.finrank K L ∣ (Module.finrank K E).factorial := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K E
  have hi := IsIntegral.of_finite K θ
  have sep := (minpoly.irreducible hi).separable
  have sp := IsAlgClosed.splits ((minpoly K θ).map (algebraMap K ℂ))
  have := IntermediateField.adjoin_rootSet_isSplittingField sp
  have := Fact.mk sp
  refine ⟨IntermediateField.adjoin K ((minpoly K θ).rootSet ℂ), ?_, Polynomial.IsSplittingField.finiteDimensional _ (minpoly K θ),
    IsGalois.of_separable_splitting_field sep, ?_⟩
  · refine (IntermediateField.lift_top K E).ge.trans ?_
    rw [← hθ, IntermediateField.lift_adjoin_simple]
    refine IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hi, ?_⟩))
    exact (Polynomial.aeval_algHom_apply E.val θ _).trans (by rw [minpoly.aeval, map_zero])
  · rw [(Polynomial.IsSplittingField.algEquiv _ (minpoly K θ)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep,
      ← (Field.primitive_element_iff_minpoly_natDegree_eq K θ).1 hθ, ← Polynomial.card_rootSet_eq_natDegree sep sp,
      ← Fintype.card_perm, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_dvd_of_injective _ (Polynomial.Gal.galActionHom_injective _ ℂ)

theorem algebraMapIffIntegralClosure : InvariantKernel.MvPolynomialIdealCondition_4 := by
  refine fun e t δ hd => ⟨algebraMapIdentity hd, fun E ν μ E' _ _ h hμ => ?_⟩
  obtain ⟨L, h1, _, _, m, rfl⟩ : ∃ L : IntermediateField E ℂ, E' ≤ L ∧ FiniteDimensional E L ∧ IsGalois E L ∧
      Module.finrank E L ∣ μ := by
    rcases hμ with hμ | hμ
    · exact ⟨E', le_rfl, ‹_›, hμ⟩
    · obtain ⟨L, a, b, c, d⟩ := existsGaloisClosureFinrankDvdFactorial E'
      exact ⟨L, a, b, c, d.trans hμ⟩
  intro O hO f hf j
  rw [← mul_assoc, mul_comm _ m, Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem O m) (polynomialIdentity_2 hd E L h O hO f (h1 hf) j)

end PureShimura.W.CardDvdOfInjectiveClosureUnionTheory
