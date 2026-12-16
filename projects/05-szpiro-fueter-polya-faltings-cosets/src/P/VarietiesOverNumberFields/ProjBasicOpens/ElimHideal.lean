module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private lemma idealIdentity_147 {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (hradImpl : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have hnfImpl : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have carrierInProof_15 : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p hnfImpl
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have hVMembership_2 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have hspanImpl : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, hspanImpl, by simp [carrierInProof_15]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      hradImpl ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have hcancelImpl : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact hVMembership_2 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero hValueNeZero hc) hcancelImpl).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, hspanImpl, by simp [carrierInProof_15]⟩

private lemma mem_basicOpen_iff_notMem_asIdeal_primeIdealOf {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma functionFieldNeOne (aevalEqEvalEval : PolynomialAlgebraMapCondition) :
    (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := aevalEqEvalEval 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (opensInProof_2 0))
  intro h1
  have hX := he x hx
  have key : schemeInProof_2.germToFunctionField (opensInProof_2 0) (e.symm (Polynomial.X - 1)) =
      schemeInProof_2.germToFunctionField (opensInProof_2 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := schemeInProof_2) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [functionFieldInProof_5, h1]
  have h2 := Scheme.germToFunctionField_injective schemeInProof_2 (opensInProof_2 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma mvPolynomialEqMul_18 {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma valueNeZero_637 (aevalEqEvalEval : PolynomialAlgebraMapCondition) (b : Fin 2) :
    aevalCoord b ≠ 0 := by
  have ht0Impl : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := unfoldFunctionField
  have ht1Impl := functionFieldNeOne aevalEqEvalEval
  have hexpImpl : aevalCoord b = functionFieldInProof_5 0 / functionFieldInProof_5 b *
      (functionFieldInProof_5 1 / functionFieldInProof_5 b) *
        (functionFieldInProof_5 1 / functionFieldInProof_5 b - functionFieldInProof_5 0 / functionFieldInProof_5 b) := by
    unfold aevalCoord mvPolynomialInProof_163
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact mvPolynomialEqMul_18 _
  have h1 : (functionFieldInProof_2 : schemeInProof_2.functionField) * (functionFieldInProof_2 - 1) ≠ 0 :=
    mul_ne_zero ht0Impl (sub_ne_zero.2 ht1Impl)
  have h2 : (functionFieldInProof_2 : schemeInProof_2.functionField)⁻¹ * (1 - functionFieldInProof_2⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero ht0Impl) (sub_ne_zero.2 fun h ↦ ht1Impl (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at hexpImpl
  fin_cases b
  · simp only [functionFieldInProof_5, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at hexpImpl
    exact h1 hexpImpl.symm
  · simp only [functionFieldInProof_5, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self ht0Impl, one_div, mul_one] at hexpImpl
    exact h2 hexpImpl.symm

theorem elimHideal : ArithmeticSchemeSettingCondition_14 := by
  intro aevalEqEvalEval heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (affineOpensInProof b).1 :=
    (projMemBasicOpen y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := aevalEqEvalEval b
  obtain ⟨h, hideal_2, hgerm⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := hgerm y hb
    rw [map_zero, map_zero] at this
    exact valueNeZero_637 aevalEqEvalEval b this.symm
  have hU0Impl : IsAffineOpen (affineOpensInProof b).1 := (affineOpensInProof b).2
  have e' : Γ(schemeInProof_2, (affineOpensInProof b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(schemeInProof_2, (affineOpensInProof b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(schemeInProof_2, (affineOpensInProof b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(schemeInProof_2, (affineOpensInProof b).1) := h
  have hIdealIdentity_63 : idealSheafData_2.ideal (affineOpensInProof b) = Ideal.span {h'} := hideal_2
  have h0Impl : h' ≠ 0 := h0
  have hradImpl : (Ideal.span {h'}).IsRadical := by
    rw [← hIdealIdentity_63, idealSheafData_2, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    idealIdentity_147 (hU0Impl.primeIdealOf ⟨y, hb⟩).asIdeal h0Impl hradImpl
  have hy : y ∈ schemeInProof_2.basicOpen g := (mem_basicOpen_iff_notMem_asIdeal_primeIdealOf hU0Impl hb g).2 hg
  let res := schemeInProof_2.presheaf.map (homOfLE (schemeInProof_2.basicOpen_le g)).op
  let _ : Algebra Γ(schemeInProof_2, (affineOpensInProof b).1) (schemeInProof_2.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk schemeInProof_2.presheaf ⟨y, hb⟩
  have hloc := hU0Impl.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (schemeInProof_2.affineBasicOpen g).1 := hy
  refine ⟨schemeInProof_2.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have hPresheafIdentity_5 : (fun i ↦ schemeInProof_2.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(schemeInProof_2, (affineOpensInProof b).1) (schemeInProof_2.presheaf.stalk y) ∘
          π := by
      funext i
      exact schemeInProof_2.presheaf.germ_res_apply _ _ _ _
    rw [hPresheafIdentity_5, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU0Impl.primeIdealOf ⟨y, hb⟩).asIdeal
      (schemeInProof_2.presheaf.stalk y), hn]
    rfl
  · rw [← idealSheafData_2.map_ideal_basicOpen (affineOpensInProof b) g, hIdealIdentity_63, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (schemeInProof_2.toRingedSpace.isUnit_res_basicOpen g) _

end Arithmetic.V.SchemeSetting
