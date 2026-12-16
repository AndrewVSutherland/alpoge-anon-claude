module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.IntegralCondition_2
open MvPolynomial

private theorem aevalMembership_37 {k E ι : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (F' : IntermediateField k E) (v : ι → E) (hvImpl : ∀ i, v i ∈ F') (g : MvPolynomial ι ℚ) :
    aeval v g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hvImpl i)

private theorem mvPolynomialInductionOnMem_2 {k E ι : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (F' : IntermediateField k E) (ψ : MvPolynomial ι ℚ →+* E) (hvImpl : ∀ i, ψ (X i) ∈ F')
    (g : MvPolynomial ι ℚ) : ψ g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h := eq_ratCast (ψ.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h
    rw [h]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hvImpl i)

private theorem mvPolynomialRingHomExtEq {ι B : Type} [Field B]
    (f g : MvPolynomial ι ℚ →+* B) (h : ∀ i, f (X i) = g (X i)) (p : MvPolynomial ι ℚ) : f p = g p := by
  have hfg : f = g := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) h
    have h1 := eq_ratCast (f.comp MvPolynomial.C) c
    have h2 := eq_ratCast (g.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  rw [hfg]

theorem existsNumberFieldSubalgebra_2 {k E C : Type} [Field k] [NumberField k] [Field E] [Field C] [CharZero C]
    [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C] [IsScalarTower k E C] {r : ℕ}
    (F : IntermediateField k E) [FiniteDimensional k F] (y : Fin (r + 1) → C) (hd : MvPolynomialAevalCondition_27 F y)
    {N : ℕ} (γ : Fin N → E) {K' : Type} [Field K'] [CharZero K'] (ι : K' →+* C)
    (hι : ∀ t : K', ∃ P Q : MvPolynomial (Fin (r + 1) ⊕ Fin N) ℚ,
      aeval (Sum.elim y fun j => algebraMap E C (γ j)) Q ≠ 0 ∧
        ι t * aeval (Sum.elim y fun j => algebraMap E C (γ j)) Q = aeval (Sum.elim y fun j => algebraMap E C (γ j)) P)
  :
    ∃ (F' : Type) (_ : Field F') (_ : NumberField F'), ∀ A : Subalgebra ℚ K', A.FG → Nonempty (A →ₐ[ℚ] F') := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let F' : IntermediateField k E := F ⊔ IntermediateField.adjoin k (Set.range γ)
  haveI : FiniteDimensional k (IntermediateField.adjoin k (Set.range γ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k F' := IntermediateField.finiteDimensional_sup _ _
  haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap k F').injective
  haveI : FiniteDimensional ℚ F' := Module.Finite.trans k F'
  refine ⟨F', inferInstance, ⟨⟩, fun A hA => ?_⟩
  obtain ⟨s, rfl⟩ := hA
  choose P Q hQ hPQ using hι
  set z : Fin (r + 1) ⊕ Fin N → C := Sum.elim y fun j => algebraMap E C (γ j) with hz
  let sub : MvPolynomial (Fin (r + 1) ⊕ Fin N) ℚ →ₐ[ℚ] MvPolynomial (Fin (r + 1)) E :=
    aeval (Sum.elim X fun j => MvPolynomial.C (γ j))
  have hAevalIdentity_145 : ∀ g, aeval y (sub g) = aeval z g := fun g =>
    mvPolynomialRingHomExtEq ((aeval y).toRingHom.comp sub.toRingHom) (aeval z).toRingHom
      (fun i => by cases i <;> simp [sub, z]) g
  have hEvalEqAeval_4 : ∀ (x : Fin (r + 1) → E) g, eval x (sub g) = aeval (Sum.elim x γ) g := fun x g =>
    mvPolynomialRingHomExtEq ((eval x).comp sub.toRingHom) (aeval (Sum.elim x γ)).toRingHom
      (fun i => by cases i <;> simp [sub]) g
  let q : MvPolynomial (Fin (r + 1)) E := ∏ t ∈ s, sub (Q t)
  have hq : aeval y q ≠ 0 := by
    simp only [q, map_prod, hAevalIdentity_145]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hQ t
  obtain ⟨x, hxF, evalDerivative_2, hrel⟩ := hd q hq
  let L := Localization.Away q
  have hunit : ∀ t : (s : Set K'), IsUnit (algebraMap _ L (sub (Q t))) := fun t =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun t => sub (Q t)) (show (t : K') ∈ s from t.2)))
      (IsLocalization.Away.algebraMap_isUnit (S := L) q)
  let w : ↥(s : Set K') → L := fun t => algebraMap _ L (sub (P t)) * ↑(hunit t).unit⁻¹
  let isLocalizationAway_7 : L →+* C := IsLocalization.Away.lift q (g := (aeval y).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  let isLocalizationAway_6 : L →+* E := IsLocalization.Away.lift q (g := eval x) (isUnit_iff_ne_zero.mpr evalDerivative_2)
  have hAlgebraMapEqAeval : ∀ a, isLocalizationAway_7 (algebraMap _ L a) = aeval y a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hAlgebraMapEqEval : ∀ a, isLocalizationAway_6 (algebraMap _ L a) = eval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hkeyImpl : ∀ h : L, isLocalizationAway_7 h = 0 → isLocalizationAway_6 h = 0 := by
    intro h hh
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q h
    have hY := congrArg isLocalizationAway_7 ha
    have hX := congrArg isLocalizationAway_6 ha
    rw [map_mul, hh, zero_mul, hAlgebraMapEqAeval] at hY
    rw [map_mul, map_pow, hAlgebraMapEqEval, hAlgebraMapEqEval, hrel a hY.symm] at hX
    exact (mul_eq_zero.mp hX).resolve_right (pow_ne_zero _ evalDerivative_2)
  have hw : ∀ t, isLocalizationAway_7 (w t) = ι t := fun t => by
    simp only [w, map_mul, map_units_inv, IsUnit.unit_spec, hAlgebraMapEqAeval, hAevalIdentity_145]
    rw [← div_eq_mul_inv, div_eq_iff (hQ t)]
    exact (hPQ t).symm
  let θ : MvPolynomial (s : Set K') ℚ →+* L := eval₂Hom ((algebraMap (MvPolynomial (Fin (r + 1)) E) L).comp (algebraMap ℚ (MvPolynomial (Fin (r + 1)) E))) w
  let π : MvPolynomial (s : Set K') ℚ →ₐ[ℚ] Algebra.adjoin ℚ (s : Set K') :=
    aeval fun t => ⟨t, Algebra.subset_adjoin t.2⟩
  have hAevalIdentity_59 : ∀ g, (π g : K') = aeval Subtype.val g := fun g =>
    mvPolynomialRingHomExtEq ((Algebra.adjoin ℚ (s : Set K')).val.toRingHom.comp π.toRingHom)
      (aeval Subtype.val).toRingHom (fun i => by simp [π]) g
  have hSurjectiveEqBy : Function.Surjective (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')) := by
    intro a
    have hmem : (a : K') ∈ (aeval (R := ℚ) (Subtype.val : ↥(s : Set K') → K')).range := by
      rw [← Algebra.adjoin_eq_range]; exact a.2
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext (by rw [AlgHom.coe_toRingHom, hAevalIdentity_59]; exact hg)⟩
  let ψ : MvPolynomial (s : Set K') ℚ →+* E := isLocalizationAway_6.comp θ
  have hkerImpl : RingHom.ker (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')) ≤ RingHom.ker ψ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    have hg' : π g = 0 := hg
    have h0 : ι (aeval Subtype.val g) = 0 := by rw [← hAevalIdentity_59, hg']; simp
    apply hkeyImpl
    rw [← h0]
    exact mvPolynomialRingHomExtEq (isLocalizationAway_7.comp θ) (ι.comp (aeval Subtype.val).toRingHom)
      (fun t => by simp [θ, hw]) g
  let ρ := (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')).liftOfSurjective hSurjectiveEqBy ⟨ψ, hkerImpl⟩
  have hρ : ∀ a, ρ a ∈ F' := by
    intro a
    obtain ⟨g, rfl⟩ := hSurjectiveEqBy a
    rw [RingHom.liftOfSurjective_comp_apply]
    refine mvPolynomialInductionOnMem_2 F' ψ (fun t => ?_) g
    have hmem : ∀ g, eval x (sub g) ∈ F' := by
      intro g
      rw [hEvalEqAeval_4]
      refine aevalMembership_37 F' _ (fun i => ?_) g
      cases i with
      | inl l => exact (le_sup_left : F ≤ F') (hxF l)
      | inr j =>
        have hj : γ j ∈ IntermediateField.adjoin k (Set.range γ) :=
          IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
        exact (le_sup_right : IntermediateField.adjoin k (Set.range γ) ≤ F') hj
    simp only [ψ, θ, RingHom.comp_apply, eval₂Hom_X', w, map_mul, map_units_inv, IsUnit.unit_spec, hAlgebraMapEqEval]
    exact mul_mem (hmem _) (inv_mem (hmem _))
  exact ⟨(ρ.codRestrict F' hρ).toRatAlgHom⟩

end Corollaries.LogCotangent.IntegralCondition_2
