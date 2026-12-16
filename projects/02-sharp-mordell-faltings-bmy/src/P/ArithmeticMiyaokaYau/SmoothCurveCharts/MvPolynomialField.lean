import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace mvPolynomialField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem smoothCurveIdentity (m : ℕ) (a : K) (ω : Ω[K⁄F]) :
    SmoothCurve.power F m (a • ω) = a ^ m • SmoothCurve.power F m ω := by
  unfold SmoothCurve.power
  have h := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F]))
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem smoothCurveMembership (A : Set K) (ω : Ω[K⁄F]) (h : ω ∈ SmoothCurve.formsOn F A) :
    SmoothCurve.power F 1 ω ∈ SmoothCurve.pluriformsOn F 1 A := by
  let L := (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => Ω[K⁄F]) 0).symm
  have hL : ∀ x, L x = SmoothCurve.power F 1 x := fun x =>
    PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1)) x
  rw [← hL]
  refine Submodule.span_induction (p := fun x _ => L x ∈ SmoothCurve.pluriformsOn F 1 A)
    ?_ ?_ ?_ ?_ h
  · rintro x ⟨c, hc, u, hu, rfl⟩
    rw [map_smul, hL]
    exact Submodule.subset_span ⟨c, hc, fun _ => u, fun _ => hu, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hx

end mvPolynomialField

theorem mvPolynomialField : ClosedCondition_6 := by
  intro evalEqPow F _ _ C t ht
  obtain ⟨honeImpl, e, he⟩ := evalEqPow.fieldInProof_4 F C
  have hsep := evalEqPow.mvPolynomialInProof_17 F C.field honeImpl
  have : FiniteDimensional F⟮t⟯ C.field := hsep.1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  have hst : CoeffSubfieldCondition F t := ⟨ht, inferInstance⟩
  have hb := hsep.2.2 t hst
  let E : C.field ≃ₗ[C.field] Ω[C.field⁄F] :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton C.field _ (D F _ t)) hb
  let d : Derivation F C.field C.field :=
    (E.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F _)
  have hd : ∀ u, d u • D F _ t = D F _ u := fun u => E.apply_symm_apply (D F _ u)
  have hpts : ∀ P : Set C.field → Prop,
      (∀ x : C.X, P (localRing x)) ↔
        ∀ W : ValuationSubring C.field, SmoothCurve.Over F W → P W := by
    intro P
    constructor
    · intro h W hW
      have h1 := he (e.symm ⟨W, hW⟩)
      rw [e.apply_symm_apply] at h1
      replace h1 := h1.1
      have h2 := h (e.symm ⟨W, hW⟩)
      rw [← h1] at h2
      exact h2
    · intro h x
      have h1 := h (e x).1 (e x).2
      rw [← (he x).1]
      exact h1
  have hloc : ∀ W : ValuationSubring C.field, SmoothCurve.Over F W →
      ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
      s • power F m (D F _ z) ∈ pluriformsOn F m (W : Set C.field) ↔ s ∈ W := by
    intro W hW
    obtain ⟨⟨hA, hB, hcov⟩, -⟩ := evalEqPow.standard F C.field honeImpl t ht
    have key : ∀ A : Subalgebra F C.field, SubalgebraFiniteTypeFiniteTypeQuot A → (A : Set C.field) ⊆ W →
        ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
          s • power F m (D F _ z) ∈ pluriformsOn F m (W : Set C.field) ↔ s ∈ W := by
      intro A hA' hProjectiveVarietiesBound
      obtain ⟨z, hzAImpl, hzs, hz⟩ := evalEqPow.fieldInProof_5 F C.field honeImpl A W hA' hProjectiveVarietiesBound
      refine ⟨z, hProjectiveVarietiesBound hzAImpl, ?_, hz⟩
      intro h0
      have hz0Impl : D F _ z = 0 := by rw [← hd z, h0, zero_smul]
      have hbz := (hsep.2.2 z hzs).1
      have : (1 : C.field) = 0 := hbz (by simp [hz0Impl])
      exact one_ne_zero this
    rcases hcov W hW with h | h
    · exact key _ hA h
    · exact key _ hB h
  have hplImpl : ∀ W : ValuationSubring C.field, SmoothCurve.Over F W → ∀ (m : ℕ) (φ : C.field),
      φ • power F m (D F _ t) ∈ pluriformsOn F m (W : Set C.field) ↔
        ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ m := by
    intro W hW m φ
    constructor
    · intro h
      obtain ⟨z, hzWImpl, hDistStrictBound, hiff⟩ := hloc W hW
      have hm : d z ^ m ≠ 0 := pow_ne_zero _ hDistStrictBound
      have heq : φ • power F m (D F _ t) = (φ / d z ^ m) • power F m (D F _ z) := by
        rw [← hd z, mvPolynomialField.smoothCurveIdentity, smul_smul, div_mul_cancel₀ _ hm]
      rw [heq] at h
      exact ⟨z, hzWImpl, φ / d z ^ m, (hiff m _).1 h, (div_mul_cancel₀ _ hm).symm⟩
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [mul_smul, ← mvPolynomialField.smoothCurveIdentity, hd z]
      exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
  have hinj : ∀ m : ℕ, Function.Injective fun s : C.field => s • power F m (D F _ t) :=
    fun m => (evalEqPow.powers F C.field honeImpl t m hst).1.1
  refine ⟨d, ?_, fun u => (hd u).symm, ?_, ?_, ?_⟩
  · apply hb.1
    show d t • D F _ t = (1 : C.field) • D F _ t
    rw [hd t, one_smul]
  · intro m φ
    simp only [SmoothCurve.submoduleField_3, Submodule.mem_iInf, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const]
    rw [hpts (fun A => φ • power F m (D F _ t) ∈ pluriformsOn F m A)]
    exact forall₂_congr fun W hW => hplImpl W hW m φ
  · intro φ
    simp only [SmoothCurve.forms, Submodule.mem_iInf]
    rw [hpts (fun A => φ • D F _ t ∈ formsOn F A)]
    refine forall₂_congr fun W hW => ⟨fun h => ?_, ?_⟩
    · have h1 := mvPolynomialField.smoothCurveMembership _ _ h
      rw [mvPolynomialField.smoothCurveIdentity, pow_one] at h1
      exact (hplImpl W hW 1 φ).1 h1
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [pow_one, mul_smul, hd z]
      exact Submodule.subset_span ⟨c, hc, z, hz, rfl⟩
  · intro m φ v differentiableOnEqExp W hW
    obtain ⟨c, hc, u, hu⟩ := differentiableOnEqExp W hW
    refine ⟨c, hc, u, ?_⟩
    rw [← hd u, smul_smul, mvPolynomialField.smoothCurveIdentity, smul_smul] at hu
    rw [hinj m hu, div_eq_mul_inv, mul_comm (d u)]

end Arithmetic.Parshin.Scheme
