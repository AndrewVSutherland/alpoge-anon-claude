import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

theorem powIdentity_654 {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : embeddingInProof σ (m * 2) (s ^ 2) t = embeddingInProof σ m s t := by
  unfold embeddingInProof
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem xMemAlgebraMap_6 {L : Type} [Field L] [Algebra AlgebraicClosureCarrier L] (x : L)
    (hx : IsAlgebraic AlgebraicClosureCarrier x) :
    x ∈ (algebraMap AlgebraicClosureCarrier L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem schemeCondition_3 : SchemeCondition_3 := by
  intro fieldInProof_13 hSK schemeInProof_21 hMem_31 coeApply E K _ _ _ _ _ _ C j hcongInProof_4 F _ _ n P X σ m toSInProof hX φ hφ hENNRealGt
  obtain ⟨t, ht⟩ := toSInProof _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap AlgebraicClosureCarrier K).comp (algebraMap E AlgebraicClosureCarrier)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hcongInProof_4.1 a).symm
  have : IsScalarTower E AlgebraicClosureCarrier K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hENNRealBound := (hSK.uniformMordellCountSharpEqRoot E C).1
  have htrImpl : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic AlgebraicClosureCarrier X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E AlgebraicClosureCarrier).injective
    obtain ⟨c, hc⟩ := xMemAlgebraMap_6 X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, hDBound, -⟩ := schemeInProof_21 E C t htrImpl
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (hDBound a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, embeddingInProof σ m' (j ψ) X.x ≤ 1 →
      FramePolynomialCondition P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap C.field K)) = ⊤ := hcongInProof_4.2
    have hAlgebraMapIdentity_10 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have hAlgebraMapBound_7 : embeddingInProof (σ.comp (algebraMap E AlgebraicClosureCarrier)) m' ψ t ≤ 1 := by
      rw [← coeApply E K C j hcongInProof_4 σ m' ψ t, ht]
      exact hψ
    exact hMem_31 E C.field hENNRealBound K X d hadj hAlgebraMapIdentity_10 hXD F n P σ m' ψ t hm' ht toSInProof hAlgebraMapBound_7
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ hENNRealGt, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, powIdentity_654 σ m hm]
  exact hENNRealGt

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
