import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem mulIdentity_1242 {R : Type} [CommRing R] [IsDomain R] {c auImpl afImpl x0 y0Impl mulEqOneCommIsNilpotent hLogBound_4 singleInProof_6 depGtSubring : R}
    (hc : c ≠ 0) (h1 : c * singleInProof_6 = afImpl * x0) (h2 : c * depGtSubring = afImpl * y0Impl) (h3 : c * mulEqOneCommIsNilpotent = auImpl * x0)
    (h4 : c * hLogBound_4 = auImpl * y0Impl) : mulEqOneCommIsNilpotent * depGtSubring = singleInProof_6 * hLogBound_4 := by
  have h : c * c * (mulEqOneCommIsNilpotent * depGtSubring - singleInProof_6 * hLogBound_4) = 0 := by
    linear_combination (c * depGtSubring) * h3 + (auImpl * x0) * h2 - (c * hLogBound_4) * h1 - (afImpl * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem closedCondition_5 : ClosedCondition_10 := by
  intro evalEqPow A B _ _ _ _ δ hδ hNeInProof p _ hsmImpl
  by_contra hallImpl
  push Not at hallImpl
  let Bp := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B Bp k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff Bp p _).mpr (hallImpl b))
  obtain ⟨d, d', u, f, hdetImpl⟩ := evalEqPow.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B Bp :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Bp) p.primeCompl
  have hbc : IsBaseChange Bp (KaehlerDifferential.map A A B Bp) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B Bp
  have hsurj : Function.Surjective (Algebra.linearMap Bp k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap Bp k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap Bp k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B Bp := (φ.compDer (KaehlerDifferential.D A Bp)).compAlgebraMap B
  let Y : Derivation A B Bp := (ψ.compDer (KaehlerDifferential.D A Bp)).compAlgebraMap B
  have hX : ∀ b, algebraMap Bp k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A Bp (algebraMap B Bp b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B Bp, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap Bp k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A Bp (algebraMap B Bp b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B Bp, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B Bp) :=
    IsLocalization.injective Bp p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B Bp (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have mvPolynomialBound_4 := fun g => evalEqPow.cramer A B δ hδ Bp X u0 g
  have ratFunc_6 := fun g => evalEqPow.cramer A B δ hδ Bp Y u0 g
  simp only [Algebra.smul_def] at mvPolynomialBound_4 ratFunc_6
  have key := mulIdentity_1242 hc (mvPolynomialBound_4 f) (ratFunc_6 f) (mvPolynomialBound_4 u) (ratFunc_6 u)
  apply hdetImpl
  have := congrArg (algebraMap Bp k) key
  simpa only [map_mul, hX, hY] using this

end Arithmetic.Parshin.Scheme
