module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private lemma algebraMapEqMul_9 {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (mvPolynomialInProof_163.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [mvPolynomialInProof_163]

private lemma algebraMapEqPow_6 {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (mvPolynomialInProof_163.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [mvPolynomialInProof_163]
  field_simp

private lemma valuationDistinct_20
    (hvImpl : toBaseDim.AevalIdentityMatrixDependent idealSheafData_2 mvPolynomialInProof_163)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : toBaseDim.ValuationAevalCondition_2 idealSheafData_2 ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw mvPolynomialInProof_163 hvImpl
  by_contra! hNeInProof
  obtain ⟨h1, h2⟩ := hNeInProof
  change Fin 2 at b
  fin_cases b
  · have e := algebraMapEqMul_9 (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := algebraMapEqPow_6 (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma sumBound_230 {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem hx1SubNeZero : ArithmeticSchemeSettingCondition_12 := by
  classical
  intro hvImpl F _ _ inst x hx0 hx1
  have hx1Impl : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (Corollaries.heightOneSpectrum x ∪ Corollaries.heightOneSpectrum (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((Corollaries.valuationIff_6 hx0).2 h)
    · exact Finset.mem_union_right _ ((Corollaries.valuationIff_6 hx1Impl).2 h)
  have hsum := sumBound_230 (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => toBaseDim.ValuationAevalCondition_2 idealSheafData_2 ![1, x] w)
      fun w hw => valuationDistinct_20 hvImpl hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold SchemeToBaseSpecToBaseData.heightOneSpectrumLog AbcStatement.logarithmicRadical
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end Arithmetic.V.SchemeSetting
