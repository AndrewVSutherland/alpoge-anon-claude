import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

private theorem logNonneg_5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJImpl : 0 < J)
    (h : varLocalHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJImpl
  linarith

theorem logNonneg_27 (hH : NumberFieldMaxCondition) (hW : MvPolynomialCondition_3) (hP : NumberFieldCondition_30) : CardMvPolynomialCondition_3 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hJImpl hz hu hM hMJ
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => logNonneg_5 hJImpl (hz l).1
  exact ⟨inlInProof_57, (hW ι n s k τ u hn hnk fun l => ⟨inlInProof_57 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hJImpl hz hu hM hMJ⟩

theorem leTransHz (hN : NumberFieldPrimeCondition_22) (hH : NumberFieldMaxCondition) (hO : NumberFieldPrimeCondition_11) (hzInProof : NumberFieldPrimeCondition_14) (hSC : NumberFieldPrimeCondition_10) : NumberFieldCardCondition_16 := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hJImpl hz hbal_2 hq hq2Impl hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJ0Impl, -, hkeyImpl, hLe_65, hQq, negYInProof⟩ := hN hT F k Q' q J hk hJImpl hq hq2Impl
  have hz' : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, logNonneg_5 hJ0Impl (hz l).1, (hz l).2⟩
  have hO' := hO F ι n s k hn hnk Q' J z u τ q c hJ0Impl hq hLe_65 hz'
  have hFinrankIdentity_14 := hzInProof hH F ι n s k hn hnk Q' J z u τ q c hJ0Impl hq hLe_65 hQq hz' (fun j => (hbal_2 j j.2).1)
  have hHzIdentity_2 := hSC hH F ι n s k hn hnk Q' J z u τ q c hJ0Impl hq hLe_65 hQq negYInProof hz' (fun j => hbal_2 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hkeyImpl⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hO'.1 l
  · exact hO'.2
  · fin_cases a
    · exact hFinrankIdentity_14 j 0 (Or.inl rfl)
    · exact hFinrankIdentity_14 j 1 (Or.inr rfl)
    · exact hHzIdentity_2 j 2 (Or.inl rfl)
    · exact hHzIdentity_2 j 3 (Or.inr rfl)

theorem arithmeticAllDegreesForm_28 (hS : NumberFieldMvPolynomialCondition_73) (hV : NumberFieldMvPolynomialCondition_50) : NumberFieldCardCondition_6 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ AevalIdentitySubmoduleSystem Q' J z ρ u τ q c hJImpl hQ hτ hρ hq
  obtain ⟨hvan, hplImpl⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk AevalIdentitySubmoduleSystem Q' J ρ u τ hJImpl hQ hτ (fun i => (hρ i).1) i, hvan i⟩, hplImpl⟩

theorem supportSupFinCases (hM : MvPolynomialCondition_24) (hW : NumberFieldMvPolynomialCondition_70) : NumberFieldMvPolynomialCondition_33 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeightImpl]

end Arithmetic.AllDegreesForm.WeightedHomogenization
