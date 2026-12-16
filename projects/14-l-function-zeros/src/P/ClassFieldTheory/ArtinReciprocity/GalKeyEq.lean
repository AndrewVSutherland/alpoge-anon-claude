import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound
import P.ClassFieldTheory.ArtinReciprocity.SubgroupEqTop
import P.ClassFieldTheory.ArtinReciprocity.UnitsValPowEqPowValEq
import P.ClassFieldTheory.ArtinReciprocity.FinrankLocalIndex
import P.ClassFieldTheory.ArtinReciprocity.GalIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.AlgEquivMemUnder
import P.ClassFieldTheory.ArtinReciprocity.ValuationBoundIdentity
import P.ClassFieldTheory.IdealLSeries.ProdMembership

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem galKeyEq (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (IicPrimeCardCondition.galInProof hr χ).toFun p = (IicPrimeCardCondition.galInProof hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with hDerivativeEqPow
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ ArtinReciprocity.IdealIsMaximalCondition K K' p →
      ψ (ArtinReciprocity.valuationBound_3 K K' p) = 1 := by
    intro p hp hap isDedekindDomainHeightOneSpectrum_8
    obtain ⟨Q, isMaximalInProof_12, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := ArtinReciprocity.isArithFrobAtValuationBound hab hp isDedekindDomainHeightOneSpectrum_8 Q hQ
    have hinImpl := ArtinReciprocity.inertiaEqBot isDedekindDomainHeightOneSpectrum_8 Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (ArtinReciprocity.valuationBound_3 K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (ArtinReciprocity.valuationBound_3 K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [hinImpl] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (ArtinReciprocity.valuationBound_3 K K' p) = χ' (ArtinReciprocity.valuationBound_3 K K' p) := Units.ext hh
    rw [hDerivativeEqPow, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (IicPrimeCardCondition.differentIdealDifferentIdealNeBot_2 (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with hMEqAdd
  have hm : m ≠ ⊥ := by
    rw [hMEqAdd, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ ArtinReciprocity.IdealIsMaximalCondition K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun isDedekindDomainHeightOneSpectrum_8 => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have hvImpl : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q isMaximalInProof_12 hQ
      have := isMaximalInProof_12
      change Q.under (𝓞 K) = p at hQ
      have hr' := isDedekindDomainHeightOneSpectrum_8
      rw [← hQ] at hr'
      exact (ArtinReciprocity.NumberFieldFinrankCondition_12.underIffInertia Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) hvImpl
  have hc : IsCyclic Gal(↥(ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ)/K) :=
    ArtinReciprocity.isCyclicInProof _ (ArtinReciprocity.NumberFieldFinrankCondition_12.injectiveInProof_48 ψ)
  have hclImpl := ArtinReciprocity.subgroupEqTop ArtinReciprocity.finrankLocalIndex hc m hm
  have hkerImpl : ∀ g : Gal(↥(ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ)/K), ArtinReciprocity.NumberFieldFinrankCondition_12.galIntermediateField_2 ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ ArtinReciprocity.IdealIsMaximalCondition K (ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) p ∧ IsCoprime p m ∧
        ArtinReciprocity.valuationBound_3 K (ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) p = g} := by
      rw [hclImpl]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ ArtinReciprocity.IdealIsMaximalCondition K (ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) p ∧ IsCoprime p m ∧
        ArtinReciprocity.valuationBound_3 K (ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) p = g} ≤ (ArtinReciprocity.NumberFieldFinrankCondition_12.galIntermediateField_2 ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, galInProof_12, hcop, rfl⟩
      obtain ⟨hap, isDedekindDomainHeightOneSpectrum_8⟩ := good p hp hcop
      obtain ⟨Q, isMaximalInProof_12, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := ArtinReciprocity.isArithFrobAtValuationBound hab hp isDedekindDomainHeightOneSpectrum_8 Q hQ
      have hτ := ArtinReciprocity.NumberFieldFinrankCondition_12.isArithFrobAtAlgEquiv (ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) hσ
      have hQF : (Q.under (𝓞 (ArtinReciprocity.NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at galInProof_12
      have e := ArtinReciprocity.NumberFieldFinrankCondition_12.valuationBoundIdentity_31 (ArtinReciprocity.NumberFieldFinrankCondition_12.galIntermediateField_2 ψ) galInProof_12 hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, ArtinReciprocity.NumberFieldFinrankCondition_12.algEquivIdentity]
      exact key p hp hap isDedekindDomainHeightOneSpectrum_8
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← ArtinReciprocity.NumberFieldFinrankCondition_12.algEquivIdentity ψ σ]
    exact hkerImpl _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [hDerivativeEqPow, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
