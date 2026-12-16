module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition

public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem injectiveInrInl {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (inrInl_33 T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [inrInl_33, hb] at hab
  · by_cases ha : a ∈ T <;> simp [inrInl_33, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [inrInl_33, ha, hb] at hab <;> simp [hab]

private theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem sumAlgEquivEqCoeff {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem finsuppEqDegree_2 {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem boundedDegreeSumAlgEquiv {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : Bounded g V) (β : S →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [sumAlgEquivEqCoeff] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [finsuppEqDegree_2] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem mvPolynomialRenameInjective : MvPolynomialBoundedDegreeCondition_15 := by
  intro ι _ T W g hW hg
  have hNeInProof : mvPolynomialInProof_317 T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (injectiveInrInl T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [mvPolynomialInProof_317] using h
  obtain ⟨β, hβ, hminImpl⟩ :=
    (mvPolynomialInProof_317 T W).support.exists_min_image Finsupp.degree (support_nonempty.2 hNeInProof)
  exact ⟨β, mem_support_iff.1 hβ,
    boundedDegreeSumAlgEquiv (boundedDegreeRename (injectiveInrInl T) hg) β, hminImpl⟩

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
