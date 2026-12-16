import P.MilnorWoodMethod.FiberDiscriminants.ExpBound

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem cIdentity_19 {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : CoeffCondition_2 k φ) (hf : CoeffCondition_2 (k + 1) f) :
    ∃ e : CardZModCondition k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : CardZModCondition k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → existsMvPolynomialAeval_2 c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := coeffEqZero_41 (s := Finset.univ) injectiveExpBound.injOn
    (fun p _ => coeffCondition_17 hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (sumIdentity_162 c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine valueEqZero_587 (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) injectiveExpBound.injOn
    (fun p _ => coeffCondition_17 (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : CardZModCondition k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      tagInProof ρ (f ^ k - φ ^ (k + 1) + ∑ j : CardZModCondition k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, tagIdentity_5, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [tagIdentity_4]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, tagIdentity_4, HahnSeries.map_coeff, he q hq, map_zero]

end Arithmetic.MilnorWood.PointedCurveAlgebra
