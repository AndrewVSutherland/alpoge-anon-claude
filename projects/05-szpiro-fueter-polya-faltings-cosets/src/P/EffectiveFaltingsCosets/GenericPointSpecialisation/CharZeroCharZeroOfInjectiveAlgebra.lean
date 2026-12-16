module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.MulLeOne
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.OneStrictBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
open scoped WithZero

namespace CharZeroMvPolynomialCondition_18

theorem valuationLeOne_5 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end CharZeroMvPolynomialCondition_18

theorem charZeroCharZeroOfInjectiveAlgebra : CharZeroMvPolynomialCondition_18 := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, hEImpl, hws, hres, hD, hc, hDrestrict⟩ :=
    CharZeroMvPolynomialCondition_18.mulLeOne_6 hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, hLe_84, hLe_144, hTotalDegreeLeS⟩ := CharZeroMvPolynomialCondition_18.oneStrictBound_18 w hπ hEImpl hres hD hc hDrestrict
  have padicValNatInProof_3 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => hEImpl (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact padicValNatInProof_3 _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have hb0Impl : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using hb0Impl)).mpr (hb l)
  let derivationMk_4 : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have hvalImpl : ∀ a, w (ω.value a o ξ derivationMk_4) ≤ 1 := fun a => by
    rw [LogForms.valueEqAeval hρ ho hb0Impl a derivationMk_4]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (CharZeroMvPolynomialCondition_18.valuationLeOne_5 w hk _ hx _) ?_
    split_ifs with hl
    · exact hLe_144 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b hb0Impl l hl) hb0Impl)
    · exact hLe_84 _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (padicValNatInProof_3 _) (hvalImpl a)
  exact (hTotalDegreeLeS s hws).not_ge hle

end Corollaries.LogCotangent
