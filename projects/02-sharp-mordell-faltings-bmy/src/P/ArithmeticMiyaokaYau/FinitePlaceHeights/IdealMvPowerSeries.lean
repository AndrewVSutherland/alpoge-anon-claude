import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace flatCondition_2

variable {F : Type} [Field F] [NumberField F]

abbrev idealMvPowerSeries (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem finitePlaceLeOne (l : FinitePlace F) (a : idealMvPowerSeries l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance isDiscreteValuationRingNeTop (l : FinitePlace F) : IsDiscreteValuationRing (idealMvPowerSeries l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (idealMvPowerSeries l)

end flatCondition_2

theorem flatCondition_2 : FlatCondition_3 := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, hvImpl⟩ := hA
  have hO : ∀ a : flatCondition_2.idealMvPowerSeries l, v (up (a : F)) ≤ 1 := fun a => by
    rw [hvImpl]; exact Real.rpow_le_one (by positivity) (flatCondition_2.finitePlaceLeOne l a) ht.le
  have : Module.IsTorsionFree (flatCondition_2.idealMvPowerSeries l) AlgebraicClosureCarrier := .trans_faithfulSMul (flatCondition_2.idealMvPowerSeries l) F AlgebraicClosureCarrier
  let M : Submodule (flatCondition_2.idealMvPowerSeries l) AlgebraicClosureCarrier := Submodule.span (flatCondition_2.idealMvPowerSeries l) (Set.range x)
  have : Module.Finite (flatCondition_2.idealMvPowerSeries l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := flatCondition_2.idealMvPowerSeries l) (M := M)
  have hsmulImpl : ∀ (a : flatCondition_2.idealMvPowerSeries l) (y : AlgebraicClosureCarrier), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [hsmulImpl, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : AlgebraicClosureCarrier),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (flatCondition_2.idealMvPowerSeries l) (fun j => (b j : AlgebraicClosureCarrier)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (flatCondition_2.idealMvPowerSeries l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => flatCondition_2.finitePlaceLeOne l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : AlgebraicClosureCarrier))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulImpl, mul_comm]

end Arithmetic.Parshin.PluricanonicalDegree
