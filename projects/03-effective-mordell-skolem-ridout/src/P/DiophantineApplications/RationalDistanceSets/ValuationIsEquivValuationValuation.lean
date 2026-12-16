module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open Corollaries.Curves

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma valuedLtOne (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def valuationWithZero_3 (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma valuedIdentity_2 (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    valuationWithZero_3 ψ x = Valued.v (ψ x) :=
  rfl

private lemma algebraMapLeOne_39 (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    valuationWithZero_3 ψ (algebraMap k E c) ≤ 1 := by
  rw [valuedIdentity_2, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma algebraMapLtOne_57 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    valuationWithZero_3 ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [valuedIdentity_2, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact valuedLtOne s

private lemma oneBound_452 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : valuationWithZero_3 ψ x ≤ 1 := by
  set w := valuationWithZero_3 ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (algebraMapLeOne_39 ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma algebraMapEqX_9 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (oneBound_452 ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : valuationWithZero_3 ψ z < 1 := algebraMapLtOne_57 ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra hNeInProof
  have hz0Impl : z ≠ 0 := sub_ne_zero.2 (Ne.symm hNeInProof)
  have hinv : valuationWithZero_3 ψ z⁻¹ ≤ 1 :=
    oneBound_452 ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((valuationWithZero_3 ψ).val_lt_one_iff hz0Impl).1 hz).not_ge hinv

theorem valuationIsEquivValuationValuation : LaurentSeriesIsAlgebraicCondition := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (valuationWithZero_3 ψ)
  refine ⟨fun x hx => algebraMapEqX_9 ψ hx,
    (valuationWithZero_3 ψ).valuationSubring,
    ⟨algebraMapLeOne_39 ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (algebraMapLtOne_57 ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (algebraMapLtOne_57 ψ hs.symm)⟩

end Corollaries.RationalDistanceSets
