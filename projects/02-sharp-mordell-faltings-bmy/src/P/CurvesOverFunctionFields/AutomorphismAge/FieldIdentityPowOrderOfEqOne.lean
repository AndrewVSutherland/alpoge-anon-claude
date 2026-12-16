import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace OrderOfDvdOfPowEqOneIterateFixedTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem fieldIdentity (hC : CardInjectiveSupportMonomialPrimes) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.frameCondition L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem aevalIdentityIdentity_21 (toBlocksInProof_3 : ClosedAppSubAppData) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : PlaceImpl L K) (hP : arithmeticActionImpl ψ P = P) (n : ℕ) :
    arithmeticActionImpl (ψ ^ n) P = P ∧ aevalIdentity_12 (ψ ^ n) P = aevalIdentity_12 ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := toBlocksInProof_3 L K X
  have hfix : ∀ n : ℕ, arithmeticActionImpl (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem cEqOne (hC : CardInjectiveSupportMonomialPrimes) (toBlocksInProof_3 : ClosedAppSubAppData) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : PlaceImpl L K)
    (hfin : IsOfFinOrder ψ) (hP : arithmeticActionImpl ψ P = P) (hr : aevalIdentity_12 ψ P = 1) : ψ = 1 := by
  have := IrreducibleSubmoduleCondition.charZeroInProof (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := toBlocksInProof_3 L K X
  by_contra hNeInProof
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => hNeInProof (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.oneLeFinrank 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := aevalIdentityIdentity_21 toBlocksInProof_3 X ψ P hP i
    obtain ⟨ho, hvImpl⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at hvImpl
    have hg : P.oneLeFinrank 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.algebraMapInProof_8 hC.ratFunc_2 hg
    rwa [hvImpl, map_one] at h2
  have hgeImpl := P.sumMembership hC.addValuationWithTop (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at hgeImpl
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.cEqZero_2 hC.ratFunc (by rw [map_neg, map_natCast]; exact hgeImpl)
  have h6Impl : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast h6Impl)

end OrderOfDvdOfPowEqOneIterateFixedTheory

theorem fieldIdentityPowOrderOfEqOne : DistConditionCondition_6 := by
  intro hC toBlocksInProof_3 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := OrderOfDvdOfPowEqOneIterateFixedTheory.fieldIdentity (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (OrderOfDvdOfPowEqOneIterateFixedTheory.aevalIdentityIdentity_21 toBlocksInProof_3 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((toBlocksInProof_3 L K X).1 P).2
  · rw [← (OrderOfDvdOfPowEqOneIterateFixedTheory.aevalIdentityIdentity_21 toBlocksInProof_3 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (OrderOfDvdOfPowEqOneIterateFixedTheory.cEqOne hC toBlocksInProof_3 X (φ ^ l) P hfin.pow (OrderOfDvdOfPowEqOneIterateFixedTheory.aevalIdentityIdentity_21 toBlocksInProof_3 X φ P hP l).1 hl)

end Arithmetic.FunctionFieldCurves.AutomorphismAge
