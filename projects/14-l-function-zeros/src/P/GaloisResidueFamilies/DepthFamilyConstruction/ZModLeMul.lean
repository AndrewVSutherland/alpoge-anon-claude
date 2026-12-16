module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.ValNatCastCoeFilterTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModLeMul (w : PairMemDomUpperData L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : MixedSampleSpace → expIdentity w.D q') (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q)
    (submoduleExpIdentity_34 : κ → MixedSampleSpace → expIdentity w.D q₂) (hU' : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_34 k o)) :
    eventProbability (fun o => (fun k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) ≠
             fun k j => (((w.submoduleSubfieldZMod 1 (submoduleExpIdentity_34 k) (fun o' => -w.submoduleInProof_5 1 X o') o j).val : ℕ) : ZMod q)) ≤
      eventProbability (fun o => ∃ k j, ((submoduleExpIdentity_34 k o j).val : ℕ) ≠ (submoduleExpIdentity_31 k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : expIdentity w.D q') (j : w.D), (w.linearIndependentMemSubmodule 1).repr (-lieLeNorm (w.linearIndependentMemSubmodule 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.reprIdentity_5]
  refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => ∃ k j, ((submoduleExpIdentity_34 k o j).val : ℕ) ≠ (submoduleExpIdentity_31 k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (submoduleExpIdentity_34 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (submoduleExpIdentity_34 k o j).val = (submoduleExpIdentity_31 k o j).val := by
      by_contra hNeInProof
      exact h1 ⟨k, j, hNeInProof⟩
    have e2 : (X o j).val ≤ (submoduleExpIdentity_34 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, expIdentity_3, expIdentity_2, Pi.add_apply, hrep]
    have hy : submoduleExpIdentity_34 k o j = (((submoduleExpIdentity_34 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : submoduleExpIdentity_31 k o j = (((submoduleExpIdentity_34 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : submoduleExpIdentity_34 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((submoduleExpIdentity_34 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (AbsEqNatAbsSumReprTheory.sumBound_4 _ _).trans ?_
    have hp := indepIff.1 hU'
    have hcoord : ∀ x : κ × w.D, eventProbability (fun o => (submoduleExpIdentity_34 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : IsUniformLocal fun o => submoduleExpIdentity_34 x.1 o x.2 :=
        AbsEqNatAbsSumReprTheory.coordGt (((iffCardSubmoduleIndep (E := fun k o => submoduleExpIdentity_34 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => submoduleExpIdentity_34 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show submoduleExpIdentity_34 x.1 o = submoduleExpIdentity_34 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := AbsSubLeExpectEqSumDivCardTheory.cardBound_36 (E := fun o => submoduleExpIdentity_34 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v hvImpl => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hvImpl
            simpa using hvImpl
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), eventProbability (fun o => (submoduleExpIdentity_34 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => hcoord x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.ValNatCastCoeFilterTheory
