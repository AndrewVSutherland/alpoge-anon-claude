module
public import P.DiophantineApplications.RationalDistanceSets.SoundGood
public import P.DiophantineApplications.RationalDistanceSets.NonemptyOfEncardNeZeroPosOfGt
public import P.DiophantineApplications.RationalDistanceSets.HeLeAddLeft
public import P.DiophantineApplications.RationalDistanceSets.HeNeZero
public import P.DiophantineApplications.RationalDistanceSets.RangeHSdef
public import P.DiophantineApplications.RationalDistanceSets.HcoordEachLtOfLeOfLt
public import P.DiophantineApplications.RationalDistanceSets.NatDegreeIrreducible
public import P.DiophantineApplications.RationalDistanceSets.KeyValuationSubring
public import P.DiophantineApplications.RationalDistanceSets.HspanHconst
public import P.DiophantineApplications.RationalDistanceSets.TranscendentalFinrank

public section

namespace Corollaries.RationalDistanceSets

open Corollaries.CharZeroTrdegCondition Corollaries.Curves Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.V.EffectiveForm

theorem rangeHSdef_2 : CorollariesCondition_147 :=
  heLeAddLeft rangeHSdef heNeZero

theorem hspanHconstCorollariesCurves (G : ℕ → ℕ) (h : NumberFieldGenusCondition G) : NatDegreeSquarefreeCondition (G 7) :=
  natDegreeIrreducible algebraMapRatFunc_3
    (hspanHconst TranscendentalAlgebraAdjoinAdjoinTheory.corollariesCurves corollariesInProof_320 transcendentalFinrank
      keyValuationSubring) G h

theorem RationalDistanceNearLineOrCircle.encardENat_2 {N B : ℕ} (h : RationalDistanceNearLineOrCircle N)
    (hB : NatDegreeSquarefreeCondition B) : RationalDistanceLineOrCircle (N + (B + 8) + 4) :=
  hcoordEachLtOfLeOfLt N (B + 8) h (nonemptyOfEncardNeZeroPosOfGt (B + 1)
    (encardENat B (existsSubsetEncardEqOrder B hB)))

theorem existsSoundGoodEncardENat (hP : IdealMvPolynomialCondition_32 encardInProof_3) (hH : NumberFieldFinrankCondition_182)
    (hU : NumberFieldFinrankCondition_33) : ∃ N, RationalDistanceLineOrCircle N := by
  obtain ⟨N, hN⟩ := (soundGood_3 hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, RationalDistanceNearLineOrCircle.encardENat_2 (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem keyProjectiveVarieties {G : ℕ → ℕ} (hG : Monotone G) (hF : CorollariesCondition_5 G)
    (hD : NumberFieldGenusCondition_2 G) (hP : NumberFieldGenusCondition G) :
    RationalDistanceNearLineOrCircle (corollariesInProof_132 G) ∧ RationalDistanceGeneralPosition (corollariesInProof_132 G + 7) :=
  cardBoundKeyAeval.keyProjectiveVarieties rangeHSdef_2 hspanHconstCorollariesCurves hG hF hD hP

theorem monoInProof_18 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : CorollariesCondition_5 G)
    (hD : NumberFieldGenusCondition_2 G) (hP : NumberFieldGenusCondition G) :
    IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (G' 0) ∧ IsSquareCosphericalTheory.RationalDistanceGeneralPosition (G' 0) :=
  cardBoundKeyAeval.monoInProof_18 rangeHSdef_2 hspanHconstCorollariesCurves hL hF hD hP

theorem integralInProof_19 : IsSquareCosphericalTheory.CorollariesIntegralCondition :=
  cardBoundKeyAeval.integralInProof_6 rangeHSdef_2 hspanHconstCorollariesCurves

theorem encardENat_2 {G G' : ℕ → ℕ} (hL : Lift G G') (hF : CorollariesCondition_5 G)
    (hD : NumberFieldGenusCondition_2 G) (hP : NumberFieldGenusCondition G) : RationalDistanceLineOrCircle (G' 0) := by
  have key := (keyProjectiveVarieties hL.1.1 hF hD hP).1.encardENat_2 (hspanHconstCorollariesCurves G hP)
  have h₁ := addLePow_88 hL.1
  have h₂ := (hL.1.up (hL.1.add_memInProof h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ corollariesInProof_132 G := by
    rw [corollariesInProof_132, corollariesInProof_175]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end Corollaries.RationalDistanceSets
