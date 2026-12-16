module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace DivModUniqueSetOfOrTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def divAddMod (a : ZMod q) : ℕ := a.val % Ω / P

def zMod_114 (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def zMod_97 (a : ZMod q) (b : ZMod D) : ZMod D := b - ((divAddMod P Ω a : ℕ) : ZMod D)

def oneLeValuation (a : ZMod q) (b : ZMod D) : ℕ := P * (zMod_97 P Ω a b).val / Ω

def zMod_127 (a : ZMod q) (b : ZMod D) : ZMod D := b + ((divAddMod P Ω (zMod_114 P a b) : ℕ) : ZMod D)

def ValuationCondition (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ divAddMod P Ω a ≤ b.val ∧ P ≤ P * (zMod_97 P Ω a b).val % Ω ∧
    b.val + divAddMod P Ω (zMod_114 P a b) < D

def evalIdentity_35 (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def pNeNatDegree_2 (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def evalEqZero_21 (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((pNeNatDegree_2 P Ω c : ZMod q), pNeNatDegree_2 P Ω c / Ω - 1 - c.2.1)

theorem mulEqAdd_48 {n y : ℕ} (hP : 0 < P) (mvPowerSeriesPderiv : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have hcoordEach := Nat.div_add_mod n Ω
  have NumberFieldLamCondition := Nat.div_add_mod (n % Ω) P
  have hscalarImpl : n % Ω % P < P := Nat.mod_lt _ hP
  have CardMvPolynomialCondition_2 := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have ClosedConditionSubmoduleCondition : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ mvPowerSeriesPderiv
  have hMap_11 : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have hLtOfMulLtMulLeftIdentity_2 := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have hAdjoinEqBy_5 : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique mvPowerSeriesPderiv).2 ⟨h1, h2⟩).1

theorem evalIdentityEqZMod [NeZero q] [NeZero D] (hP : 0 < P) (mvPowerSeriesPderiv : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : ValuationCondition P Ω a b) :
    evalIdentity_35 P Ω (a, oneLeValuation P Ω a b) = (((zMod_114 P a b).val : ZMod P), (zMod_114 P a b).val / Ω, zMod_127 P Ω a b) ∧
      evalEqZero_21 P Ω (((zMod_114 P a b).val : ZMod P), (zMod_114 P a b).val / Ω, zMod_127 P Ω a b) = (a, oneLeValuation P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (zMod_114 P a b).val = a.val - P * b.val := by
    have h1 : zMod_114 P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold zMod_114
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have hytImpl : (zMod_97 P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : zMod_97 P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold zMod_97 divAddMod
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : divAddMod P Ω (zMod_114 P a b) = (a.val - P * b.val) % Ω / P := by
    unfold divAddMod
    rw [hx]
  have hny : (zMod_127 P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : zMod_127 P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold zMod_127
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : oneLeValuation P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold oneLeValuation
    rw [hytImpl]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← hytImpl]; exact hd
  obtain ⟨hV, hCA⟩ := mulEqAdd_48 P Ω hP mvPowerSeriesPderiv ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = nodeInProof at hV hny hs
  have NormedAddCommGroupNormedSpace_11 : a.val = nodeInProof + P * b.val := by omega
  have IntermediateFieldSubgroupEquiv := Nat.div_add_mod nodeInProof Ω
  have NormedAddCommGroupNormedSpace_6 := Nat.div_add_mod (nodeInProof % Ω) P
  have IooHasDerivAtCondition : nodeInProof % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((nodeInProof : ℕ) : ZMod P)
      rw [NormedAddCommGroupNormedSpace_11, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = nodeInProof / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = zMod_127 P Ω a b
      have zMod_108 : a.val - nodeInProof / Ω * Ω = nodeInProof % Ω % P + P * (nodeInProof % Ω / P + b.val) := by
        have hmul : P * (nodeInProof % Ω / P + b.val) = P * (nodeInProof % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : nodeInProof / Ω * Ω = Ω * (nodeInProof / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, zMod_108, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt IooHasDerivAtCondition, Nat.zero_add]
      unfold zMod_127
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : nodeInProof - nodeInProof / Ω * Ω = nodeInProof % Ω := by
      have hcomm : nodeInProof / Ω * Ω = Ω * (nodeInProof / Ω) := Nat.mul_comm _ _
      omega
    have hle : nodeInProof / Ω * Ω ≤ nodeInProof := Nat.div_mul_le_self nodeInProof Ω
    have hw : (((nodeInProof : ℕ) : ZMod P) - ((nodeInProof / Ω * Ω : ℕ) : ZMod P)).val = nodeInProof % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have hback : pNeNatDegree_2 P Ω (((nodeInProof : ℕ) : ZMod P), nodeInProof / Ω, zMod_127 P Ω a b) = a.val := by
      unfold pNeNatDegree_2
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + nodeInProof % Ω / P) = P * b.val + P * (nodeInProof % Ω / P) := Nat.mul_add _ _ _
      have hcomm : nodeInProof / Ω * Ω = Ω * (nodeInProof / Ω) := Nat.mul_comm _ _
      omega
    unfold evalEqZero_21
    rw [hback, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - nodeInProof / Ω = C
    omega

theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun ω hω => h ω hω)

theorem addBound_10 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem cardBound_63 {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    eventProbability (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [ExportDependsOnTheory.filterIdentityUnivGt hE p]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  gcongr
  exact_mod_cast (@h _)

end DivModUniqueSetOfOrTheory
end ZeroFreeHalfPlane
