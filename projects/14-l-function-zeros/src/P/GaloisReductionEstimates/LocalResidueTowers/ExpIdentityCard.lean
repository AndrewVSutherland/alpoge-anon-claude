module

public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt
public import P.GaloisReductionEstimates.LocalResidueTowers.CoordEqAlgebraMap
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.NatCastDivCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D]

abbrev ExpIdentityCarrier_2 (S : LogCondition_3) (D : Type) : Type := expIdentity D S.cardOnePoint × ((j : Fin S.r) → expIdentity D (S.N (j + 1)))

def artinLSeriesLocal (p : ExpIdentityCarrier_2 S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def expIdentity_35 (p : ExpIdentityCarrier_2 S D) : (j : Fin S.r) → expIdentity D (S.AlgSpanBoundCondition j) := fun j c =>
  ((artinLSeriesLocal p j c / S.P + artinLSeriesLocal p (j + 1) c : ℤ) : ZMod (S.AlgSpanBoundCondition j))

theorem powIdentity_788 : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [LogCondition_3.N, LogCondition_3.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def closedInProof_14 (p : ExpIdentityCarrier_2 S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.hOneLeR; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.hValuePos_10).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.hOneLeR; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.hOneLeR; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, powIdentity_788]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def homogeneousComponentEqBind (S : LogCondition_3) (D : Type) [Fintype D] [DecidableEq D] (p : ExpIdentityCarrier_2 S D) :
    ((j : Fin S.r) → expIdentity D (S.AlgSpanBoundCondition j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (expIdentity_35 p, Fintype.equivFin _ (closedInProof_14 p))

theorem injectiveInProof_194 : Function.Injective (homogeneousComponentEqBind S D) := by
  intro p p' h
  simp only [homogeneousComponentEqBind, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, artinLSeriesLocal p j c = artinLSeriesLocal p' j c := by
    intro c
    refine IhrEdivLtOfLtMulTheory.coordEqAlgebraMap S (fun j => artinLSeriesLocal p j c) (fun j => artinLSeriesLocal p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [artinLSeriesLocal]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [artinLSeriesLocal]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [artinLSeriesLocal, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [artinLSeriesLocal, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.hOneLeR; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [closedInProof_14] at hq
      simp only [artinLSeriesLocal, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [artinLSeriesLocal, dif_pos] at h0
    have mvPowerSeriesPderiv : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ mvPowerSeriesPderiv h0)
  · have h1 := key c (i + 1) (by omega)
    have hi0Impl : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [artinLSeriesLocal, hi0Impl, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem cardEqIdeal : Fintype.card (ExpIdentityCarrier_2 S D) =
    Fintype.card (((j : Fin S.r) → expIdentity D (S.AlgSpanBoundCondition j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.AlgSpanBoundCondition j := SubSumMatrixCases.mulIdentity_180 S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.AlgSpanBoundCondition j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [SubSumMatrixCases.mulIdentity_95, powIdentity_788, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (SubSumMatrixCases.valuePos_11 S) _) S.hValuePos_10
  have hbase : S.cardOnePoint * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.AlgSpanBoundCondition j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.cardOnePoint * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.cardOnePoint * ∏ j : Fin S.r, S.N (j + 1) := by simp only [LogCondition_3.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.AlgSpanBoundCondition j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.AlgSpanBoundCondition j) * S.P ^ (S.r + S.a)) := by ring
  simp only [ExpIdentityCarrier_2, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def expIdentityCard (S : LogCondition_3) (D : Type) [Fintype D] [DecidableEq D] :
    ExpIdentityCarrier_2 S D ≃ ((j : Fin S.r) → expIdentity D (S.AlgSpanBoundCondition j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (homogeneousComponentEqBind S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨injectiveInProof_194, cardEqIdeal⟩)

variable (L : RedData S D)

theorem valuationIdentitySubmoduleIndepGt : IsUniformLocal fun ω => (L.V ω, L.A ω) := by
  have h1 := submoduleHASubmodule (E := fun ω => L.submoduleExpIdentity_2 ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.valuationIdentity_2
  have h2 := submoduleIndep h1 (Equiv.prodAssoc _ _ _).symm
  exact submoduleSubmoduleHA (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem equivFinIdentity_7 (ω : MixedSampleSpace) : expIdentityCard S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (closedInProof_14 (L.V ω, L.A ω))) :=
  rfl

theorem redDataGt_2 : IsUniformLocal fun ω (j : Fin S.r) => L.H j ω := by
  have h := submoduleIndep (valuationIdentitySubmoduleIndepGt L) (expIdentityCard S D)
  simp only [equivFinIdentity_7] at h
  exact submoduleSubmoduleHA h

theorem injectiveGt_6 : ∃ (m : ℕ) (C : MixedSampleSpace → Fin m),
    IsUniformLocal (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ IsDeterminedBy C (fun ω => (L.V ω, L.A ω)) ∧
      IsDeterminedBy (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := submoduleIndep (valuationIdentitySubmoduleIndepGt L) (expIdentityCard S D)
  simp only [equivFinIdentity_7] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (closedInProof_14 (L.V ω, L.A ω)), h,
    dependsOnGt (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (closedInProof_14 p)), ?_⟩
  intro ω ω' e
  refine (expIdentityCard S D).injective ?_
  rw [equivFinIdentity_7, equivFinIdentity_7]
  exact e

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.NatCastDivCoeCastSuccTheory
