module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsNormEqHP
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

def coeffMembershipIdentity (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def zilberPinkHeightsIdentity (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.fractionRingAlgebraMap P (n + 1) (T.coeffMembershipIdentity P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def prodMemF (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.fractionRingAlgebraMap P (n + 1) T.H

def idealInProof (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.zilberPinkHeightsIdentity P n)⁻¹ * w.fractionRingAlgebraMap P (n + 1) (T.existsIdealMvPolynomial l)).val : ℤ)

def submoduleZMod_12 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    MixedSampleSpace → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.zilberPinkHeightsIdentity P n * (T.prodMemF P n)⁻¹ * w.fractionRingAlgebraMap P (n + 1) (T.U' β N' o - T.U β N' o)

def submoduleZMod_23 (P : Nat.Primes) (n : ℕ) (E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.zilberPinkHeightsIdentity P n * (T.prodMemF P n)⁻¹) * E o

def submoduleInProof_189 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → MixedSampleSpace → ℤ :=
  ![fun o => ((w.fractionRingAlgebraMap P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.submoduleZMod_12 β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem dependsOnSubmodule_2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.submoduleInProof_189 β N' P n i) (w.cardInProof_6 Y N' : Set MixedAlphabetIndex) := by
  have hM : IsDeterminedBy (T.submoduleInProof_189 β N' P n i) (submoduleSize (w.cardInProof_6 Y N')) := by
    intro a b hab
    have h0 : a (coordIndex Y 0) = b (coordIndex Y 0) := congrFun hab ⟨coordIndex Y 0, by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20]⟩
    have h1 : a (coordIndex (w.cardInProof_5 Y N') 1) = b (coordIndex (w.cardInProof_5 Y N') 1) :=
      congrFun hab ⟨coordIndex (w.cardInProof_5 Y N') 1, by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20]⟩
    have h2 : a (coordIndex (w.cardInProof_5 Y N') 2) = b (coordIndex (w.cardInProof_5 Y N') 2) :=
      congrFun hab ⟨coordIndex (w.cardInProof_5 Y N') 2, by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20]⟩
    have hU : T.submoduleExpIdentity_9 β N' a = T.submoduleExpIdentity_9 β N' b := by simp only [submoduleExpIdentity_9, coordVar, h0, h1]
    have hU' : T.submoduleExpIdentity_8 β N' a = T.submoduleExpIdentity_8 β N' b := by simp only [submoduleExpIdentity_8, coordVar, h0, h2]
    have toFunFinsupp : T.U β N' a = T.U β N' b := by simp only [U, submoduleInProof_5, hU]
    have hInrIdentity_18 : T.U' β N' a = T.U' β N' b := by simp only [U', submoduleInProof_5, hU']
    fin_cases i
    · simp [submoduleInProof_189, toFunFinsupp]
    · simp [submoduleInProof_189, submoduleZMod_12, toFunFinsupp, hInrIdentity_18]
  exact ExportDependsOnTheory.dependsOnInProof_3 (ExportDependsOnTheory.dependsOnSubmoduleSize _) hM

theorem idealEqAdd (l : Bool × 𝓞 L) :
    ((T.idealInProof P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.zilberPinkHeightsIdentity P n)⁻¹ * w.fractionRingAlgebraMap P (n + 1) (T.existsIdealMvPolynomial l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [idealInProof, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mulIdentity_340 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : MixedSampleSpace) :
    T.H * T.Yv β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.exists_etale_mvPolynomialHom_castAdd_coord β N').choose_spec (coordVar Y 0 o) (coordVar Y 0 o) (coordVar (w.cardInProof_5 Y N') 2 o)
      (coordVar (w.cardInProof_5 Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [Yv, dif_pos hd]
  exact hd.choose_spec.symm

theorem mulIdentity_631 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : MixedSampleSpace) :
    T.H * (T.IntermediateFieldFiniteDimensional_2 β N' l o - T.U β N' o) = T.existsIdealMvPolynomial l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.mulIdentity_340 β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.Yv β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.Yv β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem isUnitEqZMod (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.zilberPinkHeightsIdentity P n) ∧ w.fractionRingAlgebraMap P (n + 1) (T.coeffMembershipIdentity P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.zilberPinkHeightsIdentity P n := by
  have hS : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.zModIdentity_19 hS (show 1 ≤ n + 1 by omega) (T.coeffMembershipIdentity P)
  have h2 := w.zModIdentity_19 hS (show 2 ≤ n + 1 by omega) (T.coeffMembershipIdentity P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.fractionRingAlgebraMap P 1 (T.coeffMembershipIdentity P) = 0 := T.derivativeEqNatDegree P hP
  have e2 : w.fractionRingAlgebraMap P 2 (T.coeffMembershipIdentity P) ≠ 0 := T.uIdentity_5 P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have hMulNonneg : (w.fractionRingAlgebraMap P (n + 1) (T.coeffMembershipIdentity P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have realInProof_51 : T.zilberPinkHeightsIdentity P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold zilberPinkHeightsIdentity; rw [hMulNonneg]
  refine ⟨?_, ?_⟩
  · rw [realInProof_51, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [realInProof_51, ← ZMod.natCast_zmod_val (w.fractionRingAlgebraMap P (n + 1) (T.coeffMembershipIdentity P)), hk, Nat.cast_mul]

theorem isUnitInProof_25 (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) : IsUnit (T.prodMemF P n) := by
  have hS : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.zModIdentity_19 hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold prodMemF
  rw [← ZMod.natCast_zmod_val (w.fractionRingAlgebraMap P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem addEqIdeal (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : MixedSampleSpace) :
    w.fractionRingAlgebraMap P (n + 1) (T.IntermediateFieldFiniteDimensional_2 β N' l o) =
      w.fractionRingAlgebraMap P (n + 1) (T.U β N' o) + ((T.idealInProof P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.submoduleZMod_12 β N' P n o := by
  have hS : P ∈ w.submoduleAddSubmonoid := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.isUnitEqZMod hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.isUnitInProof_25 (n := n) hIn hP)
  have hL := congrArg (w.primesZMod P hS (n + 1)) (T.mulIdentity_631 β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.idealEqAdd]
  simp only [submoduleZMod_12, prodMemF, w.spanIdentity_12 hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.primesZMod P hS (n + 1) (T.IntermediateFieldFiniteDimensional_2 β N' l o) - w.primesZMod P hS (n + 1) (T.U β N' o)) *
        (w.primesZMod P hS (n + 1) T.H)⁻¹ * w.primesZMod P hS (n + 1) T.H) * e1 +
      (-(w.primesZMod P hS (n + 1) (T.IntermediateFieldFiniteDimensional_2 β N' l o) - w.primesZMod P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.zilberPinkHeightsIdentity P n)⁻¹ * T.zilberPinkHeightsIdentity P n * (w.primesZMod P hS (n + 1) T.H)⁻¹) * hL

theorem addIdentity_443 (u : 𝓞 L) : T.existsIdealMvPolynomial (true, u + T.u P) = T.existsIdealMvPolynomial (false, u) + T.coeffMembershipIdentity P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem idealIdentity_14 (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.idealInProof P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.idealInProof P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.isUnitEqZMod hIn hP hn).1
  rw [T.idealEqAdd, T.idealEqAdd, T.addIdentity_443, map_add, (T.isUnitEqZMod hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem zModIdentity_129 (hS : P ∈ w.submoduleAddSubmonoid) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (AlgebraicClosureZMod P) (w.fractionRingAlgebraMap P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.zModIdentity_19 hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.hPrimesZModIdentity P hS a, ← w.spanIdentity_12 hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (AlgebraicClosureZMod P) (P : ℕ)]

theorem idealIdentity_12 (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.existsIdealMvPolynomial l) = (((T.zilberPinkHeightsIdentity P n).val : ℕ) : AlgebraicClosureZMod P) * ((T.idealInProof P n l : ℤ) : AlgebraicClosureZMod P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.isUnitEqZMod hIn hP hn).1
  have hsplit : w.fractionRingAlgebraMap P (n + 1) (T.existsIdealMvPolynomial l) =
      T.zilberPinkHeightsIdentity P n * ((T.zilberPinkHeightsIdentity P n)⁻¹ * w.fractionRingAlgebraMap P (n + 1) (T.existsIdealMvPolynomial l)) := by
    linear_combination (-(w.fractionRingAlgebraMap P (n + 1) (T.existsIdealMvPolynomial l))) * e1
  rw [zModIdentity_129 (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, idealInProof, Int.cast_natCast]

theorem submoduleZModSubmodule (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.subalgebraInProof ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : w.SubmoduleCondition_2 P n τ E (T.V β N')) :
    ZeroFreeHalfPlane.SubmoduleCondition_2 τ ![E 0, T.submoduleZMod_23 P n (E 1)] (T.submoduleInProof_189 β N' P n) := by
  have hS : P ∈ w.submoduleAddSubmonoid := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.isUnitEqZMod hIn hP hn).1
  have hh := T.isUnitInProof_25 (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.zilberPinkHeightsIdentity P n * (T.prodMemF P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.prodMemF P n)⁻¹, T.prodMemF P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.fractionRingAlgebraMap P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.fractionRingAlgebraMap P n a := by
    intro a
    rw [Int.cast_natCast, w.spanIdentity_12 hS, w.spanIdentity_12 hS, w.primesInProof_2 P hS n a]
  have hy : ∀ o, (((T.submoduleZMod_12 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.zilberPinkHeightsIdentity P n * (T.prodMemF P n)⁻¹) *
        w.fractionRingAlgebraMap P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [submoduleZMod_12, map_mul]
    rw [w.zModIdentity_19 hS (Nat.le_succ n)]
  refine ⟨IsUniformLocal.surjectiveHasRightInverse hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, submoduleZMod_23]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.fractionRingAlgebraMap P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.zilberPinkHeightsIdentity P n * (T.prodMemF P n)⁻¹) *
        E 1 o = (((T.submoduleZMod_12 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
