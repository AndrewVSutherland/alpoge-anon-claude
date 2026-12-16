module
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.ResidueConePoints.PrimewiseSpans.PolynomialIdentityIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DivLtOfLtMulAddMulDivLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

def zMod_117 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem zModIdentity_338 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (zMod_117 a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem zModIdentity_179 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : MixedSampleSpace → ZMod ((P : ℕ) ^ m)} (hE : ZModCondition_2 τ E (lieLeNorm X)) :
    ∃ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (lieLeNorm X) ∧
      ∀ ω, lowDigits (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := zMod_117 ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := zModLePow (m := (P : ℕ) ^ n) hX
  let R : MixedSampleSpace → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : MixedSampleSpace → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have hSubmoduleIndepIdentity : IsUniformLocal (pairVariables R U) := ExportDependsOnTheory.submoduleIndep hH.1 e
  obtain ⟨hR, hU, hIndepIff_78⟩ := indepIff.1 hSubmoduleIndepIdentity
  have hPolynomialIdentityIdentity_24 : ∀ ω, R ω = lowDigits (P : ℕ) m (H ω) := fun ω => zModIdentity_338 _ _ _ hN (H ω)
  have hZModConditionEqBy_3 : ZModCondition_2 ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (lieLeNorm X) := by
    refine ⟨hR, le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun ω => H ω ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [hPolynomialIdentityIdentity_24, hc]
    exact polynomialIdentityEqZMod_3 hmn (lieLeNorm X ω)
  have hAlgebraMapMembership := ZModCondition_2.integralBoundEqZero hE hZModConditionEqBy_3
  have hZMod_15 : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      eventProbability (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), eventProbability fun ω => (E ω, c) ∈ A) + eventProbability (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : eventProbability (fun ω => (E ω, U ω) ∈ A) ≤ eventProbability (fun ω => (R ω, U ω) ∈ A) + eventProbability (fun ω => E ω ≠ R ω) :=
      AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : eventProbability (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), eventProbability fun ω => (R ω, c) ∈ A :=
      AbsSubLeExpectEqSumDivCardTheory.sumIdentityLocGtGt hU hIndepIff_78.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), eventProbability (fun ω => (R ω, c) ∈ A) = eventProbability (fun ω => (E ω, c) ∈ A) :=
      fun c => (AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hR (fun r => (r, c) ∈ A)).trans
        (AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, hDU⟩ := AbsSubLeExpectEqSumDivCardTheory.disjointIdentity (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 hZMod_15
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact ExportDependsOnTheory.submoduleIndep (indepIff.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have k1Impl : eventProbability (fun ω => e.symm (E ω, D ω) ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm X) ω) ≤
        eventProbability (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + eventProbability (fun ω => H ω ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm X) ω) :=
      AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω hB hC hNeInProof => by
        push_neg at hB hC
        apply hNeInProof
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have k2Impl : eventProbability (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ eventProbability (fun ω => E ω ≠ R ω) + eventProbability (fun ω => D ω ≠ U ω) :=
      AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω hB hC h => h.elim hB hC
    refine le_trans k1Impl ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [zModIdentity_338] at h
    exact h

end ArtinLSeries.DivLtOfLtMulAddMulDivLeftTheory
