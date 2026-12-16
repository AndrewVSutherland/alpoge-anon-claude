module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
public import P.ResidueConePoints.ProfileSpans.ExistsSubmoduleIndep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indepEqSetoid {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.NumberFieldCloseLogHeightSetupData N) {X : MixedSampleSpace → expIdentity w.D N} (hX : IsUniformLocal X) :
    ∃ (m : ℕ) (R : MixedSampleSpace → Fin m), IsUniformLocal R ∧ Indep (submoduleInProof_48 p X) R ∧
      Setoid.ker (pairVariables (submoduleInProof_48 p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.hPowIdentity_2
    have hk0Impl : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ hk0Impl
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : expIdentity w.D N →+ AlgebraicClosureZMod p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (AlgebraicClosureZMod p.1.P) (x c) * p.1.ι (w.linearIndependentMemSubmodule 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, submoduleInProof_48 p X o = φ (X o) := by
    intro o
    simp only [submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5, lieLeNorm, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : expIdentity w.D N →+ φ.range := φ.rangeRestrict
  let E : MixedSampleSpace → φ.range := fun o => f (X o)
  have hE : IsUniformLocal E := hX.comp (cardEqFintypeCardCardSubtype f φ.rangeRestrict_surjective)
  have hSubmoduleIdentity_56 : ∀ o, submoduleInProof_48 p X o = (E o : AlgebraicClosureZMod p.1.P) := fun o => hcap o
  have hQuotientEqCircleMap : 0 < Fintype.card (expIdentity w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary MixedSampleSpace)⟩
  have coeffInProof_63 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary MixedSampleSpace)⟩
  have hSLeUniv : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (expIdentity w.D N) := by
    intro d
    have h1 : eventProbability (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [filterIdentityUnivGt hX (fun a => f a = d), ContinuousDifferentiableCondition.degreeOfEqMinpoly] at h1
    rw [Fintype.card_subtype]
    have hCardIdentity_44 : (0 : ℝ) < Fintype.card (expIdentity w.D N) := by exact_mod_cast hQuotientEqCircleMap
    have hCardIdentity_36 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast coeffInProof_63
    rw [div_eq_div_iff hCardIdentity_44.ne' hCardIdentity_36.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (expIdentity w.D N) / Fintype.card φ.range with hMEqAdd
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left coeffInProof_63.ne' (hSLeUniv d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : expIdentity w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : MixedSampleSpace → Fin m := fun ω => (Φ (X ω)).2 with hSubmoduleConditionEqMaxSubmodule
  have hp : pairVariables E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : IsUniformLocal (pairVariables E R) := by
    rw [hp]
    exact ExportDependsOnTheory.submoduleIndep hX Φ
  obtain ⟨-, hR, hAlgebraMapMembership⟩ := indepIff.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine hAlgebraMapMembership.mono ?_ (submoduleInjectiveSubmodule R)
    intro ω ω' h
    rw [hSubmoduleIdentity_56, hSubmoduleIdentity_56, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [pairVariables, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [hSubmoduleIdentity_56, hSubmoduleIdentity_56] at this
      exact this
    · intro h
      simp only [pairVariables, Prod.mk.injEq]
      exact ⟨by rw [hSubmoduleIdentity_56, hSubmoduleIdentity_56]; simp only [E, h], by simp only [hSubmoduleConditionEqMaxSubmodule, h]⟩
  · have h1 : m ≤ Fintype.card (expIdentity w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (expIdentity w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory
