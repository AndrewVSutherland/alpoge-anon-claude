module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.IdealIdentity
public import P.WittLinearExtension.DenseCores.Core

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

section resInProof_32

variable {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j}

theorem coreSpanMembershipGt [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    normLeBoundedContinuousFunction W (fun i => Z (f i)) u = normLeBoundedContinuousFunction W Z t := by
  classical
  obtain ⟨c⟩ := coreInProof_6 hK W
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := existsMatrixConditionSubmoduleMatrix W c hZImpl hL
  rw [← unfoldSpanIdentityEq W c (fun i => hL (f i)), ← unfoldSpanIdentityEq W c hL]
  congr 1
  refine spanInProof_19.ext (ZeroFreeHalfPlane.spanMembership spanInProof_19 _ fun i => spanInProof_19.smul _ _ (hmem (f i)))
    (ZeroFreeHalfPlane.spanMembership spanInProof_19 _ fun j => spanInProof_19.smul _ _ (hmem j)) fun z hz => ?_
  rw [matrixIdentity_348 c.W' spanInProof_19 (fun i => hmem (f i)) hz, matrixIdentity_348 c.W' spanInProof_19 hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * conePairing z (entropyFiltration c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end resInProof_32

def elimInProof_122 (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance elimInProof_122.instElim (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (elimInProof_122 κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def elimInProof_96 {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → elimInProof_122 κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def zModElim {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, elimInProof_122 κ A B j where
  toFun x j := elimInProof_96 e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [elimInProof_96]
  right_inv y := funext fun j => by cases j <;> simp [elimInProof_96]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem resEqTop_2 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {k : mixedRenamingGroup} {TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData}
    (hk : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) (hAddIdentity_12 : ∀ α, moveVar k (W α) = W α)
    (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (hBMemW : BallEvalCondition.Is (fun o α => W α o))
    (hGt_11 : BallEvalCondition.LocSetoidCondition (fun o γ => X γ o))
    (hRangeGt : TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, ExpIdentitySpanCondition w p W C ∧ normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (W α)) t ⊞₂ C = BallEvalCondition.top (w.A.res p.1.P) ∧
      radius (BallEvalCondition.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        conePairing (BallEvalCondition.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : AlgebraicClosureZMod p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := SurjInvEqSurjInvTheory.idealIdentity_9 (w.linearIndependentMemSubmodule 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, MixedSampleSpace → elimInProof_122 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => elimInProof_96 e j (fun α => W α o) with spaceInProof_38
  have hIsUnitEqBy : IsUniformLocal (fun o α => W α o) := ExportDependsOnTheory.submoduleHASubmodule hG.hGt
  have hZu : IsUniformLocal (fun o j => Z j o) := ExportDependsOnTheory.submoduleIndep hIsUnitEqBy (zModElim e)
  obtain ⟨hZe, hAlgebraicIndependentGt⟩ := iffCardSubmoduleIndep.1 hZu
  have hL : ∀ j, Loc (Z j) := fun j => (hZe j).1
  set M := w.A.res p.1.P
  have htop : BallEvalCondition.top M = normLeBoundedContinuousFunction M Z 1 := by
    have h1 : BallEvalCondition.top M = entropyFiltration M (fun o α => W α o) := by
      unfold FamElimInrDepNilData.top entropyFiltration
      rw [hBMemW]
    rw [h1, yIdentity M hAlgebraicIndependentGt hL]
    refine leAntisymmSetoidBoundEq (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (zModElim e).injective h
    · exact congrArg (zModElim e) h
  have hclImpl : ∀ α o, submoduleInProof_48 p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [submoduleInProof_48, Z, elimInProof_96, he, RingHom.kerLift_mk]
  have hA : normLeBoundedContinuousFunction M (fun α => submoduleInProof_48 p (W α)) t = normLeBoundedContinuousFunction M Z (Sum.elim t 0) := by
    have h1 : normLeBoundedContinuousFunction M (fun α => submoduleInProof_48 p (W α)) t = normLeBoundedContinuousFunction M (fun α => Z (.inl α)) t := by
      unfold normLeBoundedContinuousFunction
      congr 1
      funext α
      congr 1
      refine leAntisymmSetoidBoundEq (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [hclImpl, hclImpl, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← hclImpl, ← hclImpl, h])
    rw [h1]
    refine coreSpanMembershipGt M hK hAlgebraicIndependentGt hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set hCardEquiv := Fintype.equivFin (κ ⊕ κ)
  refine ⟨normLeBoundedContinuousFunction M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => elimInProof_122 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (hCardEquiv.symm i),
      fun i x => elimInProof_96 e (hCardEquiv.symm i) x, fun i => s (hCardEquiv.symm i), ?_⟩
    show normLeBoundedContinuousFunction M Z s = normLeBoundedContinuousFunction M (fun i => Z (hCardEquiv.symm i)) (fun i => s (hCardEquiv.symm i))
    refine (coreSpanMembershipGt M hK hAlgebraicIndependentGt hL hCardEquiv.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => hCardEquiv.symm i = j) = {hCardEquiv j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← addIdentity_48 M hK hAlgebraicIndependentGt hL, hsum]
  · rw [htop, ← RadialMetricAction.matrixEqPow, matrixEqAdd M hK hAlgebraicIndependentGt hL, matrixEqAdd M hK hAlgebraicIndependentGt hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(hZe (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
