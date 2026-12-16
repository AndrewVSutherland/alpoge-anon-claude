module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.LeOfNotLtEvalAddMonoidHom
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisMLeNTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def equivProdAssoc_2 (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem localResolutionDataNeZero_4 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, ∀ j : Fin F.M,
    ∃ Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ (2 * F.r)),
      IsUniformLocal (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω))) ∧
      eventProbability (fun ω => Ê ω ≠ E.finrankBound (2 * F.r) (E.coeffIdentity F.X (F.elimInProof_4 j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, injectiveAlgebraMap_26⟩ := expIdentityBound_3 (L := L)
  obtain ⟨c₂, smoothCurve_4⟩ := mulLeSubmodule_3 (L := L)
  obtain ⟨c₃, hSubalgebraIdentity_5⟩ := residueIdentityLeTop (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, hCardBound_12, -, -⟩ := hSubalgebraIdentity_5 E (SubringLamCondition.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (hCardBound_12 F.q₁ (by simp)).2.1
  let e : expIdentity E.w.D F.q × (Fin F.M → expIdentity E.w.D F.q₁) ≃
      expIdentity E.w.D F.q₁ × (expIdentity E.w.D F.q × ({i : Fin F.M // i ≠ j} → expIdentity E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => expIdentity E.w.D F.q₁)).trans
      (equivProdAssoc_2 _ _ _)
  have hJV : IsUniformLocal (fun ω => (F.elimInProof_4 j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω))) := ExportDependsOnTheory.submoduleIndep F.valuationIdentity_2 e
  obtain ⟨submoduleZMod_135, hMonoElim, hElimBound⟩ := injectiveAlgebraMap_26 E (SubringLamCondition.mono (by simp) hE) (2 * F.r) F.q₁ (F.elimInProof_4 j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω)) hJV hs₁
  let e₂ : expIdentity E.w.D F.q₁ × (expIdentity E.w.D F.q × ({i : Fin F.M // i ≠ j} → expIdentity E.w.D F.q₁)) ≃
      (expIdentity E.w.D F.q × expIdentity E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → expIdentity E.w.D F.q₁) :=
    (equivProdAssoc_2 _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have hElimIdentity_27 : IsUniformLocal (fun ω => (F.X ω, F.elimInProof_4 j ω)) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω => (F.X ω, F.elimInProof_4 j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω) (ExportDependsOnTheory.submoduleIndep hJV e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hMonoIdentity_19 := (smoothCurve_4 E (SubringLamCondition.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.elimInProof_4 j) hElimIdentity_27 hq).2
  let κ : expIdentity E.w.D F.q × ({i : Fin F.M // i ≠ j} → expIdentity E.w.D F.q₁) → expIdentity E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => submoduleZMod_135 ω + E.finrankBound (2 * F.r) F.X ω) = fun ω => submoduleZMod_135 ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2 E (2 * F.r) F.X ω d
  refine ⟨fun ω => submoduleZMod_135 ω + E.finrankBound (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := IsUniformLocal.addGt (E := submoduleZMod_135) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω)) hMonoElim κ
    have h2 : IsUniformLocal (pairVariables (fun ω => submoduleZMod_135 ω + E.finrankBound (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω))) := by
      rw [hres]
      exact h1
    exact ExportDependsOnTheory.submoduleIndep h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.valuePos_2.le
    refine (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => submoduleZMod_135 ω ≠ E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω)
      (C := fun ω => E.finrankBound (2 * F.r) (E.coeffIdentity F.X (F.elimInProof_4 j)) ω ≠
        E.finrankBound (2 * F.r) F.X ω + E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [hElimBound, hMonoIdentity_19]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end ArtinLSeries.LocalResolutionData.IsGaloisMLeNTheory

end
