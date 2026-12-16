module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.GaloisReductionEstimates.LiftingModels.SubmonoidEndBound
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem submonoidEndIdentity_16 {g : mixedRenamingGroup} (hg : ∀ s', g • η.ringHomBound s' = η.ringHomBound s') (z : W.M.F) :
    submonoidEnd.isIntegralToSubring s (g • z) η = submonoidEnd.isIntegralToSubring s z η :=
  submonoidEndIdentity_3 η s hg z

theorem matrixNonneg_36 {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : MixedSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedByStabilizer T (η.ringHomBound s'))
    {R : (MixedSampleSpace → Γ) → W.M.F} (hR : IsCenteredEquivariant R) (hCardLeR : Le R R) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) :
    0 ≤ conePairing (submonoidEnd.coeffEqSupport _ (R E)) η := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun x : PrimeFieldClosure p => (x : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  refine ge_of_tendsto (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [submonoidEnd.zIdentity_3]
  exact matrixNonneg hR hCardLeR hE ((hη s').impMono hT)

theorem submonoidEndBound_15 {Δ : Type} {T : MixedSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedByStabilizer T (η.ringHomBound s')) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) :
    submonoidEnd.isIntegralToSubring s u η ≤ submonoidEnd.isIntegralToSubring s (projFixedByStabilizer T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have hDepPos_3 : DependsOn (pairVariables T (submoduleSize I₂)) ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro x y hxy
    show (T x, submoduleSize I₂ x) = (T y, submoduleSize I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have hlive : RenamingDisjointCondition (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).renamingZIdentity hDepPos_3
  have hDependsOnIdentity_2 : DependsOn T ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact submonoidEndBound_4 η s hDependsOnIdentity_2 hlive fun g hg => submonoidEndIdentity_16 η s (fun s' => hη s' g hg) u

theorem submonoidEndBound_9 {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : MixedSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedByStabilizer T (η.ringHomBound s'))
    {L : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Θ} (hL : IsUniformLocal L) (hLogBound_48 : Indep L Y) (hLogBound_47 : IsDeterminedBy L T) (logInProof_158 : IsDeterminedBy Y T)
    {x R : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (hR : IsCenteredEquivariant R) (hxR : IsCenteredEquivariant fun E => x E ⊞₂ R E) (hle : Le x R)
    (hCardLeR : Le R R) {z' : W.M.F} (hz' : IsPolarToInvariants z') (submoduleMatrix_225 : IsFixedByStabilizer Y z') :
    submonoidEnd.isIntegralToSubring s (x L ⊞₂ z') η ≤ submonoidEnd.isIntegralToSubring s (R L ⊞₂ z') η := by
  have hfix : ∀ {carrierInProof : Type} {Z : MixedSampleSpace → carrierInProof} {u v : W.M.F}, IsFixedByStabilizer Z u → IsFixedByStabilizer Z v → IsFixedByStabilizer Z (u ⊞₂ v) :=
    fun hu hvImpl => (submoduleMatrixIsClosed _).1.box _ hu _ hvImpl
  obtain ⟨A, hA, hMulNonneg_2⟩ := isRatLeSqrt Γ hT
  have hLogIdentity_44 : IsDeterminedBy (pairVariables L Y) T := fun ω ω' h => Prod.ext (hLogBound_47 ω ω' h) (logInProof_158 ω ω' h)
  have hCoeffMemL : Indep A L := hMulNonneg_2.mono (fun _ _ h => h) hLogBound_47
  have hIndepEqMono : Indep (pairVariables A L) Y := ((hMulNonneg_2.mono (fun _ _ h => h) hLogIdentity_44).elimInProof hLogBound_48).1
  have hAddEqIndepIff : IsUniformLocal (pairVariables (fun ω => L ω + -A ω) A) := (indepIff.2 ⟨hL, hA, hCoeffMemL.symm⟩).addGt fun a => -a
  have locInProof_63 : IsUniformLocal (fun ω => L ω + -A ω) := hAddEqIndepIff.computableGt
  have hV : ∀ {u : W.M.F}, IsFixedByStabilizer A u → IsFixedByStabilizer (pairVariables A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hVMemL : ∀ {u : W.M.F}, IsFixedByStabilizer L u → IsFixedByStabilizer (pairVariables A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have hSubmoduleMatrixEqMono_6 : ∀ {u : W.M.F}, IsFixedByStabilizer (fun ω => L ω + -A ω) u → IsFixedByStabilizer (pairVariables A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have hTT : ∀ {carrierInProof : Type} {Z : MixedSampleSpace → carrierInProof} {u : W.M.F}, IsDeterminedBy Z T → IsFixedByStabilizer Z u → IsFixedByStabilizer T u := fun hZImpl h => h.mono hZImpl
  have traceEqZero := hR.eqv.aevalEqU locInProof_63
  have notBallCountable := hR.isCentered _ locInProof_63
  have existsNumberFieldFinrank := hR.isCentered _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) hAddEqIndepIff.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := hCardLeR (fun ω => L ω + -A ω) A hAddEqIndepIff
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := submonoidEnd.addBound_8 η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := matrixNonneg_36 η hT hη hR hCardLeR locInProof_63
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [boxMidIdentityEq (x L) z', ← (distIdentity_3 hIndepEqMono.symm hz' submoduleMatrix_225 (hVMemL (hx.eqv.aevalEqU hL)) (hSubmoduleMatrixEqMono_6 traceEqZero)).2, e1]
  have s2 := submonoidEnd.addBound_8 η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := matrixNonneg_36 η hT hη hR hCardLeR hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (distIdentity_3 hIndepEqMono.symm hz' submoduleMatrix_225 (hfix (hV (hx.eqv.aevalEqU hA)) (hSubmoduleMatrixEqMono_6 traceEqZero)) (hV (hR.eqv.aevalEqU hA))).2,
      boxMidIdentityEq (x A), ← (distIdentity_3 hAddEqIndepIff.pEqZero notBallCountable traceEqZero (hx.eqv.aevalEqU hA) (hR.eqv.aevalEqU hA)).2,
      boxMidIdentityEq (x A) (R A), (distIdentity_3 hAddEqIndepIff.pEqZero notBallCountable traceEqZero (hR.eqv.aevalEqU hA) (hx.eqv.aevalEqU hA)).2, ← e2,
      ← (distIdentity_3 hCoeffMemL.symm existsNumberFieldFinrank (hR.eqv.aevalEqU hL) (hR.eqv.aevalEqU hA) (hx.eqv.aevalEqU hA)).2,
      (distIdentity_3 hIndepEqMono.symm hz' submoduleMatrix_225 (hVMemL (hR.eqv.aevalEqU hL)) (hV (hfix (hR.eqv.aevalEqU hA) (hx.eqv.aevalEqU hA)))).2,
      boxMidIdentityEq (z' ⊞₂ R L), boxMidIdentityEq (R A) (x A)]
  have hu : IsFixedByStabilizer T (z' ⊞₂ R L) := hfix (hTT logInProof_158 submoduleMatrix_225) (hTT hLogBound_47 (hR.eqv.aevalEqU hL))
  have hLocEqBy_10 : Loc (pairVariables A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, IsFixedByStabilizer A u → IsFixedByStabilizer (pairVariables A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, IsFixedByStabilizer T u → IsFixedByStabilizer (pairVariables A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have hMatrixNonneg_4 : SubmoduleMatrixSubmoduleSize ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.aevalEqU hA)) (hsnd hu)).impMono hLocEqBy_10
  have s3Impl := submonoidEndBound_15 η s hT hη hMatrixNonneg_4
  rw [projectionToBaseCongrMatrixEq hMulNonneg_2 (fun _ _ h => h) (hxR.isCentered A hA) (hxR.eqv.aevalEqU hA) hu,
    (show projFixedByStabilizer T (z' ⊞₂ R L) = z' ⊞₂ R L from projEqX ((submoduleMatrixIsClosed T).1.projIdentitySmul (submoduleMatrixIsClosed T).2) hu)] at s3Impl
  rw [r1] at s1
  rw [r2] at s2
  rw [boxMidIdentityEq (R L) z']
  linarith

theorem submonoidEndBound_7 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : MixedSampleSpace → Γ'} {Y : MixedSampleSpace → Γ}
    {arithmeticRoth : MixedSampleSpace → Fin N → Γ} (hYW : IsUniformLocal (pairVariables Y arithmeticRoth)) (isIntegralInProof_182 : Indep L (pairVariables Y arithmeticRoth)) {z : W.M.F} (hz : IsPolarToInvariants z)
    (hIntermediateFieldMembership : IsFixedByStabilizer L z) {e : (MixedSampleSpace → Γ) → W.M.F} (he : IsCenteredEquivariant e) (c : ℝ≥0) (σ : Fin N → mixedRenamingGroup)
    (hMatrixZModEqAdd : ∀ j, moveVar (σ j) L = L) (hYBound_2 : ∀ j, moveVar (σ j) Y = fun ω => Y ω + arithmeticRoth ω j)
    (hMulIdentity_22 : ∀ j s', σ j • η.ringHomBound s' = η.ringHomBound s') :
    submonoidEnd.isIntegralToSubring s (z ⊞₂ e Y) η - c * conePairing (entropyFiltration W Y) (e Y) - radius (e Y) * dist η (submonoidEnd.coeffEqSupport _ (c • entropyFiltration W arithmeticRoth)) / √(N : ℝ) ≤
      submonoidEnd.isIntegralToSubring s z η :=
  submonoidEndBound_8 η s hN hYW isIntegralInProof_182 hz hIntermediateFieldMembership he c σ hMatrixZModEqAdd hYBound_2 hMulIdentity_22

end ZeroFreeHalfPlane.Cone
