module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueGeometry.SplittingSteps.FinrankBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem coneIdentity_94 (S : PrimePowerFiltrationSystem D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) (ϱ : ℝ≥0) {G : MixedSampleSpace → σ → ZMod (p ^ n)}
    {T : MixedSampleSpace → Θ} (hG : IsUniformLocal G) (hGT : Indep G T) {y : W.M.F} (hy : IsFixedByStabilizer T y) :
    (y ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n A G) ⊞₂ ϱ • entropyFiltration W T = y ⊞₂ (ZeroFreeHalfPlane.Cone.lNeCard S n A G ⊞₂ ϱ • entropyFiltration W T) := by
  set c : MixedSampleSpace → Unit := fun _ => () with hc
  have hLocEqBy_8 : Loc T := hGT.2.1
  have hLocIdentity_70 : Loc (pairVariables G T) := Loc.evalEqZero hGT.1 hLocEqBy_8
  have hPowEqPowLePowRight_57 : Indep c (pairVariables G T) := (AbsSubLeExpectEqSumDivCardTheory.indepGt hLocIdentity_70).symm
  have hcTImpl : Indep c T := (AbsSubLeExpectEqSumDivCardTheory.indepGt hLocEqBy_8).symm
  have hIndepIdentity_163 : Indep G (pairVariables c T) := (Indep.elimInProof hPowEqPowLePowRight_57 hGT).2
  have hm := (ZeroFreeHalfPlane.Cone.spanIdentityEqv S hA).isCentered G hG
  have hmf : IsFixedByStabilizer G (ZeroFreeHalfPlane.Cone.lNeCard S n A G) := ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S hA hG
  have h0 : IsPolarToInvariants (0 : W.M.F) := SupportSingleSubsetIsDenseTheory.matrixCondition_3
  have rangeCondition_9 : IsFixedByStabilizer c (0 : W.M.F) := fun g _ => valueEqZero_4 g
  have hF : IsFixedByStabilizer T (ϱ • entropyFiltration W T) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hLocEqBy_8) ϱ
  have e1 := InjInjectivePadicValNatData.submoduleMatrixMonoEq hIndepIdentity_163 hcTImpl hm hmf h0 rangeCondition_9 hy hF
  have e2 := InjInjectivePadicValNatData.submoduleMatrixMonoEq hPowEqPowLePowRight_57 hGT h0 rangeCondition_9 hm hmf hy hF
  simp only [boxEqTop, xIdentity] at e1 e2
  rw [boxMidIdentityEq y, ← e1, e2]

theorem coneIdentity_50 (S : PrimePowerFiltrationSystem D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) {ϱ : ℝ≥0} (hLamBound_3 : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ ϱ)
    {F : MixedSampleSpace → σ → ZMod (p ^ n)} {T : MixedSampleSpace → Θ} (hU : IsUniformLocal (pairVariables F T)) {y : W.M.F} (hy : IsFixedByStabilizer T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • entropyFiltration W T =
      (y ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n A F) ⊞₂ ϱ • entropyFiltration W T := by
  classical
  obtain ⟨hFu, -, onePointZMod_41⟩ := indepIff.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨hByIdentity_43, hPiCongrRight⟩ := onePointZMod_41.mvPolynomialDvdAeval hFu e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at hByIdentity_43 hPiCongrRight
  have hshift : ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • entropyFiltration W T =
      ZeroFreeHalfPlane.Cone.lNeCard S n A F ⊞₂ ϱ • entropyFiltration W T := by
    obtain ⟨hEImpl, hi'⟩ := onePointZMod_41.mvPolynomialDvdAeval hFu fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := addIdentity_10 (ZeroFreeHalfPlane.Cone.spanIdentityEqv S hA).eqv (ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S hA hLamBound_3) hEImpl hi'
      fun d α => φ α d
    have hcoord : ∀ α, IsUniformLocal fun ω => F ω α := fun α =>
      hFu.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have mkRep : ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        ZeroFreeHalfPlane.Cone.lNeCard S n A F :=
      spanIdentity fun α _ => ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 S (hA α) (u α) (hcoord α)
    rw [mkRep] at key
    exact key
  rw [coneIdentity_94 S hA ϱ hByIdentity_43 hPiCongrRight hy, coneIdentity_94 S hA ϱ hFu onePointZMod_41 hy, hshift]

end ArtinLSeries.GaloisConjugateShifts
