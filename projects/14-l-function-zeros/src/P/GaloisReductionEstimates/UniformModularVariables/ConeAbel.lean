module

public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition
import P.GaloisReductionEstimates.UniformModularVariables.DistIdentity
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ToFunInvFun
import P.Framework.PrimePowerFiltrations.EquivariantRules.StarIdentity
import P.GaussianGeometryEstimates.Ultralimits.NatDegreeIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem coneInProof_32 (hW : ZeroFreeHalfPlane.IooCondition) {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α))
    (hb : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b α)) (hab : ∀ α i, ∀ μ ∈ windowRange p, a α i μ ≤ b α i μ)
    {h : (MixedSampleSpace → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ e : ℝ} (hδ : 0 ≤ δ)
    (coneInProof_47 : DistSubmoduleCondition δ h (ZeroFreeHalfPlane.Cone.lNeCard S n b))
    (he : ∀ E : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal E →
      conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n b E) (ZeroFreeHalfPlane.Cone.lNeCard S n a E) - conePairing (h E) (ZeroFreeHalfPlane.Cone.lNeCard S n a E) ≤ e) :
    DistSubmoduleCondition (√(2 * e + 4 * δ * √(∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (a α) (a α)))) (ZeroFreeHalfPlane.Cone.lNeCard S n a) h := by
  classical
  set P := ZeroFreeHalfPlane.Cone.lNeCard S n a
  set M := ZeroFreeHalfPlane.Cone.lNeCard S n b
  set N := √(∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (a α) (a α)) with hXIdentity_2
  have instProperSpaceMatrix : IsCenteredEquivariant P := ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha
  have powBoundInProof_57 : IsCenteredEquivariant M := ZeroFreeHalfPlane.Cone.spanIdentityEqv S hb
  have logHeightInProof_11 : Le P P := ZeroFreeHalfPlane.Cone.towerBoundInProof_3 S ha ha fun _ _ _ _ => le_rfl
  have hPowBound_76 : Le P M := ZeroFreeHalfPlane.Cone.towerBoundInProof_3 S ha hb hab
  have inlInr : 0 ≤ N := Real.sqrt_nonneg _
  have mvPolynomialEqNorm : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → radius (P F) = N := by
    intro F hF
    have h2 : radius (P F) ^ 2 = ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (a α) (a α) := by
      rw [← RadialMetricAction.matrixEqPow]; exact ZeroFreeHalfPlane.Cone.matrixEqSum S ha ha hF
    rw [hXIdentity_2, ← h2, Real.sqrt_sq (RadialMetricAction.valueNonneg _)]
  have hba : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n ((b + a) α) := fun α => by
    obtain ⟨m1, ⟨B1Impl, h1⟩, d1, z1Impl⟩ := hb α
    obtain ⟨prodEqMul, ⟨B2Impl, h2⟩, d2, z2Impl⟩ := ha α
    refine ⟨fun m => (m1 m).add (prodEqMul m), ⟨B1Impl + B2Impl, fun m μ => add_le_add (h1 m μ) (h2 m μ)⟩,
      fun m μ => add_le_add (d1 m μ) (d2 m μ), fun m hm => ?_⟩
    simp only [Pi.add_apply, z1Impl m hm, z2Impl m hm, add_zero]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ α, ∀ μ ∈ windowRange p, a α 0 μ ≤ K := by
    choose c hc using fun α => (ha α).2.1
    exact ⟨∑ α, c α, fun α μ _ =>
      (hc α 0 μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  have overInProof_24 : Le P fun F => K • entropyFiltration W F := ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S ha hK
  have hLamEqLamSubmodule : IsCenteredEquivariant fun F : MixedSampleSpace → σ → ZMod (p ^ n) => K • entropyFiltration W F := ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.eqvSmulGt submoduleInProof_64 K
  have hLocIdentity_12 : ∀ {Γ₁ : Type} (Z : MixedSampleSpace → Γ₁), ResidueGeometry.IsFixedByStabilizer Z (0 : W.M.F) := by
    intro Γ₁ Z g _
    calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [RadialMetricAction.valueEqZero_3]
      _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
      _ = 0 := by rw [RadialMetricAction.valueEqZero_3]
  have hMatrixConditionEqBy_16 : ResidueGeometry.IsPolarToInvariants (0 : W.M.F) := by
    intro q _
    exact (RadialMetricAction.matrixEqZero_2 q).le
  have arrGt : ∀ {Γ₁ Γ₂ : Type} (X : MixedSampleSpace → Γ₁) (f : Γ₁ → Γ₂), IsDeterminedBy (fun ω => f (X ω)) X := by
    intro Γ₁ Γ₂ X f ω ω' hω
    exact congrArg f hω
  have coeffIffRange : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : MixedSampleSpace → Γ₁} {Z' : MixedSampleSpace → Γ₂}, Indep Z Z' →
      ∀ {x x' y : W.M.F}, ResidueGeometry.IsPolarToInvariants x → ResidueGeometry.IsPolarToInvariants x' → ResidueGeometry.IsPolarToInvariants (x ⊞₂ x') →
      ResidueGeometry.IsFixedByStabilizer Z x → ResidueGeometry.IsFixedByStabilizer Z x' → ResidueGeometry.IsFixedByStabilizer Z' y → (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x x' y hx hx' hxx fx fx' xEqZero
    have := (distIdentity_2 hi hx hx' hxx fx fx' xEqZero (hLocIdentity_12 Z')).2.2
    simpa only [RadialMetricAction.boxEqTop] using this
  have hSubmoduleIndep : ∀ {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂] {Z : MixedSampleSpace → Γ₁} {Z' : MixedSampleSpace → Γ₂}, Indep Z Z' →
      ∀ {x y y' : W.M.F}, ResidueGeometry.IsPolarToInvariants x → ResidueGeometry.IsFixedByStabilizer Z x → ResidueGeometry.IsFixedByStabilizer Z' y →
      ResidueGeometry.IsFixedByStabilizer Z' y' → (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
    intro Γ₁ Γ₂ _ _ Z Z' hi x y y' hx fx xEqZero closeInProof
    have hx0 : ResidueGeometry.IsPolarToInvariants (x ⊞₂ 0) := by rwa [RadialMetricAction.boxEqTop x]
    have := (distIdentity_2 hi hx hMatrixConditionEqBy_16 hx0 fx (hLocIdentity_12 Z) xEqZero closeInProof).2.2
    simpa only [RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity] using this
  rw [iffHEIndepIff]
  intro T hT
  obtain ⟨G, hG, hGT⟩ := isRatLeSqrt ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) hT.1
  have InlIdentityReprCondition : IsUniformLocal (pairVariables G T) := indepIff.mpr ⟨hG, hT, hGT⟩
  have mk : ∀ {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
      (f : ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) × (σ → ZMod (p ^ n)) → Δ),
      (∀ x y, f (x + y) = f x + f y) → Function.Surjective f → IsUniformLocal fun ω => f (G ω, T ω) :=
    fun f hf hs => ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt InlIdentityReprCondition f hf hs
  set B : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => (G ω).1
  set R : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => (G ω).2
  set B₀ : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => B ω - R ω
  set T₀ : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => R ω + T ω
  set B' : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => B ω + T ω
  have hAbelIdentity_15 : IsUniformLocal (pairVariables B T) := mk (fun q => (q.1.1, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have hAbelIdentity_8 : IsUniformLocal (pairVariables T R) := mk (fun q => (q.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.2), y.1), by ext <;> simp⟩
  have hAbelIdentity_9 : IsUniformLocal (pairVariables R T) := mk (fun q => (q.1.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1), y.2), by ext <;> simp⟩
  have hAbelIdentity : IsUniformLocal (pairVariables T₀ T) := mk (fun q => (q.1.2 + q.2, q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((0, y.1 - y.2), y.2), by ext <;> simp⟩
  have hAbelIdentity_2 : IsUniformLocal (pairVariables B₀ R) := mk (fun q => (q.1.1 - q.1.2, q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1 + y.2, y.2), 0), by ext <;> simp⟩
  have hAbelIdentity_11 : IsUniformLocal (pairVariables B₀ T₀) := mk (fun q => (q.1.1 - q.1.2, q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, 0), y.2), by ext <;> simp⟩
  have hAbelIdentity_10 : IsUniformLocal (pairVariables R (pairVariables B₀ T₀)) := mk (fun q => (q.1.2, (q.1.1 - q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1 + y.1, y.1), y.2.2 - y.1), by ext <;> simp⟩
  have hAbelIdentity_5 : IsUniformLocal (pairVariables (pairVariables B₀ R) T₀) := mk (fun q => ((q.1.1 - q.1.2, q.1.2), q.1.2 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1 + y.1.2, y.1.2), y.2 - y.1.2), by ext <;> simp⟩
  have hAbelIdentity_7 : IsUniformLocal (pairVariables B (pairVariables R T₀)) := mk (fun q => (q.1.1, (q.1.2, q.1.2 + q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2 - y.2.1), by ext <;> simp⟩
  have hAbelIdentity_4 : IsUniformLocal (pairVariables B (pairVariables R T)) := mk (fun q => (q.1.1, (q.1.2, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1, y.2.1), y.2.2), by ext <;> simp⟩
  have hAbelIdentity_3 : IsUniformLocal (pairVariables (pairVariables T R) B') := mk (fun q => ((q.2, q.1.2), q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1.1, y.1.2), y.1.1), by ext <;> simp⟩
  have hAbelIdentity_14 : IsUniformLocal (pairVariables T B') := mk (fun q => (q.2, q.1.1 + q.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2 - y.1, 0), y.1), by ext <;> simp⟩
  have hAbelIdentity_13 : IsUniformLocal (pairVariables R (pairVariables B T)) := mk (fun q => (q.1.2, (q.1.1, q.2))) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.2.1, y.1), y.2.2), by ext <;> simp⟩
  have hAbelIdentity_6 : IsUniformLocal (pairVariables (pairVariables B T) R) := mk (fun q => ((q.1.1, q.2), q.1.2)) (fun x y => by ext <;> simp <;> abel)
    fun y => ⟨((y.1.1, y.2), y.1.2), by ext <;> simp⟩
  have hCone_15 : IsUniformLocal (pairVariables (pairVariables B R) T) := InlIdentityReprCondition
  have hB : IsUniformLocal B := (indepIff.mp hAbelIdentity_15).1
  have hIndepEqIndepIff_14 : Indep B T := (indepIff.mp hAbelIdentity_15).2.2
  have hR : IsUniformLocal R := (indepIff.mp hAbelIdentity_9).1
  have hIndepEqIndepIff_17 : Indep R T := (indepIff.mp hAbelIdentity_9).2.2
  have hB₀ : IsUniformLocal B₀ := (indepIff.mp hAbelIdentity_2).1
  have hT₀ : IsUniformLocal T₀ := (indepIff.mp hAbelIdentity).1
  have hB' : IsUniformLocal B' := (indepIff.mp hAbelIdentity_14).2.1
  have hIndepEqIndepIff_9 : Indep T B' := (indepIff.mp hAbelIdentity_14).2.2
  have hIndepIffIdentity_37 := (indepIff.mp hAbelIdentity_11).2.2
  have hIndepIffIdentity_41 := (indepIff.mp hAbelIdentity_10).2.2
  have hIndepIffIdentity_21 := (indepIff.mp hAbelIdentity_5).2.2
  have hIndepIffIdentity_33 := (indepIff.mp hAbelIdentity_7).2.2
  have hIndepIffIdentity_32 := (indepIff.mp hAbelIdentity_4).2.2
  have hIndepIffIdentity_42 := (indepIff.mp hCone_15).2.2
  have hIndepIffIdentity_23 := (indepIff.mp hAbelIdentity_3).2.2
  have hIndepIffIdentity_43 := (indepIff.mp hAbelIdentity_13).2.2
  have hIndepIffIdentity_20 := (indepIff.mp hAbelIdentity_6).2.2
  have mvPolynomialPowerSeries : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → ResidueGeometry.IsFixedByStabilizer F (P F) := fun F hF => instProperSpaceMatrix.eqv.aevalEqU hF
  have ptsImage : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → ResidueGeometry.IsFixedByStabilizer F (M F) := fun F hF => powBoundInProof_57.eqv.aevalEqU hF
  have submoduleZMod_2 : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → ResidueGeometry.IsFixedByStabilizer F (K • entropyFiltration W F) :=
    fun F hF => hLamEqLamSubmodule.eqv.aevalEqU hF
  have hEvalDistinctEqPull : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → ResidueGeometry.IsPolarToInvariants (P F) := fun F hF => instProperSpaceMatrix.isCentered F hF
  have iM : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → ResidueGeometry.IsPolarToInvariants (M F) := fun F hF => powBoundInProof_57.isCentered F hF
  have fractionRingMvPolynomial_13 : ∀ F : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal F → ResidueGeometry.IsPolarToInvariants (K • entropyFiltration W F) :=
    fun F hF => hLamEqLamSubmodule.isCentered F hF
  have frameIsForm : ResidueGeometry.IsFixedByStabilizer T (h T) := hh.aevalEqU hT
  have hSubmoduleMatrixIdentity_109 : ResidueGeometry.IsFixedByStabilizer T₀ (h T₀) := hh.aevalEqU hT₀
  have hA : N ^ 2 + ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (b α) (a α) - e ≤
      conePairing ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) := by
    have hSubmoduleMatrixEqMono_16 : ResidueGeometry.IsFixedByStabilizer (pairVariables B₀ T₀) (P B₀) := (mvPolynomialPowerSeries B₀ hB₀).mono (arrGt (pairVariables B₀ T₀) Prod.fst)
    have hSubmoduleMatrixEqMono_15 : ResidueGeometry.IsFixedByStabilizer (pairVariables B₀ T₀) (P T₀) := (mvPolynomialPowerSeries T₀ hT₀).mono (arrGt (pairVariables B₀ T₀) Prod.snd)
    have hSubmoduleMatrixEqMono_14 : ResidueGeometry.IsFixedByStabilizer (pairVariables B₀ T₀) (h T₀) := hSubmoduleMatrixIdentity_109.mono (arrGt (pairVariables B₀ T₀) Prod.snd)
    have e1 : conePairing ((P B₀ ⊞₂ h T₀) ⊞₂ M R) (P B₀ ⊞₂ P T₀) = conePairing (P B₀ ⊞₂ h T₀) (P B₀ ⊞₂ P T₀) := by
      rw [RadialMetricAction.boxMidIdentityEq (P B₀ ⊞₂ h T₀) (M R)]
      exact LevelLift.matrixIdentity_27 hIndepIffIdentity_41 (iM R hR) (ptsImage R hR) (ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixEqMono_16 hSubmoduleMatrixEqMono_14)
        (ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixEqMono_16 hSubmoduleMatrixEqMono_15)
    have e2 : conePairing (P B₀) (h T₀) = 0 := by
      have := LevelLift.matrixIdentity_27 hIndepIffIdentity_37 (hEvalDistinctEqPull B₀ hB₀) (mvPolynomialPowerSeries B₀ hB₀) (hLocIdentity_12 T₀) hSubmoduleMatrixIdentity_109
      rwa [RadialMetricAction.boxEqTop (P B₀), RadialMetricAction.matrixEqZero_2] at this
    have e3Impl : conePairing (P B₀ ⊞₂ h T₀) (P B₀) = N ^ 2 := by
      rw [RadialMetricAction.matrixIdentity, RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity_31, e2, mvPolynomialEqNorm B₀ hB₀, add_zero]
    have e4 : conePairing (P B₀ ⊞₂ h T₀) (P T₀) = conePairing (h T₀) (P T₀) :=
      LevelLift.matrixIdentity_27 hIndepIffIdentity_37 (hEvalDistinctEqPull B₀ hB₀) (mvPolynomialPowerSeries B₀ hB₀) hSubmoduleMatrixIdentity_109 (mvPolynomialPowerSeries T₀ hT₀)
    have e5 := he T₀ hT₀
    have e6 : conePairing (M T₀) (P T₀) = ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (b α) (a α) := ZeroFreeHalfPlane.Cone.matrixEqSum S hb ha hT₀
    have e7Impl := RadialMetricAction.matrixBound (P B₀ ⊞₂ h T₀) (P B₀) (P T₀)
    linarith
  have lamInProof_85 : dist ((P B₀ ⊞₂ h T₀) ⊞₂ M R) ((P B ⊞₂ h T) ⊞₂ M R) ≤ δ := by
    have eB : (fun ω => B₀ ω + R ω) = B :=
      funext fun ω => show B ω - R ω + R ω = B ω from sub_add_cancel _ _
    have eT : (fun ω => T ω + R ω) = T₀ :=
      funext fun ω => show T ω + R ω = R ω + T ω from add_comm _ _
    have hle : P B ⊞₂ M R = P B₀ ⊞₂ M R := by rw [← eB]; exact hPowBound_76 B₀ R hAbelIdentity_2
    have algebraMapInProof_147 : dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) ≤ δ := by rw [← eT]; exact coneInProof_47 T R hAbelIdentity_8
    have r1 : (P B₀ ⊞₂ h T₀) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T₀) := by
      rw [coeffIffRange hIndepIffIdentity_21 (hEvalDistinctEqPull B₀ hB₀) (iM R hR) (ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.topEqv instProperSpaceMatrix powBoundInProof_57 hAbelIdentity_2)
        ((mvPolynomialPowerSeries B₀ hB₀).mono (arrGt (pairVariables B₀ R) Prod.fst)) ((ptsImage R hR).mono (arrGt (pairVariables B₀ R) Prod.snd)) hSubmoduleMatrixIdentity_109, ← hle]
      exact hSubmoduleIndep hIndepIffIdentity_33 (hEvalDistinctEqPull B hB) (mvPolynomialPowerSeries B hB) ((ptsImage R hR).mono (arrGt (pairVariables R T₀) Prod.fst))
        (hSubmoduleMatrixIdentity_109.mono (arrGt (pairVariables R T₀) Prod.snd))
    have r2 : (P B ⊞₂ h T) ⊞₂ M R = P B ⊞₂ (M R ⊞₂ h T) := by
      rw [coeffIffRange hIndepIffIdentity_42 (hEvalDistinctEqPull B hB) (iM R hR) (ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.topEqv instProperSpaceMatrix powBoundInProof_57 (indepIff.mp hCone_15).1)
        ((mvPolynomialPowerSeries B hB).mono (arrGt (pairVariables B R) Prod.fst)) ((ptsImage R hR).mono (arrGt (pairVariables B R) Prod.snd)) frameIsForm]
      exact hSubmoduleIndep hIndepIffIdentity_32 (hEvalDistinctEqPull B hB) (mvPolynomialPowerSeries B hB) ((ptsImage R hR).mono (arrGt (pairVariables R T) Prod.fst))
        (frameIsForm.mono (arrGt (pairVariables R T) Prod.snd))
    rw [r1, r2]
    calc dist (P B ⊞₂ (M R ⊞₂ h T₀)) (P B ⊞₂ (M R ⊞₂ h T))
        ≤ dist (P B) (P B) + dist (M R ⊞₂ h T₀) (M R ⊞₂ h T) := RadialMetricAction.distBound _ _ _ _
      _ = dist (h T₀ ⊞₂ M R) (h T ⊞₂ M R) := by
          rw [dist_self, zero_add, RadialMetricAction.boxMidIdentityEq (M R) (h T₀), RadialMetricAction.boxMidIdentityEq (M R) (h T)]
      _ ≤ δ := algebraMapInProof_147
  have hFlatEqBy : P B₀ ⊞₂ P T₀ = P T₀ ⊞₂ P B' := by
    have hPowIdentity_357 : (fun ω => B₀ ω + T₀ ω) = B' :=
      funext fun ω => show B ω - R ω + (R ω + T ω) = B ω + T ω by abel
    rw [RadialMetricAction.boxMidIdentityEq (P T₀) (P B'), ← hPowIdentity_357]
    exact (logHeightInProof_11 B₀ T₀ hAbelIdentity_11).symm
  have dualInProof_77 : (P T₀ ⊞₂ P B') ⊞₂ K • entropyFiltration W (pairVariables B T) = (P R ⊞₂ P B') ⊞₂ K • entropyFiltration W (pairVariables B T) := by
    have hkerImpl : Setoid.ker (pairVariables B T) = Setoid.ker (pairVariables T B') := by
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def]
      constructor
      · intro h1
        have h2 : B ω = B ω' ∧ T ω = T ω' := Prod.mk.inj h1
        show (T ω, B ω + T ω) = (T ω', B ω' + T ω')
        rw [h2.1, h2.2]
      · intro h1
        have h2 : T ω = T ω' ∧ B ω + T ω = B ω' + T ω' := Prod.mk.inj h1
        have h3 := h2.2
        rw [← h2.1] at h3
        show (B ω, T ω) = (B ω', T ω')
        rw [add_right_cancel h3, h2.1]
    have hF : entropyFiltration W (pairVariables B T) = entropyFiltration W (pairVariables T B') := by unfold entropyFiltration; rw [hkerImpl]
    have logHeightInProof_10 : entropyFiltration W (pairVariables T B') = entropyFiltration W T ⊞₂ entropyFiltration W B' := (entropyFiltration_pair_and_orthogonal_of_indep hIndepEqIndepIff_9).1
    have conjInProof_25 : ResidueGeometry.IsFixedByStabilizer (pairVariables T R) (K • entropyFiltration W T) := (submoduleZMod_2 T hT).mono (arrGt (pairVariables T R) Prod.fst)
    have n1 := distIdentity_2 hIndepIffIdentity_23 (hEvalDistinctEqPull T₀ hT₀) (fractionRingMvPolynomial_13 T hT) (ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.topEqv instProperSpaceMatrix hLamEqLamSubmodule hAbelIdentity)
      ((mvPolynomialPowerSeries T₀ hT₀).mono (arrGt (pairVariables T R) fun q => q.2 + q.1)) conjInProof_25 (mvPolynomialPowerSeries B' hB') (submoduleZMod_2 B' hB')
    have n2Impl := distIdentity_2 hIndepIffIdentity_23 (hEvalDistinctEqPull R hR) (fractionRingMvPolynomial_13 T hT) (ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.topEqv instProperSpaceMatrix hLamEqLamSubmodule hAbelIdentity_9)
      ((mvPolynomialPowerSeries R hR).mono (arrGt (pairVariables T R) Prod.snd)) conjInProof_25 (mvPolynomialPowerSeries B' hB') (submoduleZMod_2 B' hB')
    have hsh : P T₀ ⊞₂ K • entropyFiltration W T = P R ⊞₂ K • entropyFiltration W T := addIdentity_10 instProperSpaceMatrix.eqv overInProof_24 hR hIndepEqIndepIff_17 id
    rw [hF, logHeightInProof_10, RadialMetricAction.boxIdentity, n1.2.2, n2Impl.2.2, hsh]
  obtain ⟨evalFinrankIdentity, topInProof_63, onePointInfty_2⟩ := IsUniformLocal.rangeIdentity hAbelIdentity_15 hIndepIffIdentity_20
  have hExpLeMul_4 : Loc (pairVariables B T) := hAbelIdentity_15.1
  have hMulLeMulIdentity := addBound_48 topInProof_63 hExpLeMul_4
    (addBound_48 topInProof_63 hExpLeMul_4 (topSubring topInProof_63 ((mvPolynomialPowerSeries B hB).mono (arrGt (pairVariables B T) Prod.fst)))
      (topSubring topInProof_63 (frameIsForm.mono (arrGt (pairVariables B T) Prod.snd))))
    (topLam topInProof_63 ((ptsImage R hR).existsMvPolynomialAeval onePointInfty_2))
  have hAddBoundIdentity := addBound_48 topInProof_63 hExpLeMul_4 (topLam topInProof_63 ((mvPolynomialPowerSeries R hR).existsMvPolynomialAeval onePointInfty_2))
    (topSubring topInProof_63 ((mvPolynomialPowerSeries B' hB').mono (arrGt (pairVariables B T) fun q => q.1 + q.2)))
  have spanCondition_9 := matrixIdentity_502 topInProof_63 hExpLeMul_4 hMulLeMulIdentity hAddBoundIdentity K
  have hβ : conePairing ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') ≤ conePairing ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') := by
    have i1Impl := RadialMetricAction.matrixBound ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') (K • entropyFiltration W (pairVariables B T))
    rw [dualInProof_77, spanCondition_9, RadialMetricAction.matrixIdentity_2] at i1Impl
    linarith
  have hRootInProof_3 : conePairing ((P B ⊞₂ h T) ⊞₂ M R) (P R ⊞₂ P B') =
      conePairing (P B ⊞₂ h T) (P B') + ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (b α) (a α) := by
    have hMatrixConditionEqBy_8 : ResidueGeometry.IsPolarToInvariants (M R ⊞₂ P R) := by
      have := (ZeroFreeHalfPlane.Cone.spanIdentityEqv S hba).isCentered R hR
      rwa [ZeroFreeHalfPlane.Cone.addIdentity_18 S hb ha hR] at this
    have toNNRealSubmodule := distIdentity_2 hIndepIffIdentity_43 (iM R hR) (hEvalDistinctEqPull R hR) hMatrixConditionEqBy_8 (ptsImage R hR) (mvPolynomialPowerSeries R hR)
      (ShareDistSmulTheory.submoduleMatrixGt ((mvPolynomialPowerSeries B hB).mono (arrGt (pairVariables B T) Prod.fst)) (frameIsForm.mono (arrGt (pairVariables B T) Prod.snd)))
      ((mvPolynomialPowerSeries B' hB').mono (arrGt (pairVariables B T) fun q => q.1 + q.2))
    have e6 : conePairing (M R) (P R) = ∑ α, ZeroFreeHalfPlane.Cone.cardEqT p n (b α) (a α) := ZeroFreeHalfPlane.Cone.matrixEqSum S hb ha hR
    rw [RadialMetricAction.boxMidIdentityEq (P B ⊞₂ h T) (M R), toNNRealSubmodule.2.1, e6]
    ring
  have z1Impl : conePairing (P B) (h T) = 0 := by
    have := LevelLift.matrixIdentity_27 hIndepEqIndepIff_14 (hEvalDistinctEqPull B hB) (mvPolynomialPowerSeries B hB) (hLocIdentity_12 T) frameIsForm
    rwa [RadialMetricAction.boxEqTop (P B), RadialMetricAction.matrixEqZero_2] at this
  have z2Impl : conePairing (P B') (h T) = 0 := by
    have := LevelLift.matrixIdentity_27 hIndepEqIndepIff_9.symm (hEvalDistinctEqPull B' hB') (mvPolynomialPowerSeries B' hB') (hLocIdentity_12 T) frameIsForm
    rwa [RadialMetricAction.boxEqTop (P B'), RadialMetricAction.matrixEqZero_2] at this
  have hLogHeightIdentity_2 : conePairing (P B ⊞₂ h T) (h T) = radius (h T) ^ 2 := by
    rw [LevelLift.matrixIdentity_27 hIndepEqIndepIff_14 (hEvalDistinctEqPull B hB) (mvPolynomialPowerSeries B hB) frameIsForm frameIsForm, RadialMetricAction.matrixEqPow]
  have oneLeMulOfOneLeOfOneLe : radius (P B ⊞₂ h T) ^ 2 = N ^ 2 + radius (h T) ^ 2 := by
    rw [RadialMetricAction.powEqMatrix, z1Impl, mvPolynomialEqNorm B hB]; ring
  have hPowIdentity_181 : radius (P B' ⊞₂ h T) ^ 2 = N ^ 2 + radius (h T) ^ 2 := by
    rw [RadialMetricAction.powEqMatrix, z2Impl, mvPolynomialEqNorm B' hB']; ring
  have hS0 : radius (P B₀ ⊞₂ P T₀) ≤ 2 * N := by
    have h0 := RadialMetricAction.distBound (P B₀) (P T₀) 0 0
    rw [RadialMetricAction.boxEqTop (0 : W.M.F)] at h0
    have e1 : dist (P B₀) 0 = N := mvPolynomialEqNorm B₀ hB₀
    have e2 : dist (P T₀) 0 = N := mvPolynomialEqNorm T₀ hT₀
    have e3Impl : radius (P B₀ ⊞₂ P T₀) = dist (P B₀ ⊞₂ P T₀) 0 := rfl
    linarith
  have hCS : conePairing (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R) - conePairing (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) ≤
      2 * N * δ :=
    (RadialMetricAction.matrixLeDist _ _ _).trans (mul_le_mul hS0 lamInProof_85 dist_nonneg (by linarith))
  have c1 := RadialMetricAction.matrixIdentity (P B₀ ⊞₂ P T₀) ((P B₀ ⊞₂ h T₀) ⊞₂ M R)
  have c2 : conePairing (P B₀ ⊞₂ P T₀) ((P B ⊞₂ h T) ⊞₂ M R) = conePairing ((P B ⊞₂ h T) ⊞₂ M R) (P T₀ ⊞₂ P B') := by
    rw [RadialMetricAction.matrixIdentity, hFlatEqBy]
  have ecInProof_3 := RadialMetricAction.matrixBound (P B ⊞₂ h T) (P B') (h T)
  have hd : dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2 ≤ 2 * e + 4 * δ * N := by
    rw [RadialMetricAction.integrableOnEqIoi, oneLeMulOfOneLeOfOneLe, hPowIdentity_181, RadialMetricAction.matrixIdentity]
    linarith
  refine hEHi instProperSpaceMatrix.eqv frameIsForm hB hIndepEqIndepIff_14 ?_
  show dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ≤ √(2 * e + 4 * δ * N)
  calc dist (P B' ⊞₂ h T) (P B ⊞₂ h T) = √(dist (P B' ⊞₂ h T) (P B ⊞₂ h T) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(2 * e + 4 * δ * N) := Real.sqrt_le_sqrt hd

end ArtinLSeries.IsSaturatedImpl
