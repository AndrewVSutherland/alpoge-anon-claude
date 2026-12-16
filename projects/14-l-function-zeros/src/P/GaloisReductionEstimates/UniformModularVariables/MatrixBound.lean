module

public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition
import P.GaloisReductionEstimates.UniformModularVariables.DistIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ConeEqv2
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl.DepSurjSurjectiveDepData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

private theorem powEqMatrix_13 (x : X) : radius x ^ 2 = conePairing x x := by
  unfold conePairing; rw [dist_self]; ring

private theorem matrixIdentity_462 (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm]; ring

private theorem distBound_295 (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := distBound u w v w; rw [dist_self] at this; linarith

private theorem distBound_285 (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := distBound w u w v; rw [dist_self] at this; linarith

private theorem powIdentity_933 (a : ℝ≥0) (x : X) : radius (a • x) ^ 2 = (a : ℝ) ^ 2 * radius x ^ 2 := by
  rw [powEqMatrix_13, powEqMatrix_13, matrixIdentity_9]; ring

private theorem mulBoundInProof_377 (a : ℝ≥0) (x : X) : radius (a • x) ≤ a * radius x := by
  have h := powIdentity_933 a x
  have h1 := valueNonneg (a • x)
  have h2 : 0 ≤ (a : ℝ) * radius x := mul_nonneg a.2 (valueNonneg x)
  nlinarith [sq_nonneg (radius (a • x) - a * radius x), sq_nonneg (radius (a • x) + a * radius x)]

private theorem distLeAdd_58 (x y : X) : dist x y ≤ radius x + radius y := by
  unfold radius; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section DerivationParCondition
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ : Type}

private theorem matrixIdentity_1130 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} {α β : W.M.F} (hα : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) α)
    (hβ : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) β) (hαβ : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) (α ⊞₂ β)) :
    conePairing (α ⊞₂ β) (entropyFiltration W Z) = conePairing α (entropyFiltration W Z) + conePairing β (entropyFiltration W Z) := by
  have h1 := matrixBound (entropyFiltration W Z) α β
  have h2 := matrixBound (B.existsCharZeroIsAlgClosed W) α β
  unfold RadialMetricAction.IdealIndRenameBindData at hα hβ hαβ
  rw [matrixIdentity_462 (entropyFiltration W Z) α, matrixIdentity_462 (entropyFiltration W Z) β, matrixIdentity_462 (entropyFiltration W Z) (α ⊞₂ β)] at h1
  rw [matrixIdentity_462 (B.existsCharZeroIsAlgClosed W) α, matrixIdentity_462 (B.existsCharZeroIsAlgClosed W) β, matrixIdentity_462 (B.existsCharZeroIsAlgClosed W) (α ⊞₂ β)] at h2
  linarith

private theorem submoduleMatrix_7 {Z : MixedSampleSpace → Γ} {y : W.M.F} (hy : IsFixedByStabilizer Z y) (t : ℝ≥0) : IsFixedByStabilizer Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem isSaturatedTopSubringEq {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (hB : B.Is Z) (hZImpl : Loc Z) {α β : W.M.F}
    (hα : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) α) (hβ : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • entropyFiltration W Z = α ⊞₂ (β ⊞₂ t • entropyFiltration W Z) := by
  set F := entropyFiltration W Z
  have hF : RadialMetricAction.IdealIndRenameBindData F (B.existsCharZeroIsAlgClosed W) F := IsSaturatedImpl.topSubring hB (submoduleMatrix_3 hZImpl)
  have hαβ := IsSaturatedImpl.addBound_48 hB hZImpl hα hβ
  have hBGtIdentity : RadialMetricAction.IdealIndRenameBindData F (B.existsCharZeroIsAlgClosed W) (β ⊞₂ t • F) := IsSaturatedImpl.addBound_48 hB hZImpl hβ (IsSaturatedImpl.topSubring hB (submoduleMatrix_7 (submoduleMatrix_3 hZImpl) t))
  have e1 := matrixIdentity_1130 hα hβ hαβ
  have idealInProof_5 : radius ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = radius α ^ 2 + radius β ^ 2 + 2 * conePairing α β + (t : ℝ) ^ 2 * radius F ^ 2 +
      2 * t * (conePairing α F + conePairing β F) := by
    rw [powEqMatrix, powEqMatrix, powIdentity_933, matrixIdentity_2, e1]; ring
  have nR : radius (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = radius α ^ 2 + radius β ^ 2 + 2 * conePairing α β + (t : ℝ) ^ 2 * radius F ^ 2 +
      2 * t * (conePairing α F + conePairing β F) := by
    rw [powEqMatrix, powEqMatrix, powIdentity_933, matrixIdentity_2, IsSaturatedImpl.matrixIdentity_502 hB hZImpl hα hβ t]; ring
  have p1 : conePairing ((α ⊞₂ β) ⊞₂ t • F) α = radius α ^ 2 + conePairing α β + t * conePairing α F := by
    rw [matrixIdentity_462, IsSaturatedImpl.matrixIdentity_502 hB hZImpl hα hαβ t, ZeroSmulMetricSpaceTheory.matrixIdentity_31]
  have p2 : conePairing ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      radius β ^ 2 + conePairing α β + t * (conePairing α F + conePairing β F) + t * (conePairing β F + t * radius F ^ 2) := by
    have a4Impl : conePairing (α ⊞₂ β) β = radius β ^ 2 + conePairing α β := by
      rw [matrixIdentity_462, boxMidIdentityEq, ZeroSmulMetricSpaceTheory.matrixIdentity_31, matrixIdentity_462 β α]
    rw [matrixIdentity_462, IsSaturatedImpl.matrixIdentity_502 hB hZImpl hBGtIdentity hαβ t, matrixIdentity_462 (β ⊞₂ t • F) (α ⊞₂ β), IsSaturatedImpl.matrixIdentity_502 hB hZImpl hαβ hβ t,
      a4Impl, e1, matrixIdentity_462 (β ⊞₂ t • F) F, IsSaturatedImpl.matrixIdentity_502 hB hZImpl hF hβ t, matrixIdentity_462 F β, ← powEqMatrix_13 F]
  exact ZeroSmulMetricSpaceTheory.wIdentity_19 (le_of_eq (by rw [idealInProof_5, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end DerivationParCondition

section Vars

private theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : IsUniformLocal fun ω => f (E ω) :=
  ExportDependsOnTheory.submoduleIndep h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem distSmulHgEq (g : mixedRenamingGroup) (x : W.M.F) : radius (g • x) = radius x := by
  unfold radius
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [valueEqZero_4]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem matrixBound_208 (hW : ZeroFreeHalfPlane.IooCondition) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (b α))
    {K : ℝ≥0} (hValueEqZero_18 : ∀ α i, ∀ μ ∈ windowRange p, b α i μ ≤ K) {h : (MixedSampleSpace → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : DistSubmoduleCondition δ (ZeroFreeHalfPlane.Cone.lNeCard S n b) h) (hl₂ : DistSubmoduleCondition δ h fun E => K • entropyFiltration W E)
    (h₀ : ∀ E : MixedSampleSpace → σ → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (h E)) ≤ δ)
    {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    radius (h E) ^ 2 - conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n b E) (h E) ≤
      K * (conePairing (h E) (entropyFiltration W E) - conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n b E) (entropyFiltration W E)) +
        9 * δ * (K * radius (entropyFiltration W E) + radius (h E) + radius (ZeroFreeHalfPlane.Cone.lNeCard S n b E) + δ) := by
  set q := ZeroFreeHalfPlane.Cone.lNeCard S n b
  have hq : IsCenteredEquivariant q := ZeroFreeHalfPlane.Cone.spanIdentityEqv S hb
  obtain ⟨Z, -, -, hZImpl, -⟩ := finsuppIdentity ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => -A ω with starProjectionInProof_2
  have modInProof : IsUniformLocal (pairVariables A X) := hZImpl
  have eqvInProof_52 : IsUniformLocal (pairVariables X A) :=
    addMonoidHomMkGt modInProof (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have logInProof_160 : IsUniformLocal (pairVariables L X) :=
    addMonoidHomMkGt modInProof (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have hVars_2 : IsUniformLocal (pairVariables A' L) :=
    addMonoidHomMkGt modInProof (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have hCoeffMemL : IsUniformLocal (pairVariables A L) :=
    addMonoidHomMkGt modInProof (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have powMemMem : IsUniformLocal A := (indepIff.mp modInProof).1
  have eqvInProof_51 : IsUniformLocal X := (indepIff.mp modInProof).2.1
  have affineInProof : IsUniformLocal L := (indepIff.mp logInProof_160).1
  have hNegNeZeroIdentity : IsUniformLocal A' := (indepIff.mp hVars_2).1
  have hIndepEqIndepIff_13 : Indep L X := (indepIff.mp logInProof_160).2.2
  have hIndepEqIndepIff_11 : Indep L A' := (indepIff.mp hVars_2).2.2.symm
  have hIndepEqIndepIff_8 : Indep A L := (indepIff.mp hCoeffMemL).2.2
  have hVars : IsDeterminedBy A' A := fun ω ω' e => by simp only [starProjectionInProof_2, e]
  have hVars_3 : IsDeterminedBy A A' := fun ω ω' e => by simpa [starProjectionInProof_2] using e
  have analyticAtInProof_74 : entropyFiltration W A = entropyFiltration W A' := leAntisymmSetoidBoundEq hVars_3 hVars
  have hSubmoduleMatrixEqEqv_10 : IsFixedByStabilizer L (q L) := hq.eqv.aevalEqU affineInProof
  have hMatrixConditionEqTop_9 : IsPolarToInvariants (q L) := hq.isCentered L affineInProof
  have hSubmoduleMatrixIdentity_48 : IsFixedByStabilizer L (h L) := hh.aevalEqU affineInProof
  have hSubmoduleMatrixEqHclosure : IsFixedByStabilizer X (h X) := hh.aevalEqU eqvInProof_51
  have hSubmoduleMatrixIdentity_106 : IsFixedByStabilizer A' (h A') := hh.aevalEqU hNegNeZeroIdentity
  have hSubmoduleMatrixIdentity_55 : IsFixedByStabilizer A' (K • entropyFiltration W A) := submoduleMatrix_7 (analyticAtInProof_74 ▸ submoduleMatrix_3 hNegNeZeroIdentity.1) K
  obtain ⟨gAImpl, hgA⟩ := LevelLift.algebraicNumbersEqConj hE powMemMem
  obtain ⟨continuousLinearMapProj_3, hGLeSize⟩ := LevelLift.algebraicNumbersEqConj hE affineInProof
  obtain ⟨hSubEqPolynomial, hExpEqCeilLtAddOne_3⟩ := LevelLift.algebraicNumbersEqConj hE hNegNeZeroIdentity
  have subIffIdeal : ∀ (g : mixedRenamingGroup) (E' : MixedSampleSpace → σ → ZMod (p ^ n)), moveVar g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have evalElim : ∀ (g : mixedRenamingGroup) (E' : MixedSampleSpace → σ → ZMod (p ^ n)), moveVar g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have zMod_25 : ∀ (g : mixedRenamingGroup) (E' : MixedSampleSpace → σ → ZMod (p ^ n)), moveVar g E = E' → entropyFiltration W E' = g • entropyFiltration W E :=
    fun g E' e => by rw [← e]; exact (locIdentity g hE.1).symm
  set Dd := dist (q E) (K • entropyFiltration W E) with hDd
  have hD : dist (q A) (K • entropyFiltration W A) = Dd := by
    rw [subIffIdeal gAImpl A hgA, zMod_25 gAImpl A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, hRangeIdentity_70⟩ := IsUniformLocal.rangeIdentity affineInProof hIndepEqIndepIff_13
  obtain ⟨B₂, hB₂, hRangeIdentity_66⟩ := IsUniformLocal.rangeIdentity affineInProof hIndepEqIndepIff_11
  obtain ⟨B₃, hEncardLePow, hRangeIdentity_72⟩ := IsUniformLocal.rangeIdentity powMemMem hIndepEqIndepIff_8
  have hIsSaturatedIdentity_5 := IsSaturatedImpl.topSubring hB₁ hSubmoduleMatrixEqEqv_10
  have hIsSaturatedIdentity_4 := IsSaturatedImpl.topLam hB₁ (IsFixedByStabilizer.existsMvPolynomialAeval hSubmoduleMatrixEqHclosure hRangeIdentity_70)
  have hIsSaturatedIdentity_9 := IsSaturatedImpl.topSubring hB₂ hSubmoduleMatrixEqEqv_10
  have hNatDegreeEqComputeDegree_2 := IsSaturatedImpl.topLam hB₂ (IsFixedByStabilizer.existsMvPolynomialAeval hSubmoduleMatrixIdentity_106 hRangeIdentity_66)
  have hIsSaturatedIdentity_7 := IsSaturatedImpl.topSubring hB₂ hSubmoduleMatrixIdentity_48
  have hIsSaturatedIdentity_10 := IsSaturatedImpl.topLam hB₂ (IsFixedByStabilizer.existsMvPolynomialAeval hSubmoduleMatrixIdentity_55 hRangeIdentity_66)
  have hIsSaturatedIdentity_2 := IsSaturatedImpl.addBound_48 hB₂ affineInProof.1 hIsSaturatedIdentity_9 hNatDegreeEqComputeDegree_2
  have hIsSaturatedIdentity_6 := IsSaturatedImpl.addBound_48 hB₂ affineInProof.1 hIsSaturatedIdentity_7 hIsSaturatedIdentity_10
  have hIsSaturatedIdentity_3 := IsSaturatedImpl.topLam hEncardLePow (IsFixedByStabilizer.existsMvPolynomialAeval hSubmoduleMatrixEqEqv_10 hRangeIdentity_72)
  have hIsSaturatedIdentity_11 := IsSaturatedImpl.topSubring hEncardLePow (hSubmoduleMatrixIdentity_106.mono hVars)
  have hIsSaturatedIdentity_8 := IsSaturatedImpl.topLam hEncardLePow (IsFixedByStabilizer.existsMvPolynomialAeval hSubmoduleMatrixIdentity_48 hRangeIdentity_72)
  have hIsSaturatedIdentity_13 := IsSaturatedImpl.addBound_48 hEncardLePow powMemMem.1 hIsSaturatedIdentity_3 hIsSaturatedIdentity_11
  have a1 : (q L ⊞₂ h X) ⊞₂ K • entropyFiltration W L = q L ⊞₂ (h X ⊞₂ K • entropyFiltration W L) := isSaturatedTopSubringEq hB₁ affineInProof.1 hIsSaturatedIdentity_5 hIsSaturatedIdentity_4 K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • entropyFiltration W L = q L ⊞₂ (h A' ⊞₂ K • entropyFiltration W L) := isSaturatedTopSubringEq hB₂ affineInProof.1 hIsSaturatedIdentity_9 hNatDegreeEqComputeDegree_2 K
  have t1 : dist (h A' ⊞₂ K • entropyFiltration W L) (h X ⊞₂ K • entropyFiltration W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L hVars_2
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X modInProof
  have univPiFinset : dist (h X ⊞₂ K • entropyFiltration W A) (h L ⊞₂ K • entropyFiltration W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A eqvInProof_52
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • entropyFiltration W A with hx'
  have hxx' : dist x x' ≤ Dd + 3 * δ := by
    rw [← IsSaturatedImpl.distIdentity_124 hB₂ affineInProof.1 hIsSaturatedIdentity_2 hIsSaturatedIdentity_6 K]
    have s1 : dist (x ⊞₂ K • entropyFiltration W L) ((q L ⊞₂ h X) ⊞₂ K • entropyFiltration W L) ≤ δ := by
      rw [hx, a2, a1]; exact (distBound_285 _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • entropyFiltration W L) ((q A ⊞₂ h X) ⊞₂ K • entropyFiltration W L) ≤ δ :=
      (distBound_295 _ _ _).trans t2
    have s3Impl : dist ((q A ⊞₂ h X) ⊞₂ K • entropyFiltration W L) ((K • entropyFiltration W A ⊞₂ h X) ⊞₂ K • entropyFiltration W L) ≤ Dd :=
      (distBound_295 _ _ _).trans ((distBound_295 _ _ _).trans hD.le)
    have s4Impl : dist ((K • entropyFiltration W A ⊞₂ h X) ⊞₂ K • entropyFiltration W L) (x' ⊞₂ K • entropyFiltration W L) ≤ δ := by
      rw [boxMidIdentityEq (K • entropyFiltration W A) (h X)]; exact (distBound_295 _ _ _).trans univPiFinset
    linarith [dist_triangle4 (x ⊞₂ K • entropyFiltration W L) ((q L ⊞₂ h X) ⊞₂ K • entropyFiltration W L)
      ((q A ⊞₂ h X) ⊞₂ K • entropyFiltration W L) ((K • entropyFiltration W A ⊞₂ h X) ⊞₂ K • entropyFiltration W L),
      dist_triangle (x ⊞₂ K • entropyFiltration W L) ((K • entropyFiltration W A ⊞₂ h X) ⊞₂ K • entropyFiltration W L) (x' ⊞₂ K • entropyFiltration W L)]
  have casesZero : radius x ^ 2 = radius (q E) ^ 2 + radius (h E) ^ 2 := by
    have := (IndepIsDenseTheory.distIdentity_51 hIndepEqIndepIff_11 hMatrixConditionEqTop_9 hSubmoduleMatrixEqEqv_10 hSubmoduleMatrixIdentity_106 hSubmoduleMatrixIdentity_106 1 1).1
    rw [one_smul] at this
    rw [powEqMatrix_13, this, ← powEqMatrix_13 (h A'), subIffIdeal continuousLinearMapProj_3 L hGLeSize, evalElim hSubEqPolynomial A' hExpEqCeilLtAddOne_3, distSmulHgEq, distSmulHgEq]; push_cast; ring
  have hPowIdentity_28 : radius x' ^ 2 = radius (h E) ^ 2 + (K : ℝ) ^ 2 * radius (entropyFiltration W E) ^ 2 := by
    have z : conePairing (h L) (entropyFiltration W A) = 0 := (matrixIdentity_19 hIndepEqIndepIff_8.symm hSubmoduleMatrixIdentity_48).2
    rw [hx', powEqMatrix, powIdentity_933, matrixIdentity_2, z, evalElim continuousLinearMapProj_3 L hGLeSize, zMod_25 gAImpl A hgA, distSmulHgEq, distSmulHgEq]; ring
  have valuationBound : conePairing x (entropyFiltration W A) = conePairing (h E) (entropyFiltration W E) := by
    rw [hx, IndepIsDenseTheory.matrixIdentity_51 hIndepEqIndepIff_11 hMatrixConditionEqTop_9 hSubmoduleMatrixEqEqv_10 hSubmoduleMatrixIdentity_106 (analyticAtInProof_74 ▸ submoduleMatrix_3 hNegNeZeroIdentity.1), evalElim hSubEqPolynomial A' hExpEqCeilLtAddOne_3, analyticAtInProof_74,
      zMod_25 hSubEqPolynomial A' hExpEqCeilLtAddOne_3, matrixIdentity_11]
  have hMatrixIdentity_183 : conePairing x x' = conePairing x (h L) + K * conePairing (h E) (entropyFiltration W E) := by
    rw [hx', IsSaturatedImpl.matrixIdentity_502 hEncardLePow powMemMem.1 hIsSaturatedIdentity_13 hIsSaturatedIdentity_8 K, valuationBound]
  have pr : conePairing x (h L) ≤ conePairing (projFixedByStabilizer L x) (h L) :=
    (projIdentity (submoduleMatrixIsClosed (X := W.M.F) L).1 (submoduleMatrixIsClosed L).2 x).2.2.1 (h L) hSubmoduleMatrixIdentity_48
  have existsPrimeIcc : projFixedByStabilizer L x = q L ⊞₂ polynomialIff (h A') := by
    rw [projMonoEq (Z' := pairVariables L (fun _ : MixedSampleSpace => ())) (ExportDependsOnTheory.submoduleInjective L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, distBoundUIdentityEq hIndepEqIndepIff_11 (fun _ _ _ => rfl) hMatrixConditionEqTop_9 hSubmoduleMatrixEqEqv_10 hSubmoduleMatrixIdentity_106, polynomialIffIdentity_2]
  have hp0 : radius (polynomialIff (h A')) ≤ δ := h₀ A' hNegNeZeroIdentity
  have hMatrixEqBy_36 : conePairing x (h L) ≤ conePairing (q E) (h E) + δ * radius (h E) := by
    have s := matrixLeDist (h L) (q L ⊞₂ polynomialIff (h A')) (q L)
    rw [dist_comm, distIdentity_4] at s
    rw [existsPrimeIcc] at pr
    have e1 : conePairing (q L) (h L) = conePairing (q E) (h E) := by
      rw [subIffIdeal continuousLinearMapProj_3 L hGLeSize, evalElim continuousLinearMapProj_3 L hGLeSize, matrixIdentity_11]
    have e2 : radius (h L) = radius (h E) := by rw [evalElim continuousLinearMapProj_3 L hGLeSize, distSmulHgEq]
    rw [matrixIdentity_462 (h L), matrixIdentity_462 (h L), e1, e2] at s
    nlinarith [valueNonneg (h E)]
  have hD2Impl : Dd ^ 2 = radius (q E) ^ 2 + (K : ℝ) ^ 2 * radius (entropyFiltration W E) ^ 2 - 2 * (K * conePairing (q E) (entropyFiltration W E)) := by
    rw [hDd, integrableOnEqIoi, powIdentity_933, matrixIdentity_2]
  have hDle : Dd ≤ radius (q E) + K * radius (entropyFiltration W E) :=
    (distLeAdd_58 _ _).trans (by linarith [mulBoundInProof_377 K (entropyFiltration W E)])
  have hD0 : 0 ≤ Dd := dist_nonneg
  have hdd : dist x x' ^ 2 = radius x ^ 2 + radius x' ^ 2 - 2 * conePairing x x' := integrableOnEqIoi x x'
  have hsq : dist x x' ^ 2 ≤ (Dd + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := valueNonneg (q E)
  have h2 := valueNonneg (h E)
  have h3 := valueNonneg (entropyFiltration W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have hNormLeD : δ * Dd ≤ δ * (radius (q E) + K * radius (entropyFiltration W E)) := mul_le_mul_of_nonneg_left hDle hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ArtinLSeries.IsSaturatedImpl.DepSurjSurjectiveDepData
