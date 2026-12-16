module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.RationalPointApproximation.RationalPointSteps.RationalPointFamZMod
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.LogMeasureWeights.LatticeResidueCounting.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace VarsCoeUnionTheory

section Vars

variable {Γ₁ Γ₂ : Type}

theorem locInProof_25 {Z : MixedSampleSpace → Γ₁} {Z' : MixedSampleSpace → Γ₂} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem locInProof_36 {Z : MixedSampleSpace → Γ₁} {Z' : MixedSampleSpace → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (pairVariables Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJImpl⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := hJImpl fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem unfoldMeasureRealMonoLe_3 {P P' : MixedSampleSpace → Prop} (h : ∀ o, P o → P' o) : eventProbability P ≤ eventProbability P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def chartImpl (v : SpecAlgebraicClosureCarrier) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)))
  invFun p := (p.1, zMod_23 p.2 (-polynomialIdentityGt_2 v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [zMod_23])
  right_inv p := Prod.ext rfl (funext fun α => by simp [zMod_23])

theorem zModGt_113 (v : SpecAlgebraicClosureCarrier) {X : MixedSampleSpace → ∀ α, ZMod (q' α)} {U : MixedSampleSpace → ∀ α, ZMod (q α)} (h : IsUniformLocal (pairVariables X U)) :
    IsUniformLocal (pairVariables X fun o => zMod_23 (U o) (polynomialIdentityGt_2 v (lift (X o)))) :=
  ExportDependsOnTheory.submoduleIndep h (chartImpl v)

theorem zModGt_94 (v : SpecAlgebraicClosureCarrier) {X : MixedSampleSpace → ∀ α, ZMod (q' α)} {A : MixedSampleSpace → ∀ α, ZMod (q α)}
    (h : IsUniformLocal (pairVariables X A)) : IsUniformLocal (pairVariables X fun o => zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (X o)))) :=
  ExportDependsOnTheory.submoduleIndep h (chartImpl v).symm

def spanRange_26 (ρ₀ : ℝ≥0) (U : MixedSampleSpace → ∀ α, ZMod (q α)) : w.A.M.F :=
  boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U o)) ⊞₂
    ρ₀ • entropyFiltration w.A.toGaussianGeometry U

theorem submoduleMatrixSpanRange_7 (ρ₀ : ℝ≥0) {U : MixedSampleSpace → ∀ α, ZMod (q α)} (hU : Loc U) : IsFixedByStabilizer U (spanRange_26 (w := w) ρ₀ U) := by
  refine ShareDistSmulTheory.submoduleMatrixGt ?_ (ShareDistSmulTheory.submoduleMatrix_7 (submoduleMatrix_3 hU) ρ₀)
  exact SmulBoxSpanDisjointUnionRightData.spanInProof (submoduleMatrixIsClosed U).1 fun i _ =>
    IsFixedByStabilizer.mono (submoduleMatrix_3 (locInProof_25 hU fun _ _ h => congrArg (zMod_37 i) h)) fun _ _ h => congrArg (zMod_37 i) h

theorem spanRange_25 (ρ₀ : ℝ≥0) {U : MixedSampleSpace → ∀ α, ZMod (q α)} (hU : Loc U) : (spanRange_26 (w := w) ρ₀ U).firstMoment = 0 := by
  unfold spanRange_26
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, FamilyOperations.valueEqZero_63 _ hU, mul_zero, add_zero, ZeroFreeHalfPlane.spanEqZero_2]
  exact Finset.sum_eq_zero fun i _ =>
    FamilyOperations.valueEqZero_63 _ (locInProof_25 hU fun _ _ h => congrArg (zMod_37 i) h)

theorem distLeMul_84 {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : MixedSampleSpace → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : eventProbability (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (entropyFiltration w.A.toGaussianGeometry fun o => π (U o)) (entropyFiltration w.A.toGaussianGeometry fun o => π (U' o)) ≤ 2 * toFunToLex τ S := by
  classical
  have hl : ∀ {V : MixedSampleSpace → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    locInProof_25 hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : MixedSampleSpace → ∀ α, ZMod (q α)}, eventProbability (fun o => V o ≠ V' o) ≤ τ →
      eventProbability (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (unfoldMeasureRealMonoLe_3 fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : eventProbability (fun o => U' o ≠ U o) ≤ τ :=
    (unfoldMeasureRealMonoLe_3 fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact ZeroFreeHalfPlane.distLeMul_11 w.A.toGaussianGeometry (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem distSpanRange (ρ₀ : ℝ≥0) {U U' : MixedSampleSpace → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : eventProbability (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (spanRange_26 (w := w) ρ₀ U) (spanRange_26 ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * toFunToLex τ S := by
  have mulLeAdd : ∀ i : ℕ, dist (entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U o))
      (entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U' o)) ≤ 2 * toFunToLex τ S := fun i =>
    distLeMul_84 (zMod_37 i) hU hU' hτ h hS
  have hfull : dist (entropyFiltration w.A.toGaussianGeometry U) (entropyFiltration w.A.toGaussianGeometry U') ≤ 2 * toFunToLex τ S :=
    distLeMul_84 id hU hU' hτ h hS
  unfold spanRange_26
  calc _ ≤ dist (boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U o))
          (boxSum (Finset.range r) fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U' o)) +
        dist (ρ₀ • entropyFiltration w.A.toGaussianGeometry U) (ρ₀ • entropyFiltration w.A.toGaussianGeometry U') := RadialMetricAction.distBound _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U o))
          (entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (U' o)) +
        ρ₀ * dist (entropyFiltration w.A.toGaussianGeometry U) (entropyFiltration w.A.toGaussianGeometry U') :=
      add_le_add (distBound_7 _ _ _) (le_of_eq (RadialMetricAction.distIdentity _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * toFunToLex τ S + ρ₀ * (2 * toFunToLex τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => mulLeAdd i) (mul_le_mul_of_nonneg_left hfull ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * toFunToLex τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem evalIdentityEqZMod_2 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) {X : MixedSampleSpace → ∀ α, ZMod (q' α)}
    {U : MixedSampleSpace → ∀ α, ZMod (q α)} (h : IsUniformLocal (pairVariables X U)) :
    (evalIdentity_2 q' v ρ₀ Y).Y X = projFixedByStabilizer X (Y.Y (fun o => zMod_23 (U o) (polynomialIdentityGt_2 v (lift (X o)))) ⊞₂ spanRange_26 ρ₀ U) :=
  FamilyOperations.pushIdentity (famZMod_10 v ρ₀ Y) X U h

theorem evalIdentityEqSpanRange (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) {X : MixedSampleSpace → ∀ α, ZMod (q' α)}
    {A : MixedSampleSpace → ∀ α, ZMod (q α)} (h : IsUniformLocal (pairVariables X A)) :
    (evalIdentity_2 q' v ρ₀ Y).Y X =
      projFixedByStabilizer X (Y.Y A ⊞₂ spanRange_26 ρ₀ fun o => zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (X o)))) := by
  rw [evalIdentityEqZMod_2 v ρ₀ Y (zModGt_94 v h)]
  have hb : (fun o => zMod_23 (zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (X o)))) (polynomialIdentityGt_2 v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [zMod_23]
  rw [hb]

end VarsCoeUnionTheory

open VarsCoeUnionTheory

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem evalIdentity_33 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) {Y Y' : FamImpl w (∀ α, ZMod (q α))} {e : ℝ} (h : CondSuccCondition Y Y' e) :
    CondSuccCondition (evalIdentity_2 q' v ρ₀ Y) (evalIdentity_2 q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := isRatLeSqrt (∀ α, ZMod (q α)) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.mpr ⟨hX, hU, hUX.symm⟩
  have hA := ExportDependsOnTheory.submoduleHASubmodule (zModGt_113 v evalInProof_31)
  rw [evalIdentityEqZMod_2 v ρ₀ Y evalInProof_31, evalIdentityEqZMod_2 v ρ₀ Y' evalInProof_31]
  exact (ShareDistSmulTheory.distBound_12 _ _ _).trans ((ShareDistSmulTheory.distBound_17 _ _ _).trans (h _ hA))

theorem evalIdentity_53 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    distLeAdd (evalIdentity_2 q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ inlInProof_57 _ hτ
  obtain ⟨A, hA, modInProof⟩ := isRatLeSqrt (∀ α, ZMod (q α)) (locInProof_36 hX.1 hX'.1)
  have eqvInProof_52 : IsUniformLocal (pairVariables X A) := indepIff.mpr
    ⟨hX, hA, (modInProof.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule A) (ExportDependsOnTheory.submoduleInjective X X')).symm⟩
  have hIndepIffIdentity_29 : IsUniformLocal (pairVariables X' A) := indepIff.mpr
    ⟨hX', hA, (modInProof.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule A) (ExportDependsOnTheory.submoduleInjective_2 X X')).symm⟩
  have hfunImpl : ∀ Z : MixedSampleSpace → ∀ α, ZMod (q' α),
      IsDeterminedBy (fun o => zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (Z o)))) (pairVariables A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : MixedSampleSpace → ∀ α, ZMod (q' α), Loc Z → Loc fun o => zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (Z o))) :=
    fun Z hZImpl => locInProof_25 (locInProof_36 hA.1 hZImpl) (hfunImpl Z)
  have hfix : ∀ Z : MixedSampleSpace → ∀ α, ZMod (q' α), Loc Z →
      IsFixedByStabilizer (pairVariables A Z) (Y.Y A ⊞₂ spanRange_26 ρ₀ fun o => zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (Z o)))) := fun Z hZImpl =>
    ShareDistSmulTheory.submoduleMatrixGt (IsFixedByStabilizer.mono (Y.fix A hA) (ExportDependsOnTheory.submoduleInjective A Z))
      (IsFixedByStabilizer.mono (submoduleMatrixSpanRange_7 ρ₀ (hloc Z hZImpl)) (hfunImpl Z))
  rw [evalIdentityEqSpanRange v ρ₀ Y eqvInProof_52, evalIdentityEqSpanRange v ρ₀ Y hIndepIffIdentity_29,
    ← ShareDistSmulTheory.eqvEq modInProof (ExportDependsOnTheory.submoduleInjective X X') (hfix X hX.1),
    ← ShareDistSmulTheory.eqvEq modInProof (ExportDependsOnTheory.submoduleInjective_2 X X') (hfix X' hX'.1)]
  have hSmoothHypersurfacesEqIdx : eventProbability (fun o => zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (X o))) ≠ zMod_23 (A o) (-polynomialIdentityGt_2 v (lift (X' o))))
      ≤ τ := (unfoldMeasureRealMonoLe_3 fun o ho he => ho (by rw [he])).trans hτ
  have hd := distSpanRange (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) inlInProof_57 hSmoothHypersurfacesEqIdx hS
  calc _ ≤ _ := ShareDistSmulTheory.distBound_12 _ _ _
    _ ≤ _ := ShareDistSmulTheory.distBound_18 _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * toFunToLex τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * toFunToLex τ S := (zero_add _).symm

theorem logLeSqrt {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : FamImpl w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : RationalPointInProof Y R D o) :
    RationalPointInProof (evalIdentity_2 q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.hPowBound_6]) 6) (Real.log_nonneg (by linarith [hr.hPowLeS]))
  have hpre := LengthToListLengthMapTheory.rationalPointFamZMod_3 (q' := q') hr v ρ₀ hρ hσ hPowIdentity_12 hH (by linarith) (by linarith) h
  refine rationalPoint (rationalPointPush hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.hOneBound]
  · linarith
  · linarith

theorem submoduleBound_13 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (q α))) :
    submoduleInProof_46 (evalIdentity_2 q' v ρ₀ Y) ≤ submoduleInProof_46 Y := by
  obtain ⟨X, -, -, hX, -⟩ := finsuppIdentity (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := isRatLeSqrt (∀ α, ZMod (q α)) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.mpr ⟨hX, hU, hUX.symm⟩
  have hA := ExportDependsOnTheory.submoduleHASubmodule (zModGt_113 v evalInProof_31)
  rw [FamilyOperations.submoduleIdentity_5 _ X hX, FamilyOperations.submoduleIdentity_5 Y _ hA, evalIdentityEqZMod_2 v ρ₀ Y evalInProof_31]
  have hQ : projFixedByStabilizer X (spanRange_26 (w := w) ρ₀ U) = 0 := by
    rw [polynomialIffIdentity_4 hUX.symm (submoduleMatrixSpanRange_7 ρ₀ hU.1)]
    have hm := MatrixTranslateIsSymmPhaseCases.distBound_16 (A := w.A) (spanRange_26 ρ₀ U)
    rw [spanRange_25 ρ₀ hU.1, abs_zero] at hm
    exact RadialMetricAction.iffDistEqZeroDistIdentity.mp (le_antisymm hm (RadialMetricAction.valueNonneg _))
  calc radius (projFixedByStabilizer X (Y.Y _ ⊞₂ spanRange_26 ρ₀ U)) = dist (projFixedByStabilizer X (Y.Y _ ⊞₂ spanRange_26 ρ₀ U)) (projFixedByStabilizer X (spanRange_26 ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ spanRange_26 ρ₀ U) (spanRange_26 ρ₀ U) := ShareDistSmulTheory.distBound_12 _ _ _
    _ = radius (Y.Y _) := by rw [RadialMetricAction.boxMidIdentityEq, dist_comm, RadialMetricAction.distIdentity_4]

end ArtinLSeries.ShiftedCoefficientFamilies
