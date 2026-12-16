module

public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.ValuationSubringDistCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem spanEqZero_6 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι) :
    boxSum s (fun _ : ι => (0 : X)) = 0 := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem cardZMod_2 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hU : IsUniformLocal fun ω α => X α ω) : MutuallyIndependent X := by
  refine ⟨fun α => (volumeIco hU α).1, fun c => ?_⟩
  have h1 : eventProbability (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, eventProbability (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(volumeIco hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem smulMulIdentityEq (A : ArithmeticGaussianGeometry) : SmulBoxSpanDisjointUnionRightData {x : A.M.F | x.firstMoment = 0} where
  zero := L2Filtration.valueEqZero_6
  smul c x hx := by
    show (c • x).firstMoment = 0
    rw [L2Filtration.mulIdentity_2, show x.firstMoment = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).firstMoment = 0
    rw [L2Filtration.addIdentity, show x.firstMoment = 0 from hx, show y.firstMoment = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem valueEqZero_667 (A : ArithmeticGaussianGeometry) {Γ : σ → Type} (Z : ∀ α, MixedSampleSpace → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (normLeBoundedContinuousFunction A.toGaussianGeometry Z t).firstMoment = 0 :=
  (smulMulIdentityEq A).spanInProof fun j _ => (smulMulIdentityEq A).smul _ _ (A.toGaussianGeometry.normIdentity (setoidKer (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem detLogEqAlgebraMap {Γ : σ → Type} {E : MixedSampleSpace → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem zMod_8 {A : ArithmeticGaussianGeometry} {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (hZImpl : MutuallyIndependent Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).firstMoment = 0 ∧ IsFixedByStabilizer (Z α) (x α)) (hy : ∀ α, (y α).firstMoment = 0 ∧ IsFixedByStabilizer (Z α) (y α)) :
    boxSum Finset.univ x ⊞₂ boxSum Finset.univ y = boxSum Finset.univ (fun α => x α ⊞₂ y α) ∧
      radius (boxSum Finset.univ x) ^ 2 = ∑ α, radius (x α) ^ 2 ∧
      conePairing (boxSum Finset.univ x) (boxSum Finset.univ y) = ∑ α, conePairing (x α) (y α) := by
  have hx' : ∀ α, IsFixedByStabilizer (Z α) (x α) ∧ (x α).firstMoment = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, IsFixedByStabilizer (Z α) (y α) ∧ (y α).firstMoment = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, IsFixedByStabilizer (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).firstMoment = 0 :=
    fun α => ⟨(submoduleMatrixIsClosed (Z α)).1.zero, L2Filtration.valueEqZero_6⟩
  obtain ⟨-, hip, prodMulDistribHprod⟩ := distIdentity_26 A hZImpl hx' hy'
  obtain ⟨hd, -, -⟩ := distIdentity_26 A hZImpl hx' h0
  refine ⟨prodMulDistribHprod, ?_, hip⟩
  rw [spanEqZero_6] at hd
  simpa [radius] using hd

theorem dependsOnLocGt {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, MixedSampleSpace → Γ α}
    {B : ∀ α, MixedSampleSpace → Δ α} (hA : IsUniformLocal fun ω α => A α ω) (hB : ∀ α, IsDeterminedBy (B α) (A α)) (hBuImpl : ∀ α, IsUniformLocal (B α)) :
    IsUniformLocal fun ω α => B α ω := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint (iffCardSubmoduleIndep.mp hA).2
  have hdB : ∀ α, DependsOn (moveVar g (B α)) (I α : Set MixedAlphabetIndex) := fun α =>
    ExportDependsOnTheory.dependsOnInProof_3 (hDepPos_3 α) fun ω ω' h => hB α _ _ h
  have hI : MutuallyIndependent fun α => moveVar g (B α) := ExportDependsOnTheory.keyInductionOn hdB hd
  have hU : IsUniformLocal fun ω α => moveVar g (B α) ω := iffCardSubmoduleIndep.mpr ⟨fun α => (hBuImpl α).locInProof g, hI⟩
  have hU' := hU.locInProof g⁻¹
  convert hU' using 1
  funext ω α
  simp [moveVar, Equiv.Perm.inv_def]

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def PairMemDomUpperData.spanUniv_6 (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, MixedSampleSpace → ZMod (q α)) : w.A.M.F :=
  boxSum Finset.univ fun α => s α • (J α).Y (X α)

theorem PairMemDomUpperData.zModGtSpanUniv (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : MixedSampleSpace → (∀ α, ZMod (q α)) => w.spanUniv_6 J s fun α ω => E ω α) := by
  intro g E hE
  unfold PairMemDomUpperData.spanUniv_6
  rw [spanIdentity_2]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (volumeIco (X := fun α ω => E ω α) hE α)]
  rfl

theorem PairMemDomUpperData.spanUnivEqZero (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hU : IsUniformLocal fun ω α => X α ω) : (w.spanUniv_6 J s X).firstMoment = 0 := by
  exact w.spanEqZero_2 Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (volumeIco hU α)

theorem PairMemDomUpperData.submoduleMatrixGtSpanUniv (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hU : IsUniformLocal fun ω α => X α ω) : IsFixedByStabilizer (fun ω α => X α ω) (w.spanUniv_6 J s X) := by
  exact (submoduleMatrixIsClosed _).1.spanInProof fun α _ => (submoduleMatrixIsClosed _).1.smul _ _
    (((J α).fix (X α) (volumeIco hU α)).mono fun ω ω' h => congrFun h α)

theorem PairMemDomUpperData.spanUnivLeSum (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hU : IsUniformLocal fun ω α => X α ω) :
    radius (w.spanUniv_6 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (rangeIoi sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : MutuallyIndependent X := cardZMod_2 hU
  have hc : ∀ α, (s α • (J α).Y (X α)).firstMoment = 0 ∧ IsFixedByStabilizer (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [L2Filtration.mulIdentity_2, (J α).mean (X α) (volumeIco hU α), mul_zero],
      (submoduleMatrixIsClosed _).1.smul _ _ ((J α).fix (X α) (volumeIco hU α))⟩
  obtain ⟨-, hn, -⟩ := zMod_8 hI hc hc
  unfold PairMemDomUpperData.spanUniv_6
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J α) (volumeIco hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have hn0Impl : 0 ≤ radius ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [valuationIdentity_3, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : radius ((J α).Y (X α)) ^ 2 ≤ rangeIoi sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * radius ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * radius ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq hn0Impl
    _ ≤ (s₀ : ℝ) ^ 2 * (rangeIoi sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem zModGt_2 {A : ArithmeticGaussianGeometry} (s : σ → ℝ≥0) :
    IsCenteredEquivariant (fun E : MixedSampleSpace → (∀ α, ZMod (q α)) => normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (detLogEqAlgebraMap hE.1 α)]
    rfl
  · exact matrixCondition_4 A.prod (valueEqZero_667 A _ (fun α => detLogEqAlgebraMap hE.1 α) s)

private theorem toFinsetEqFoldr {A : ArithmeticGaussianGeometry} {ι : Type} [DecidableEq ι] (I : ι → Finset MixedAlphabetIndex)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → PartitionPath MixedAlphabetIndex)
    (hy : ∀ a, (y a).IsFiltrationOn (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, A.toGaussianGeometry.valueEqZero_25⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : PartitionPath MixedAlphabetIndex, xa.IsFiltrationOn (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, by rw [h0, RadialMetricAction.valueEqZero_3]; exact A.toGaussianGeometry.valueEqZero_25⟩
      · exact ⟨(y a).dilate (s a), (hy a).evalIff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.toGaussianGeometry.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.toGaussianGeometry.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem cardZModLocGt {A : ArithmeticGaussianGeometry} (s : σ → ℝ≥0) {E : MixedSampleSpace → (∀ α, ZMod (q α))} (hE : IsUniformLocal E) :
    QuantitativeCondition A (normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => E ω α) s) := by
  classical
  have hI : MutuallyIndependent fun α ω => E ω α := cardZMod_2 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => detLogEqAlgebraMap hE.1 α
  have hy : ∀ α, (PartitionPath.F (Setoid.ker (moveVar g fun ω => E ω α))).IsFiltrationOn (I α) :=
    fun α => PartitionPath.zeroLeOneMove (dependsOnIffElimInr.mp (hDepPos_3 α))
  obtain ⟨x, hx, hF⟩ := toFinsetEqFoldr (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => E ω α) s =
      boxSum Finset.univ fun α => s α • A.F (PartitionPath.F (Setoid.ker (moveVar g fun ω => E ω α))) := by
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (hL α)]
    rfl
  have hP : x.IsFinitelySupportedFiltration := ⟨_, hx⟩
  have hx' : A.F x = g • normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : IsRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.toGaussianGeometry.moveIdentity (g⁻¹) hP, ← A.toGaussianGeometry.arithmeticActionLeftMulMatrix, hx', inv_smul_smul]

private theorem addIdentity_226 {A : ArithmeticGaussianGeometry} {Γ Δ : Type} {X : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • entropyFiltration A.toGaussianGeometry X ⊞₂ (t + r) • entropyFiltration A.toGaussianGeometry Y =
      t • entropyFiltration A.toGaussianGeometry (pairVariables X Y) ⊞₂ r • entropyFiltration A.toGaussianGeometry Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : IsPolarToInvariants (t • entropyFiltration A.toGaussianGeometry X) :=
    matrixCondition_4 A.prod ((smulMulIdentityEq A).smul _ _ (A.toGaussianGeometry.normIdentity (setoidKer hX)).1)
  rw [← addIdentity_5, (distIdentity_3 h hN ((submoduleMatrixIsClosed X).1.smul _ _ (submoduleMatrix_3 hX))
    ((submoduleMatrixIsClosed Y).1.smul _ _ (submoduleMatrix_3 hY)) ((submoduleMatrixIsClosed Y).1.smul _ _ (submoduleMatrix_3 hY))).2, ← boxIdentity,
    ← (entropyFiltration_pair_and_orthogonal_of_indep h).1]

private theorem spanIdentity_70 {A : ArithmeticGaussianGeometry} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : MixedSampleSpace → (∀ α, ZMod (q α))} (hV : IsUniformLocal (pairVariables V E')) :
    normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => V ω α) s ⊞₂ s₀ • entropyFiltration A.toGaussianGeometry E' =
      boxSum Finset.univ fun α => s α • entropyFiltration A.toGaussianGeometry (pairVariables (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • entropyFiltration A.toGaussianGeometry (fun ω => E' ω α) := by
  have hEImpl : IsUniformLocal E' := IsUniformLocal.snd hV
  have hLocEqHE : ∀ α, Loc fun ω => E' ω α := fun α => detLogEqAlgebraMap hEImpl.1 α
  have hBoundaryEqCanonicalHeights : ∀ α, Loc fun ω => V ω α := fun α => detLogEqAlgebraMap (IsUniformLocal.computableGt hV).1 α
  have hHEIdentity : MutuallyIndependent fun α ω => E' ω α := ((iffCardSubmoduleIndep (E := fun α ω => E' ω α)).mp hEImpl).2
  have h1 : normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => E' ω α) 1 = entropyFiltration A.toGaussianGeometry E' := yIdentity A.toGaussianGeometry hHEIdentity hLocEqHE
  have hF : s₀ • entropyFiltration A.toGaussianGeometry E' =
      boxSum Finset.univ fun α => s₀ • entropyFiltration A.toGaussianGeometry (fun ω => E' ω α) := by
    rw [← h1]
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_3]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : IsUniformLocal fun ω α => (V ω α, E' ω α) := ExportDependsOnTheory.submoduleIndep hV e
  have hIP : MutuallyIndependent fun α ω => (V ω α, E' ω α) :=
    ((iffCardSubmoduleIndep (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, IsFixedByStabilizer (fun ω => (V ω α, E' ω α)) (s α • entropyFiltration A.toGaussianGeometry (fun ω => V ω α)) ∧
      (s α • entropyFiltration A.toGaussianGeometry (fun ω => V ω α)).firstMoment = 0 := fun α =>
    ⟨(submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hBoundaryEqCanonicalHeights α)).mono fun ω ω' h => congrArg Prod.fst h),
      (smulMulIdentityEq A).smul _ _ (A.toGaussianGeometry.normIdentity (setoidKer (hBoundaryEqCanonicalHeights α))).1⟩
  have hx' : ∀ α, IsFixedByStabilizer (fun ω => (V ω α, E' ω α)) (s₀ • entropyFiltration A.toGaussianGeometry (fun ω => E' ω α)) ∧
      (s₀ • entropyFiltration A.toGaussianGeometry (fun ω => E' ω α)).firstMoment = 0 := fun α =>
    ⟨(submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hLocEqHE α)).mono fun ω ω' h => congrArg Prod.snd h),
      (smulMulIdentityEq A).smul _ _ (A.toGaussianGeometry.normIdentity (setoidKer (hLocEqHE α))).1⟩
  obtain ⟨-, -, hb⟩ := distIdentity_26 A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (boxSum Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (IsUniformLocal.pEqZero hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := addIdentity_226 (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem zModGt_5 {A : ArithmeticGaussianGeometry} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : MixedSampleSpace → (∀ α, ZMod (q α)) => normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => E ω α) s)
      (fun E => s₀ • entropyFiltration A.toGaussianGeometry E) := by
  intro E E' h
  have hD : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := IsUniformLocal.addGt h id
  refine (spanIdentity_70 hs hD).trans (Eq.trans ?_ (spanIdentity_70 hs h).symm)
  refine congrArg (boxSum Finset.univ) (funext fun α => ?_)
  have f1 : IsDeterminedBy (pairVariables (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (pairVariables (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : IsDeterminedBy (pairVariables (fun ω => E ω α) fun ω => E' ω α) (pairVariables (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [leAntisymmSetoidBoundEq f1 f2]

end ZeroFreeHalfPlane
