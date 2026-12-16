module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisPrimeEstimates.ModulusChanges.DistIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.DistEqCone
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem spanEqZero_6 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι) :
    boxSum s (fun _ : ι => (0 : X)) = 0 := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem cardZMod_2 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, MixedSampleSpace → Γ α}
    (hU : IsUniformLocal fun ω α => X α ω) : MutuallyIndependent X :=
  ((iffCardSubmoduleIndep (E := X)).mp hU).2

private theorem coordGt {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, MixedSampleSpace → Γ α}
    (hX : IsUniformLocal fun o α => X α o) (α : σ) : IsUniformLocal (X α) := by
  exact (iffCardSubmoduleIndep.mp hX).1 α

private theorem matrixCondition_3 (h : SubmoduleMaskElimMaskData L) : IsPolarToInvariants (0 : h.W.M.F) := by
  have h0 : IsPolarToInvariants (entropyFiltration h.W (fun _ : MixedSampleSpace => ())) := matrixCondition ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.isClosedMatrixCondition).2.2 0 _ h0
  rwa [RadialMetricAction.valueEqZero_3] at this

private theorem matrixCondition_27 (h : SubmoduleMaskElimMaskData L) : SmulBoxSpanDisjointUnionRightData {x : h.W.M.F | IsPolarToInvariants x} where
  zero := matrixCondition_3 h
  smul c x hx := (h.toExt.isClosedMatrixCondition).2.2 c x hx
  box x hx y hy := (h.toExt.isClosedMatrixCondition).2.1 x y hx hy

omit [DecidableEq σ] in
private theorem matrixCondition_22 (h : SubmoduleMaskElimMaskData L) {Γ : σ → Type} (Z : ∀ α, MixedSampleSpace → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : IsPolarToInvariants (normLeBoundedContinuousFunction h.W Z t) :=
  (matrixCondition_27 h).spanInProof fun j _ => (matrixCondition_27 h).smul _ _ (matrixCondition (hL j))

omit [Fintype σ] [DecidableEq σ] in
private theorem detLogEqAlgebraMap {Γ : σ → Type} {E : MixedSampleSpace → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem zMod_8 {h : SubmoduleMaskElimMaskData L} {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (hZImpl : MutuallyIndependent Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) (hy : ∀ α, IsPolarToInvariants (y α) ∧ IsFixedByStabilizer (Z α) (y α)) :
    boxSum Finset.univ x ⊞₂ boxSum Finset.univ y = boxSum Finset.univ (fun α => x α ⊞₂ y α) ∧
      radius (boxSum Finset.univ x) ^ 2 = ∑ α, radius (x α) ^ 2 ∧
      conePairing (boxSum Finset.univ x) (boxSum Finset.univ y) = ∑ α, conePairing (x α) (y α) := by
  have hx' : ∀ α, IsFixedByStabilizer (Z α) (x α) ∧ IsPolarToInvariants (x α) := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, IsFixedByStabilizer (Z α) (y α) ∧ IsPolarToInvariants (y α) := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, IsFixedByStabilizer (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ IsPolarToInvariants ((fun _ => (0 : h.W.M.F)) α) :=
    fun α => ⟨(submoduleMatrixIsClosed (Z α)).1.zero, matrixCondition_3 h⟩
  obtain ⟨-, hip, prodMulDistribHprod⟩ := distIdentity_26 h hZImpl hx' hy'
  obtain ⟨hd, -, -⟩ := distIdentity_26 h hZImpl hx' h0
  refine ⟨prodMulDistribHprod, ?_, hip⟩
  rw [spanEqZero_6] at hd
  simpa [radius] using hd

variable (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def PairMemDomUpperData.spanUniv_6 (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) : w.W.M.F :=
  boxSum Finset.univ fun α => s α • (J α).Y (X α)

theorem PairMemDomUpperData.zModGtSpanUniv (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : MixedSampleSpace → (∀ α, expIdentity w.D (q α)) => w.spanUniv_6 J s fun α ω => E ω α) := by
  intro g E hE
  unfold PairMemDomUpperData.spanUniv_6
  rw [spanIdentity_2]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (coordGt (X := fun α ω => E ω α) hE α)]
  rfl

theorem PairMemDomUpperData.spanUnivEqZero (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)}
    (hU : IsUniformLocal fun ω α => X α ω) : IsPolarToInvariants (w.spanUniv_6 J s X) :=
  (matrixCondition_27 w.toSubmoduleMaskElimMaskData).spanInProof fun α _ => (matrixCondition_27 w.toSubmoduleMaskElimMaskData).smul _ _
    ((J α).topInProof_2 (X α) (coordGt hU α))

theorem PairMemDomUpperData.submoduleMatrixGtSpanUniv (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)}
    (hU : IsUniformLocal fun ω α => X α ω) : IsFixedByStabilizer (fun ω α => X α ω) (w.spanUniv_6 J s X) := by
  exact (submoduleMatrixIsClosed _).1.spanInProof fun α _ => (submoduleMatrixIsClosed _).1.smul _ _
    (((J α).fix (X α) (coordGt hU α)).mono fun ω ω' h => congrFun h α)

theorem PairMemDomUpperData.spanUnivLeSum (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} (hU : IsUniformLocal fun ω α => X α ω) :
    radius (w.spanUniv_6 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (rangeIoi sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : MutuallyIndependent X := cardZMod_2 hU
  have hc : ∀ α, IsPolarToInvariants (s α • (J α).Y (X α)) ∧ IsFixedByStabilizer (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨(matrixCondition_27 w.toSubmoduleMaskElimMaskData).smul _ _ ((J α).topInProof_2 (X α) (coordGt hU α)),
      (submoduleMatrixIsClosed _).1.smul _ _ ((J α).fix (X α) (coordGt hU α))⟩
  obtain ⟨-, hn, -⟩ := zMod_8 (h := w.toSubmoduleMaskElimMaskData) hI hc hc
  unfold PairMemDomUpperData.spanUniv_6
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J α) (coordGt hU α))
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

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem zModGt_2 {h : SubmoduleMaskElimMaskData L} (s : σ → ℝ≥0) :
    IsCenteredEquivariant (fun E : MixedSampleSpace → (∀ α, G α) => normLeBoundedContinuousFunction h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (detLogEqAlgebraMap hE.1 α)]
    rfl
  · exact matrixCondition_22 h _ (fun α => detLogEqAlgebraMap hE.1 α) s

private theorem toFinsetEqFoldr {h : SubmoduleMaskElimMaskData L} {ι : Type} [DecidableEq ι] (I : ι → Finset MixedAlphabetIndex)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → PartitionPath MixedAlphabetIndex)
    (hy : ∀ a, (y a).IsFiltrationOn (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, h.W.valueEqZero_25⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : PartitionPath MixedAlphabetIndex, xa.IsFiltrationOn (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, by rw [h0, RadialMetricAction.valueEqZero_3]; exact h.W.valueEqZero_25⟩
      · exact ⟨(y a).dilate (s a), (hy a).evalIff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem cardZModLocGt {h : SubmoduleMaskElimMaskData L} (s : σ → ℝ≥0) {E : MixedSampleSpace → (∀ α, G α)} (hE : IsUniformLocal E) :
    QuantitativeCondition h (normLeBoundedContinuousFunction h.W (fun α ω => E ω α) s) := by
  classical
  have hI : MutuallyIndependent fun α ω => E ω α := cardZMod_2 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => detLogEqAlgebraMap hE.1 α
  have hy : ∀ α, (PartitionPath.F (Setoid.ker (moveVar g fun ω => E ω α))).IsFiltrationOn (I α) :=
    fun α => PartitionPath.zeroLeOneMove (dependsOnIffElimInr.mp (hDepPos_3 α))
  obtain ⟨x, hx, hF⟩ := toFinsetEqFoldr (h := h) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • normLeBoundedContinuousFunction h.W (fun α ω => E ω α) s =
      boxSum Finset.univ fun α => s α • h.W.F (PartitionPath.F (Setoid.ker (moveVar g fun ω => E ω α))) := by
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (hL α)]
    rfl
  have hP : x.IsFinitelySupportedFiltration := ⟨_, hx⟩
  have hx' : h.W.F x = g • normLeBoundedContinuousFunction h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : IsRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.moveIdentity (g⁻¹) hP, ← h.W.arithmeticActionLeftMulMatrix, hx', inv_smul_smul]

private theorem addIdentity_226 {h : SubmoduleMaskElimMaskData L} {Γ Δ : Type} {X : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • entropyFiltration h.W X ⊞₂ (t + r) • entropyFiltration h.W Y = t • entropyFiltration h.W (pairVariables X Y) ⊞₂ r • entropyFiltration h.W Y := by
  haveI : h.W.IsDense := h.toExt.isDense
  have hX : Loc X := hi.1
  have hY : Loc Y := hi.2.1
  have hN : IsPolarToInvariants (t • entropyFiltration h.W X) := (matrixCondition_27 h).smul _ _ (matrixCondition hX)
  rw [← addIdentity_5, (distIdentity_3 hi hN ((submoduleMatrixIsClosed X).1.smul _ _ (submoduleMatrix_3 hX))
    ((submoduleMatrixIsClosed Y).1.smul _ _ (submoduleMatrix_3 hY)) ((submoduleMatrixIsClosed Y).1.smul _ _ (submoduleMatrix_3 hY))).2, ← boxIdentity,
    ← (entropyFiltration_pair_and_orthogonal_of_indep hi).1]

private theorem spanIdentity_70 {h : SubmoduleMaskElimMaskData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : MixedSampleSpace → (∀ α, G α)} (hV : IsUniformLocal (pairVariables V E')) :
    normLeBoundedContinuousFunction h.W (fun α ω => V ω α) s ⊞₂ s₀ • entropyFiltration h.W E' =
      boxSum Finset.univ fun α => s α • entropyFiltration h.W (pairVariables (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • entropyFiltration h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.isDense
  have hEImpl : IsUniformLocal E' := IsUniformLocal.snd hV
  have hLocEqHE : ∀ α, Loc fun ω => E' ω α := fun α => detLogEqAlgebraMap hEImpl.1 α
  have hBoundaryEqCanonicalHeights : ∀ α, Loc fun ω => V ω α := fun α => detLogEqAlgebraMap (IsUniformLocal.computableGt hV).1 α
  have hHEIdentity : MutuallyIndependent fun α ω => E' ω α := ((iffCardSubmoduleIndep (E := fun α ω => E' ω α)).mp hEImpl).2
  have h1 : normLeBoundedContinuousFunction h.W (fun α ω => E' ω α) 1 = entropyFiltration h.W E' := yIdentity h.W hHEIdentity hLocEqHE
  have hF : s₀ • entropyFiltration h.W E' = boxSum Finset.univ fun α => s₀ • entropyFiltration h.W (fun ω => E' ω α) := by
    rw [← h1]
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_3]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : IsUniformLocal fun ω α => (V ω α, E' ω α) := ExportDependsOnTheory.submoduleIndep hV e
  have hIP : MutuallyIndependent fun α ω => (V ω α, E' ω α) :=
    ((iffCardSubmoduleIndep (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, IsFixedByStabilizer (fun ω => (V ω α, E' ω α)) (s α • entropyFiltration h.W (fun ω => V ω α)) ∧
      IsPolarToInvariants (s α • entropyFiltration h.W (fun ω => V ω α)) := fun α =>
    ⟨(submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hBoundaryEqCanonicalHeights α)).mono fun ω ω' h => congrArg Prod.fst h),
      (matrixCondition_27 h).smul _ _ (matrixCondition (hBoundaryEqCanonicalHeights α))⟩
  have hx' : ∀ α, IsFixedByStabilizer (fun ω => (V ω α, E' ω α)) (s₀ • entropyFiltration h.W (fun ω => E' ω α)) ∧
      IsPolarToInvariants (s₀ • entropyFiltration h.W (fun ω => E' ω α)) := fun α =>
    ⟨(submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hLocEqHE α)).mono fun ω ω' h => congrArg Prod.snd h),
      (matrixCondition_27 h).smul _ _ (matrixCondition (hLocEqHE α))⟩
  obtain ⟨-, -, hb⟩ := distIdentity_26 h hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (boxSum Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (IsUniformLocal.pEqZero hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := addIdentity_226 (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem zModGt_5 {h : SubmoduleMaskElimMaskData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : MixedSampleSpace → (∀ α, G α) => normLeBoundedContinuousFunction h.W (fun α ω => E ω α) s) (fun E => s₀ • entropyFiltration h.W E) := by
  intro E E' hE
  have hD : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := IsUniformLocal.addGt hE id
  refine (spanIdentity_70 hs hD).trans (Eq.trans ?_ (spanIdentity_70 hs hE).symm)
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

end ZeroFreeHalfPlane.Field.QuantitativeImpl
