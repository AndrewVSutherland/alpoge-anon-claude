module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixIdentity_900 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing
  rw [dist_comm]
  ring

theorem idealInclusionEqZero_7 (E : LocalResolutionData L) : E.idealInclusion 0 = 0 := by
  funext τ k μ
  simp [LocalResolutionData.idealInclusion]

theorem ltOfLtOfLeLeTrans (E : LocalResolutionData L) {m r i : ℕ} {G : ℕ → MvPolynomialSubringCondition L} (hG : E.SubmoduleLenCondition m r G) (hi : i ≤ r) :
    E.MvPolynomialReflMoveIntegerCases m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem lamMatrixGt_4 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (hJImpl : E.LocalResolutionDataCondition X)
    (ha : ∀ z, E.MatrixPosCardBitsData m (a z) (q z)) (x : ι) :
    E.spanUniv a q X = E.ℛ.fractionRingAlgebraMap (a x) (q x) (X x) ⊞₂
      E.spanUniv (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have singleInProof_50 : ∀ z, IsUniformLocal (X z) := fun z => ((iffCardSubmoduleIndep (E := X)).1 hJImpl).1 z
  have hT : ∀ z, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.logBound, E.hMulLeB, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.fractionRingAlgebraMap (a z) (q z) (X z) with hy
  have hN : ∀ z, IsPolarToInvariants (y z) := fun z => E.ℛ.topInProof_2 (X z) (hT z) (ha z).2.2.2.2 (singleInProof_50 z)
  have hF : ∀ z, IsFixedByStabilizer (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (singleInProof_50 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have hMvPolynomialEqCoeff : IsUniformLocal (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    ExportDependsOnTheory.submoduleIndep hJImpl (Equiv.piCongrLeft (fun z => expIdentity E.w.D (q z)) e).symm
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_46 hJImpl y hN hF e
  have h2 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hMvPolynomialEqCoeff (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold LocalResolutionData.spanUniv
  rw [← h1, h2]
  rfl

theorem localResolutionDataNeZero_15 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      (∀ i, IsUniformLocal (X i)) → E.valuationPrimes (E.spanUniv a q X) := by
  intro κ
  obtain ⟨c, h⟩ := LocalResolutionData.valuationPrimesBound (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have hZImpl : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.hZBound) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using hZImpl) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by simp [boxSum]
  simp only [one_smul, h0, RadialMetricAction.boxEqTop] at ht
  exact ht

theorem powBoundInProof_767 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → UltrafilterTendstoTendstoCharZero E m r₁ r₂ F F' → primeAlgebraicNumbers E m r₁ r₂ t q → E.LocalResolutionDataCondition X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.matrixPolynomialIdentity F F' t q X ≤
        E.matrixPolynomialIdentity F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hDistGtToNNReal⟩ := LocalResolutionData.toExtLeMatrix (L := L) k
  obtain ⟨c₂, depCondition_7⟩ := localResolutionDataNeZero_15 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP hJImpl hx
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_max_right _ _)
  have elimSym_2 : ∀ {G : ℕ → MvPolynomialSubringCondition L} {r i : ℕ}, E.SubmoduleLenCondition m r G → i ≤ r → ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (ltOfLtOfLeLeTrans E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F (t z).1)) (q z) := fun z => elimSym_2 hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F' (t z).2)) (q z) := fun z => elimSym_2 hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : MixedSampleSpace → ∀ z : {z // z ≠ x}, expIdentity E.w.D (q z.1) := fun ω z => X z.1 ω
  have sigmaInProof_5 : IsUniformLocal (fun ω => (X x ω, T' ω)) :=
    ExportDependsOnTheory.submoduleIndep hJImpl (Equiv.piSplitAt x (fun z => expIdentity E.w.D (q z)))
  have hJs : E.LocalResolutionDataCondition (fun z : {z // z ≠ x} => X z.1) := ExportDependsOnTheory.submoduleHASubmodule (E := X x) (E' := T') sigmaInProof_5
  have hXs : ∀ z : {z // z ≠ x}, IsUniformLocal (X z.1) :=
    fun z => ((iffCardSubmoduleIndep (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → MeasurableBddAboveCarrier L, (∀ z, E.MatrixPosCardBitsData m (a z) (q z)) →
      IsFixedByStabilizer T' (E.spanUniv (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hJs _
      (fun z => E.ℛ.topInProof_2 (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.logBound, E.hMulLeB, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.logBound, E.hMulLeB, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have eqnCutSubIff : ∀ a : ι → MeasurableBddAboveCarrier L, (∀ z, E.MatrixPosCardBitsData m (a z) (q z)) →
      E.valuationPrimes (E.spanUniv (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => depCondition_7 E monicInProof_35 m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → MeasurableBddAboveCarrier L := fun z => E.idealInclusion (F (t z).1)
  let b₁ : ι → MeasurableBddAboveCarrier L := fun z => E.idealInclusion (F' (t z).2)
  unfold LocalResolutionData.matrixPolynomialIdentity
  rw [lamMatrixGt_4 E m a₁ q X hJImpl ha x, lamMatrixGt_4 E m b₁ q X hJImpl hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, idealInclusionEqZero_7, E.ℛ.zero]
    rw [h0, RadialMetricAction.xIdentity, matrixIdentity_900]
    refine (hDistGtToNNReal E hCoeffMemExpBound m (q x) (E.idealInclusion (F' (t x).2)) (X x) T' _ _ (hb x) sigmaInProof_5 (hfix b₁ hb) (hfix a₁ ha)
      (eqnCutSubIff b₁ hb) (eqnCutSubIff a₁ ha)).trans (le_of_eq ?_)
    rw [matrixIdentity_900]
  · have h0 : E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, idealInclusionEqZero_7, E.ℛ.zero]
    rw [h0, RadialMetricAction.xIdentity]
    exact hDistGtToNNReal E hCoeffMemExpBound m (q x) (E.idealInclusion (F (t x).1)) (X x) T' _ _ (ha x) sigmaInProof_5 (hfix a₁ ha) (hfix b₁ hb)
      (eqnCutSubIff a₁ ha) (eqnCutSubIff b₁ hb)

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
