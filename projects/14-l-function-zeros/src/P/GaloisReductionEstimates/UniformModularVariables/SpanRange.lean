module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SpanEqMatrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.ResidueGeometry.ResidueApproximation.ZModInr

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance instPrime_3 (E : LocalResolutionData L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem finrankBoundEqPolynomialIdentity (E : LocalResolutionData L) {j r q : ℕ} (h : j ≤ r) (X : MixedSampleSpace → expIdentity E.w.D q) (ω : MixedSampleSpace) (c : E.w.D) :
    E.finrankBound j X ω c = lowDigits E.P j (E.finrankBound r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [LocalResolutionData.finrankBound, ZeroFreeHalfPlane.Field.expIdentity_2, lowDigits]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def submoduleExpIdentity_24 (E : LocalResolutionData L) {r : ℕ} (j : ℕ) (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) : MixedSampleSpace → expIdentity E.w.D (E.P ^ j) :=
  fun ω c => lowDigits E.P j (V ω c)

theorem finrankBoundIdentity_28 (E : LocalResolutionData L) {j r q : ℕ} (h : j ≤ r) (X : MixedSampleSpace → expIdentity E.w.D q) :
    E.finrankBound j X = submoduleExpIdentity_24 E j (E.finrankBound r X) :=
  funext fun ω => funext fun c => finrankBoundEqPolynomialIdentity E h X ω c

theorem zModIff_14 (E : LocalResolutionData L) {j r : ℕ} (h : j ≤ r) (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (ω ω' : MixedSampleSpace) :
    submoduleExpIdentity_24 E j V ω = submoduleExpIdentity_24 E j V ω' ↔ ∀ c, ∀ l < j, digitAt E.P l (V ω c) = digitAt E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => IndepIsDenseTheory.polynomialIdentityIffZMod h

def submoduleZMod_116 (E : LocalResolutionData L) {r : ℕ} (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) : Fin r × E.w.D → MixedSampleSpace → ZMod E.P :=
  fun a ω => digitAt E.P (a.1 : ℕ) (V ω a.2)

theorem submoduleZModGt_17 (E : LocalResolutionData L) {r : ℕ} {V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)} (hU : IsUniformLocal V) :
    IsUniformLocal fun ω a => submoduleZMod_116 E V a ω := by
  let f : expIdentity E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => digitAt E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' hvImpl => funext fun c => IndepIsDenseTheory.xEqY_10 fun i hi => ?_, ?_⟩
    · exact congrFun hvImpl (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, ZeroFreeHalfPlane.Field.expIdentity]
      rw [← pow_mul]
  exact IndepIsDenseTheory.equivOfBijective hU hf

theorem cardBound_252 (E : LocalResolutionData L) {j : ℕ} {Z : MixedSampleSpace → expIdentity E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 h).trans (le_of_eq ?_)
  simp only [ZeroFreeHalfPlane.Field.expIdentity, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def univFilter_62 (E : LocalResolutionData L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def spanRange_22 (E : LocalResolutionData L) {r : ℕ} (σ : ℕ → ℝ) (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) : E.w.W.M.F :=
  boxSum (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V)

theorem icoEqSpanRange (E : LocalResolutionData L) (σ : ℕ → ℝ) {r q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) :
    E.icoInProof σ r X = spanRange_22 E σ (E.finrankBound r X) := by
  unfold LocalResolutionData.icoInProof spanRange_22
  refine IndepIsDenseTheory.spanIdentity fun j hj => ?_
  rw [finrankBoundIdentity_28 E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem spanRangeLeCard (E : LocalResolutionData L) {r : ℕ} (σ : ℕ → ℝ) {V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : IsUniformLocal V) :
    radius (spanRange_22 E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := ZeroFreeHalfPlane.Field.Ext.isDense E.w.toExt
  have hfam := submoduleZModGt_17 E hU
  obtain ⟨hPowLeQ_3, hI⟩ := iffCardSubmoduleIndep.1 hfam
  have hx : ∀ a, IsPolarToInvariants (entropyFiltration E.w.W (submoduleZMod_116 E V a)) ∧ IsFixedByStabilizer (submoduleZMod_116 E V a) (entropyFiltration E.w.W (submoduleZMod_116 E V a)) :=
    fun a => ⟨matrixCondition (hPowLeQ_3 a).1, submoduleMatrix_3 (hPowLeQ_3 a).1⟩
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hI hx
  have hF : ∀ j < r, entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V) = boxSum (univFilter_62 E r j) fun a => entropyFiltration E.w.W (submoduleZMod_116 E V a) := by
    intro j hj
    refine spanIdentity_18 hfam _ fun ω ω' => ?_
    rw [zModIff_14 E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [univFilter_62, Finset.mem_filter, Finset.mem_univ, true_and, submoduleZMod_116]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (IndepIsDenseTheory.coneGen spanInProof_19).spanInProof fun a _ => hmem a
  have hloc : ∀ j, Loc (submoduleExpIdentity_24 E j V) := fun j => Loc.comp hU.1 (fun v c => lowDigits E.P j (v c))
  have hfunImpl : ∀ a b, a ≤ b → b < r → IsDeterminedBy (submoduleExpIdentity_24 E (a + 1) V) (submoduleExpIdentity_24 E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (zModIff_14 E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (zModIff_14 E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      conePairing (entropyFiltration E.w.W (submoduleExpIdentity_24 E (a + 1) V)) (entropyFiltration E.w.W (submoduleExpIdentity_24 E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [matrixIdentity, conePairing_eq_entropy_of_isDeterminedBy (hloc (b + 1)) (hfunImpl a b hab hb), min_eq_left hab]
      exact cardBound_252 E (hloc _)
    · rw [conePairing_eq_entropy_of_isDeterminedBy (hloc (a + 1)) (hfunImpl b a hab ha), min_eq_right hab]
      exact cardBound_252 E (hloc _)
  unfold spanRange_22
  rw [spanEqMatrix_2 spanInProof_19 _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          conePairing (entropyFiltration E.w.W (submoduleExpIdentity_24 E (a + 1) V)) (entropyFiltration E.w.W (submoduleExpIdentity_24 E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← rangeIdentity_166 σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

end
