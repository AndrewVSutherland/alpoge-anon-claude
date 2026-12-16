module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.PiCongrLeftOptionSubtypeNeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem lamMatrixGt (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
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

theorem submoduleMatrixLePow_3 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      IsUniformLocal (fun ω => ((fun i => X i ω), V ω)) → E.valuationPrimes z → IsFixedByStabilizer V z →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := LocalResolutionData.toExtLeMatrix (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := LocalResolutionData.valuationPrimesBound (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν hSubalgebraIdentity_5 indepInProof_41 hz hzV
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_max_right _ _)
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have hPowEqLeTrans_11 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg hZ0.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → MeasurableBddAboveCarrier L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a' i) (q' i)) →
      IsUniformLocal (fun ω => ((fun i => X' i ω), V ω)) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a' q' X')) (E.S.polynomialIdentity z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν hSubalgebraIdentity_5 indepInProof_41
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hZ0.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.spanUniv a' q' X' = 0 := by
      unfold LocalResolutionData.spanUniv
      simp [boxSum]
    have hr : E.S.polynomialIdentity (0 : E.w.W.M.F) = 0 := by
      have h := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S) (0 : E.w.W.M.F)
      simp only [radius, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [conePairing, radius, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | hNeInProof
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := hNeInProof
    have hJImpl : E.LocalResolutionDataCondition X' := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω i => X' i ω) (E' := V) hU
    have hrem := lamMatrixGt E m a' q' X' hJImpl hF x
    let T' : MixedSampleSpace → ∀ z : {z // z ≠ x}, expIdentity E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : IsUniformLocal (fun ω => (X' x ω, (T' ω, V ω))) :=
      ExportDependsOnTheory.submoduleIndep hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => expIdentity E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : IsUniformLocal (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      ExportDependsOnTheory.submoduleHASubmodule (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.LocalResolutionDataCondition (fun z : {z // z ≠ x} => X' z.1) := ExportDependsOnTheory.submoduleSubmoduleHA (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, IsUniformLocal (X' z.1) :=
      fun z => ((iffCardSubmoduleIndep (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have hIH := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.logBound, E.hMulLeB, (hF z).2.2.2.1⟩
    have hSubgroupAbcAndLogarithmic : IsFixedByStabilizer (fun ω => (T' ω, V ω))
        (E.spanUniv (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hJs _
        (fun z => E.ℛ.topInProof_2 (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have hSubmoduleMatrixDistinct : IsFixedByStabilizer (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.valuationPrimes (E.spanUniv (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E monicInProof_35 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using hPowEqLeTrans_11) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by simp [boxSum]
      simp only [one_smul, h0, RadialMetricAction.boxEqTop] at ht
      exact ht
    have hs := hST E hCoeffMemExpBound m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP hSubgroupAbcAndLogarithmic hSubmoduleMatrixDistinct htS hz
    rw [hrem]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ArtinLSeries.LocalResolutionData.PiCongrLeftOptionSubtypeNeTheory

end
