module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogPowPowPos
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleMatrixSpan_3 (E : LocalResolutionData L) {Γ : Type} {Z : MixedSampleSpace → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  suffices h : ∀ l : List σ, IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => valueEqZero_4 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ENNRealIsDenseTheory.submoduleMatrixGt (hu x) ih

theorem lamMatrixGt_3 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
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

theorem logBound_35 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hr : (r : ℝ) ≤ E.Z ^ 3) : Real.log (Fintype.card (ι → expIdentity E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have hNatDegreeLeN : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans hNatDegreeLeN
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have hLogLeS : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → expIdentity E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have hLogNonneg : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have hZ0 : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem mulLeTop_6 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ entropyFiltration E.w.W (fun ω (i : ι) => D i ω))) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top))) ≤ conePairing (E.S.polynomialIdentity (entropyFiltration E.w.W (fun ω (i : ι) => D i ω))) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := LocalResolutionData.toExtLeMatrix (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := LocalResolutionData.valuationPrimesBound (L := L) (κ + 5)
  obtain ⟨c₃, hASImpl⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  obtain ⟨c₄, hUInclusion⟩ := NeZeroMeasureTheoryTheory.topInProof_20 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc hCardBound_12 htop hU
  haveI : E.w.W.IsDense := Ext.isDense E.w.toExt
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hPowEqLeTrans_11 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 5) :=
    hι.trans (pow_le_pow_right₀ hZ1 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set hMulEqZero_2 : MixedSampleSpace → (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with realInProof_52
  obtain ⟨hXLeExp, hMatrixIdentity_29, hIndepIff_61⟩ := indepIff.1 hU
  obtain ⟨hValuationEqOne, valuationAeval, hIndepIff_72⟩ := indepIff.1 hMatrixIdentity_29
  have hU' : IsUniformLocal (fun ω => ((fun i => fun j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))), hMulEqZero_2 ω)) := by
    let e : ((∀ i, expIdentity E.w.D (q i)) × (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r))) ≃
        ((∀ i, expIdentity E.w.D (q i)) × (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact ExportDependsOnTheory.submoduleIndep hU e
  have realInProof_42 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ hZ1 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have aevalInProof_82 : ∀ i, IsUniformLocal (E.submoduleExpIdentity_3 r (D i) (H i) E.top) := by
    intro i
    refine hUInclusion E hMonoIdentity_4 r (D i) (H i) hr (indepIff.2 ⟨((iffCardSubmoduleIndep (E := D)).1 hValuationEqOne).1 i,
      ((iffCardSubmoduleIndep (E := H)).1 valuationAeval).1 i, ?_⟩)
    exact hIndepIff_72.mono (fun o o' h => congrFun h i) (fun o o' h => congrFun h i)
  have hTopIdentity_22 : ∀ i, E.MatrixPosCardBitsData m (c i) E.top := by
    intro i
    obtain ⟨h1, h2, h3, hdiscInProof_2, -⟩ := hc i
    have hOneBound_29 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hNatDegreeBound : q i ≤ E.top :=
      (Nat.le_mul_of_pos_right (q i) (Nat.pos_of_ne_zero (NeZero.ne E.Υ))).trans (htop i)
    have hq : (q i : ℝ) ≤ E.top := by exact_mod_cast hNatDegreeBound
    obtain ⟨s1, s2, -⟩ := hCardBound_12 i
    have hsTImpl : E.NumberFieldCloseLogHeightSetupData m r E.top := ⟨s1.trans hq, s2.trans hNatDegreeBound, Or.inr rfl⟩
    exact ⟨h1, h2, h3, hdiscInProof_2, hASImpl E hMonoIdentity m r E.top h1 h3 h2 hr hsTImpl⟩
  have hcTImpl : ∀ i, lamInProof E.w E.sc E.matrixInProof_11 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.logBound, E.hMulLeB, (hc i).2.2.2.1⟩
  set v := E.spanUniv c (fun _ => E.top) (fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top) with hvImpl
  have hSubmoduleMatrixEqFam_2 : IsFixedByStabilizer hMulEqZero_2 v := by
    refine submoduleMatrixSpan_3 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (hcTImpl i) (hTopIdentity_22 i).2.2.2.2 (aevalInProof_82 i)).mono ?_
    intro o o' h
    have hD : D i o = D i o' := congrFun (congrArg Prod.fst h) i
    have hH : H i o = H i o' := congrFun (congrArg Prod.snd h) i
    show E.submoduleExpIdentity_3 r (D i) (H i) E.top o = E.submoduleExpIdentity_3 r (D i) (H i) E.top o'
    unfold LocalResolutionData.submoduleExpIdentity_3 LocalResolutionData.finrankBound
    simp only [QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, hD, hH]
  have hvT : E.valuationPrimes v := by
    have ht := hTS E monicInProof_35 (μ := Empty) m c (fun _ => E.top) (fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hPowEqLeTrans_11 (by simp; positivity) hTopIdentity_22 aevalInProof_82
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by simp [boxSum]
    simp only [one_smul, h0, RadialMetricAction.boxEqTop] at ht
    exact ht
  set RelAevalAllRelData := entropyFiltration E.w.W (fun ω (i : ι) => D i ω) with hcomapEq
  have hSubmoduleMatrixIdentity_21 : IsFixedByStabilizer hMulEqZero_2 RelAevalAllRelData := (submoduleMatrix_3 hValuationEqOne.1).mono (fun o o' h => congrArg Prod.fst h)
  have hMatrixConditionEqQuantitative : IsPolarToInvariants RelAevalAllRelData := matrixCondition hValuationEqOne.1
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → MeasurableBddAboveCarrier L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a' i) (q' i)) →
      IsUniformLocal (fun ω => ((fun i => X'' i ω), hMulEqZero_2 ω)) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a' q' X'' ⊞₂ RelAevalAllRelData)) (E.S.polynomialIdentity v) ≤
        conePairing (E.S.polynomialIdentity RelAevalAllRelData) (E.S.polynomialIdentity v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) le_rfl hι hb hU'
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hZ0.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.spanUniv a' q' X'' = 0 := by
      unfold LocalResolutionData.spanUniv
      simp [boxSum]
    rw [hs, RadialMetricAction.xIdentity, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF hUn
    rcases isEmpty_or_nonempty ν' with hem | hNeInProof
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hUn
    obtain ⟨x⟩ := hNeInProof
    have hJImpl : E.LocalResolutionDataCondition X'' := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω i => X'' i ω) (E' := hMulEqZero_2) hUn
    have hrem := lamMatrixGt_3 E m a' q' X'' hJImpl hF x
    let T' : MixedSampleSpace → (∀ z : {z // z ≠ x}, expIdentity E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), hMulEqZero_2 ω)
    have hP : IsUniformLocal (fun ω => (X'' x ω, T' ω)) :=
      ExportDependsOnTheory.submoduleIndep hUn ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => expIdentity E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have hU2Impl : IsUniformLocal (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), hMulEqZero_2 ω)) :=
      ExportDependsOnTheory.submoduleHASubmodule (E := X'' x) (E' := T') hP
    have hJs : E.LocalResolutionDataCondition (fun z : {z // z ≠ x} => X'' z.1) :=
      ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := hMulEqZero_2) hU2Impl
    have hXs : ∀ z : {z // z ≠ x}, IsUniformLocal (X'' z.1) :=
      fun z => ((iffCardSubmoduleIndep (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have hIH := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) hU2Impl
    have hT : ∀ z, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.logBound, E.hMulLeB, (hF z).2.2.2.1⟩
    set sumMemSubmodule_2 := E.spanUniv (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with hrestImpl
    have hSubgroupAbcAndLogarithmic : IsFixedByStabilizer T' sumMemSubmodule_2 :=
      (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hJs _
        (fun z => E.ℛ.topInProof_2 (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have hIntermediateFieldIdentity_7 : IsFixedByStabilizer T' RelAevalAllRelData := hSubmoduleMatrixIdentity_21.mono (fun o o' h => congrArg Prod.snd h)
    have hSubmoduleMatrixEqMono_3 : IsFixedByStabilizer T' v := hSubmoduleMatrixEqFam_2.mono (fun o o' h => congrArg Prod.snd h)
    have hXIdentity_6 : IsUniformLocal (X'' x) := ((iffCardSubmoduleIndep (E := X'')).1 hJImpl).1 x
    have isIntegralInProof_183 : IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a' x) (q' x) (X'' x)) := E.ℛ.topInProof_2 (X'' x) (hT x) (hF x).2.2.2.2 hXIdentity_6
    have hstalk : IsFixedByStabilizer (X'' x) (E.ℛ.fractionRingAlgebraMap (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 hXIdentity_6
    have hassoc := (distIdentity_3 (indepIff.1 hP).2.2 isIntegralInProof_183 hstalk hSubgroupAbcAndLogarithmic hIntermediateFieldIdentity_7).2
    have htzImpl : E.valuationPrimes (sumMemSubmodule_2 ⊞₂ RelAevalAllRelData) := by
      have ht := hTS E monicInProof_35 (μ := Unit) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => ι → expIdentity E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 1) (fun _ => 1)
        (hcs.trans (pow_le_pow_right₀ hZ1 (by omega))) (by simp; exact one_le_pow₀ hZ1)
        (fun z => hF z.1) hXs (fun _ => hValuationEqOne) (fun _ => logBound_35 E κ r hι hr) (fun _ => le_rfl)
        (fun _ => le_rfl)
      simp only [one_smul, ResidueGeometry.spanEqCard, Finset.card_univ, Fintype.card_unit, Nat.cast_one] at ht
      rw [hrestImpl, hcomapEq]
      unfold LocalResolutionData.spanUniv
      exact ht
    have hs := hST E hCoeffMemExpBound m (q' x) (a' x) (X'' x) T' (sumMemSubmodule_2 ⊞₂ RelAevalAllRelData) v (hF x) hP (ENNRealIsDenseTheory.submoduleMatrixGt hSubgroupAbcAndLogarithmic hIntermediateFieldIdentity_7)
      hSubmoduleMatrixEqMono_3 htzImpl hvT
    rw [hrem, ← hassoc]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory

end
