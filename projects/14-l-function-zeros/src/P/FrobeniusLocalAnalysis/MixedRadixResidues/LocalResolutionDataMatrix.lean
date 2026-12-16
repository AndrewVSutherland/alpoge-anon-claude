module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.RingHomSurjectiveCastHom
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
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PiCongrLeftSumPiEquivProdPiTheory

theorem submoduleMatrixSpan_3 (E : LocalResolutionData L) {Γ : Type} {Z : MixedSampleSpace → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  suffices h : ∀ l : List σ, IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => valueEqZero_4 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ENNRealIsDenseTheory.submoduleMatrixGt (hu x) ih

end PiCongrLeftSumPiEquivProdPiTheory

namespace PiCongrLeftSumPiEquivProdPiTheory

theorem lamMatrixGt_2 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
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

end PiCongrLeftSumPiEquivProdPiTheory

namespace IsGaloisNeZeroTheory_3

theorem localResolutionDataMatrix_4 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (G : Matrix ι ι ℤ)
      (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ) [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (naturalInProof_52 i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.MatrixPosCardBitsData m (a i) (mvPolynomialGt_2 i)) → (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → (∀ i, E.MatrixPosCardBitsData m (c i) E.top) →
      (∀ i, E.P ^ r ∣ mvPolynomialGt_2 i) → (∀ i, E.P ^ r ∣ naturalInProof_52 i) → (∀ i, naturalInProof_52 i * E.Υ ≤ mvPolynomialGt_2 i) → (∀ i, mvPolynomialGt_2 i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 (fun i => computableGtSub (X i) (D i)) ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H))) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := LocalResolutionData.toExtLeMatrix (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := LocalResolutionData.valuationPrimesBound (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G mvPolynomialGt_2 naturalInProof_52 _ _ X D H hι hr _ hdetImpl ha hs hc _ hdInProof _ _ hU
  haveI : E.w.W.IsDense := Ext.isDense E.w.toExt
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_max_right _ _)
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hPowEqLeTrans_11 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ hZ1 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set hMulEqZero_2 : MixedSampleSpace → (∀ i, expIdentity E.w.D (naturalInProof_52 i)) × (ι → expIdentity E.w.D (E.localResolutionData r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with realInProof_52
  obtain ⟨_, hMatrixIdentity_29, _⟩ := indepIff.1 hU
  obtain ⟨hValuationEqOne, _, _⟩ := indepIff.1 hMatrixIdentity_29
  have hDi : ∀ i, IsUniformLocal (D i) := fun i => ((iffCardSubmoduleIndep (E := D)).1 hValuationEqOne).1 i
  have hU' : IsUniformLocal (fun ω => ((fun i => computableGtSub (X i) (D i) ω), hMulEqZero_2 ω)) := by
    let e : ((∀ i, expIdentity E.w.D (mvPolynomialGt_2 i)) × (∀ i, expIdentity E.w.D (naturalInProof_52 i)) × (ι → expIdentity E.w.D (E.localResolutionData r))) ≃
        ((∀ i, expIdentity E.w.D (mvPolynomialGt_2 i)) × (∀ i, expIdentity E.w.D (naturalInProof_52 i)) × (ι → expIdentity E.w.D (E.localResolutionData r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (mvPolynomialGt_2 i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (mvPolynomialGt_2 i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact ExportDependsOnTheory.submoduleIndep hU e
  have realInProof_42 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ hZ1 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hValueNonneg_33 : E.LocalResolutionDataCondition (submoduleExpIdentity_7 E G r D H) := SurjectiveEvalRingHomSurjectiveTheory.neZeroPowNeZero_3 E G r D H realInProof_42 hdInProof hdetImpl hMatrixIdentity_29
  have aevalInProof_82 : ∀ i, IsUniformLocal (submoduleExpIdentity_7 E G r D H i) := fun i => ((iffCardSubmoduleIndep (E := submoduleExpIdentity_7 E G r D H)).1 hValueNonneg_33).1 i
  have hcTImpl : ∀ i, lamInProof E.w E.sc E.matrixInProof_11 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.logBound, E.hMulLeB, (hc i).2.2.2.1⟩
  have hsTImpl : ∀ i, lamInProof E.w E.sc E.matrixInProof_11 E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.logBound, E.hMulLeB, (hs i).2.2.2.1⟩
  set v := E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H) with hvImpl
  have hSubmoduleMatrixEqFam_2 : IsFixedByStabilizer hMulEqZero_2 v := by
    refine PiCongrLeftSumPiEquivProdPiTheory.submoduleMatrixSpan_3 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (hcTImpl i) (hc i).2.2.2.2 (aevalInProof_82 i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show submoduleExpIdentity_7 E G r D H i o = submoduleExpIdentity_7 E G r D H i o'
    unfold submoduleExpIdentity_7 LocalResolutionData.submoduleExpIdentity_6 LocalResolutionData.finrankBound
    simp only [QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, hD, hH]
  have hvT : E.valuationPrimes v := by
    have ht := hTS E monicInProof_35 (μ := Empty) m c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hPowEqLeTrans_11 (by simp; positivity) hc aevalInProof_82
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by simp [boxSum]
    simp only [one_smul, h0, RadialMetricAction.boxEqTop] at ht
    exact ht
  set B := E.spanUniv (fun _ => s) naturalInProof_52 D with hB
  have hSubmoduleMatrixIdentity_115 : IsFixedByStabilizer hMulEqZero_2 B :=
    PiCongrLeftSumPiEquivProdPiTheory.submoduleMatrixSpan_3 E _ _ fun i =>
      (E.ℛ.fix (D i) (hsTImpl i) (hs i).2.2.2.2 (hDi i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → MeasurableBddAboveCarrier L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a' i) (q' i)) →
      IsUniformLocal (fun ω => ((fun i => X'' i ω), hMulEqZero_2 ω)) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a' q' X'' ⊞₂ B)) (E.S.polynomialIdentity v) ≤
        conePairing (E.S.polynomialIdentity B) (E.S.polynomialIdentity v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a mvPolynomialGt_2 (fun i => computableGtSub (X i) (D i)) le_rfl hι ha hU'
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
    have hs0 : E.spanUniv a' q' X'' = 0 := by
      unfold LocalResolutionData.spanUniv
      simp [boxSum]
    rw [hs0, RadialMetricAction.xIdentity, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF hUn
    rcases isEmpty_or_nonempty ν' with hem | hNeInProof
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hUn
    obtain ⟨x⟩ := hNeInProof
    have hJImpl : E.LocalResolutionDataCondition X'' := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω i => X'' i ω) (E' := hMulEqZero_2) hUn
    have hrem := PiCongrLeftSumPiEquivProdPiTheory.lamMatrixGt_2 E m a' q' X'' hJImpl hF x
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
    have hSubmoduleMatrixEqBy_2 : IsFixedByStabilizer T' B := hSubmoduleMatrixIdentity_115.mono (fun o o' h => congrArg Prod.snd h)
    have hSubmoduleMatrixEqMono_3 : IsFixedByStabilizer T' v := hSubmoduleMatrixEqFam_2.mono (fun o o' h => congrArg Prod.snd h)
    have hXIdentity_6 : IsUniformLocal (X'' x) := ((iffCardSubmoduleIndep (E := X'')).1 hJImpl).1 x
    have isIntegralInProof_183 : IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a' x) (q' x) (X'' x)) := E.ℛ.topInProof_2 (X'' x) (hT x) (hF x).2.2.2.2 hXIdentity_6
    have hstalk : IsFixedByStabilizer (X'' x) (E.ℛ.fractionRingAlgebraMap (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 hXIdentity_6
    have hassoc := (distIdentity_3 (indepIff.1 hP).2.2 isIntegralInProof_183 hstalk hSubgroupAbcAndLogarithmic hSubmoduleMatrixEqBy_2).2
    have htzImpl : E.valuationPrimes (sumMemSubmodule_2 ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) naturalInProof_52
      let A : {z // z ≠ x} ⊕ ι → MeasurableBddAboveCarrier L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (naturalInProof_52 i))
      let elimInProof_4 : ∀ i, MixedSampleSpace → expIdentity E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => MixedSampleSpace → expIdentity E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : IsUniformLocal (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := ExportDependsOnTheory.submoduleIndep hU2Impl (Equiv.prodAssoc _ _ _).symm
        exact ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have hLogLeAbcStatement : IsUniformLocal (fun o i => elimInProof_4 i o) := by
        have h := ExportDependsOnTheory.submoduleIndep hAD (Equiv.sumPiEquivProdPi (fun i => expIdentity E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have hElimIdentity_24 : ∀ i, IsUniformLocal (elimInProof_4 i) := fun i => ((iffCardSubmoduleIndep (E := elimInProof_4)).1 hLogLeAbcStatement).1 i
      have hFs : ∀ i, E.MatrixPosCardBitsData m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, lamInProof E.w E.sc E.matrixInProof_11 E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.logBound, E.hMulLeB, (hFs i).2.2.2.1⟩
      have minpolyInProof_4 : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (A i) (Q i) (elimInProof_4 i)) :=
        fun i => E.ℛ.topInProof_2 (elimInProof_4 i) (hTs i) (hFs i).2.2.2.2 (hElimIdentity_24 i)
      have nonnegativeGt : ∀ i, IsFixedByStabilizer (elimInProof_4 i) (E.ℛ.fractionRingAlgebraMap (A i) (Q i) (elimInProof_4 i)) :=
        fun i => E.ℛ.fix (elimInProof_4 i) (hTs i) (hFs i).2.2.2.2 (hElimIdentity_24 i)
      have hsplit := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_75 hLogLeAbcStatement (fun i => E.ℛ.fractionRingAlgebraMap (A i) (Q i) (elimInProof_4 i)) minpolyInProof_4 nonnegativeGt
      have hc2Impl : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos hZ0 κ]
        linarith
      have ht := hTS E monicInProof_35 (μ := Empty) m A Q elimInProof_4 (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        hc2Impl (by simp; positivity) hFs hElimIdentity_24 (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by simp [boxSum]
      have ht' : E.valuationPrimes (boxSum Finset.univ fun i => E.ℛ.fractionRingAlgebraMap (A i) (Q i) (elimInProof_4 i)) := by
        simpa only [one_smul, h0, RadialMetricAction.boxEqTop] using ht
      rw [hsplit] at ht'
      rw [hrestImpl, hB]
      unfold LocalResolutionData.spanUniv
      exact ht'
    have hs1 := hST E hCoeffMemExpBound m (q' x) (a' x) (X'' x) T' (sumMemSubmodule_2 ⊞₂ B) v (hF x) hP (ENNRealIsDenseTheory.submoduleMatrixGt hSubgroupAbcAndLogarithmic hSubmoduleMatrixEqBy_2)
      hSubmoduleMatrixEqMono_3 htzImpl hvT
    rw [hrem, ← hassoc]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
