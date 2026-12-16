module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityGt
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound2
public import P.GaloisResidueFamilies.DepthFamilyDistances.MatrixLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowLeMatrix
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringNeZero
public import P.GaloisPrimeEstimates.ResidueVariableParts.SubLeMatrix
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AddMulDivLeftAddMulModSelfLeftTheory

theorem zIdentity_63 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem isLocalRingIffValuation_2 (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (Y : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.linearIndependentMemSubmodule 1).repr (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [reprIdentity]
  exact Int.cast_natCast _

end AddMulDivLeftAddMulModSelfLeftTheory

theorem mulLeTop_4 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      conePairing (E.S.polynomialIdentity (entropyFiltration E.w.W (fun ω (i : ι) => D i ω))) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top))) ≤ ∑ i, rangeIoi_6 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := ArtinLSeries.LocalResolutionData.IsGaloisTopTheory.topBound_2 (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc hCardBound_12 htop hU
  classical
  have hEF : E.SubringLamCondition cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have hPowIdentity_750 : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ hZ1 (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := by linarith
  set Dt : MixedSampleSpace → (ι → expIdentity E.w.D (E.P ^ r)) := fun ω i => D i ω with hDt
  set subgroupInProof_15 : MixedSampleSpace → (ι → expIdentity E.w.D (E.localResolutionData r)) := fun ω i => G i ω with evalRingHomInProof_6
  set D2 : ι → MixedSampleSpace → expIdentity E.w.D E.top := fun i => E.submoduleExpIdentity_3 r (D i) (G i) E.top with hD2Impl
  set Z := pairVariables Dt subgroupInProof_15 with spaceInProof_38
  have hXZ : IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : IsUniformLocal Z := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hXZ
  have setoidInProof_19 : IsUniformLocal (pairVariables Z (fun ω (i : ι) => X i ω)) := IsUniformLocal.swap hXZ
  have hSubgroupIdentity_17 : IsUniformLocal subgroupInProof_15 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hZU
  have realInProof_42 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have dualCondition_5 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    exact_mod_cast (hr.trans dualCondition_5).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.localResolutionData r := by
    unfold LocalResolutionData.top LocalResolutionData.localResolutionData
    rw [← pow_add, Nat.add_sub_cancel' realInProof_42]
  let φ : (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r)) → (ι → expIdentity E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        AddMulDivLeftAddMulModSelfLeftTheory.zIdentity_63 hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have hValLt_2 : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.finrankBound r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [AddMulDivLeftAddMulModSelfLeftTheory.isLocalRingIffValuation_2, ZMod.natCast_zmod_val]
  have hValuationIdentity_49 : IsDeterminedBy (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (hValLt_2 ω).trans ((congrArg φ h).trans (hValLt_2 ω').symm)
  have hValLt_3 : IsDeterminedBy Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((hValLt_2 ω).symm.trans (h.trans (hValLt_2 ω')))
  have hByIdentity_564 : IsUniformLocal (fun ω i => D2 i ω) := by
    have h2 := IsUniformLocal.comp hZU (uniqueApplySymmApply (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact hValLt_2 ω
  obtain ⟨hValLt_4, hValLt_5⟩ := (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := D2)).1 hByIdentity_564
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold LocalResolutionData.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ hOneLeIffNeZeroIdentity) (htop i)
  have hft : ∀ i, E.MatrixPosCardBitsData m (c i) E.top := fun i => by
    have hs := hCardBound_12 i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have initInProof_2 : ∀ {a : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m a qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.fractionRingAlgebraMap (c i) E.top (D2 i) with hy
  have hSubmoduleMatrixEqFix : ∀ i, IsFixedByStabilizer (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (initInProof_2 (hft i)) (hft i).2.2.2.2 (hValLt_4 i)
  have minpolyInProof_4 : ∀ i, IsPolarToInvariants (y i) := fun i => E.ℛ.topInProof_2 (D2 i) (initInProof_2 (hft i)) (hft i).2.2.2.2 (hValLt_4 i)
  set β := boxSum Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => entropyFiltration E.w.W (D2 i) with hArgIdentity
  have hSubmoduleMatrixIdentity : ∀ i, IsFixedByStabilizer (D2 i) (F i) := fun i => submoduleMatrix_3 (hValLt_4 i).1
  have linkInProof_3 : ∀ i, IsPolarToInvariants (F i) := fun i => (ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (h := E.w.toSubmoduleMaskElimMaskData) (hValLt_4 i).1).topInProof_2
  have logHeightInProof_10 : entropyFiltration E.w.W Z = boxSum Finset.univ F := by
    rw [ArithmeticProofFramework.ResidueGeometry.leAntisymmSetoidBoundEq hValLt_3 hValuationIdentity_49]
    exact (ZeroFreeHalfPlane.Field.QuantitativeImpl.spanIdentity_11 E.w.toSubmoduleMaskElimMaskData hValLt_5 fun i => (hValLt_4 i).1).symm
  have hENNRealGt : conePairing β (entropyFiltration E.w.W Z) ≤
      ∑ i, rangeIoi_6 m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [logHeightInProof_10, ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hByIdentity_564 y F minpolyInProof_4 linkInProof_3 hSubmoduleMatrixEqFix hSubmoduleMatrixIdentity]
    have hi : ∀ i, conePairing (y i) (F i) ≤ rangeIoi_6 m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSelfLtMulSelfPropDecidableTheory.matrixHsupp E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (initInProof_2 (hft i)) (hft i).2.2.2.2 (hValLt_4 i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, conePairing (y i) (F i) ≤ ∑ i, (rangeIoi_6 m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSubgroupIdentity_2 : ∀ i : ι, H subgroupInProof_15 ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → expIdentity E.w.D (E.localResolutionData r)) : ℝ) =
        ((E.localResolutionData r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [IsUniformLocal.H hSubgroupIdentity_17, hcard, Real.log_pow, Real.log_pow]
    have hTopEqBy_14 : E.localResolutionData r ≤ E.top := by
      unfold LocalResolutionData.localResolutionData LocalResolutionData.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have hPosOfNeZeroIdentity_15 : (0 : ℝ) < E.localResolutionData r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have conjInProof_3 : Real.log (E.localResolutionData r) ≤ Real.log E.top :=
      Real.log_le_log hPosOfNeZeroIdentity_15 (by exact_mod_cast hTopEqBy_14)
    have hLogNonneg : 0 ≤ Real.log (E.localResolutionData r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.localResolutionData r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left conjInProof_3 (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.localResolutionData r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans hPowIdentity_750) hdl (by positivity) hLtOfLtOfLeIdentity.le
      _ = E.sc.T ^ 2 := by ring
  have hlowImpl : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ conePairing (entropyFiltration E.w.W subgroupInProof_15) β := by
    have h1 := ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.IhSumMapToListTheory.matrixBound_117 E.w (entropyFiltration E.w.W subgroupInProof_15) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ conePairing (entropyFiltration E.w.W subgroupInProof_15) (y i) := fun i => by
      rw [RadialMetricAction.matrixIdentity]
      exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.mulLeMatrix E.ℛ (by have := hE.1; omega) (initInProof_2 (hft i))
        (hft i).2.2.2.2 (hValLt_4 i) hSubgroupIdentity_17.1 (hSubgroupIdentity_2 i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, hRingHomIdentity_3, -⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) setoidInProof_19 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ hRingHomIdentity_3
  have hSubmoduleMatrixEqQuantitative : IsFixedByStabilizer Z β := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.submoduleMatrixGtSpan E.w _ fun i _ =>
    (hSubmoduleMatrixEqFix i).mono (fun o o' h => congrFun (hValuationIdentity_49 o o' h) i)
  have logInProof_169 : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W Z) u₁ β := hRingHomIdentity_3 _ hSubmoduleMatrixEqQuantitative
  have hQuantitativeIdentity : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W Z) := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hZU.1
  have R := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeIdentity hu₁ ho₁ logInProof_169
  have pairInProof_27 := (ArtinLSeries.LamDenseIsDenseLamData.matrixIdentity_247 E.S hZU).1
  have e1 : conePairing (E.S.polynomialIdentity β) (E.S.polynomialIdentity (entropyFiltration E.w.W Dt)) + conePairing (E.S.polynomialIdentity β) (E.S.polynomialIdentity (entropyFiltration E.w.W subgroupInProof_15)) ≤
      conePairing β (entropyFiltration E.w.W Z) := by
    calc _ ≤ conePairing (E.S.polynomialIdentity β) (E.S.polynomialIdentity (entropyFiltration E.w.W Dt) ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W subgroupInProof_15)) :=
          RadialMetricAction.matrixBound (E.S.polynomialIdentity β) (E.S.polynomialIdentity (entropyFiltration E.w.W Dt)) (E.S.polynomialIdentity (entropyFiltration E.w.W subgroupInProof_15))
      _ = conePairing (E.S.polynomialIdentity β) (E.S.polynomialIdentity (entropyFiltration E.w.W Z)) := (congrArg (conePairing (E.S.polynomialIdentity β)) pairInProof_27).symm
      _ = conePairing β (entropyFiltration E.w.W Z) := R.2.1
  have hMatrixIdentity_181 : conePairing (entropyFiltration E.w.W subgroupInProof_15) β ≤ conePairing (E.S.polynomialIdentity (entropyFiltration E.w.W subgroupInProof_15)) (E.S.polynomialIdentity β) :=
    (ArithmeticProofFramework.L2Filtration.matrixIdentity_18 _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ conePairing (E.S.polynomialIdentity β) (E.S.polynomialIdentity (entropyFiltration E.w.W subgroupInProof_15)) := by
    rw [RadialMetricAction.matrixIdentity]
    exact hlowImpl.trans hMatrixIdentity_181
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hpowImpl : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.matrixInProof_11 :=
    pow_le_pow_right₀ coefficientNormInProof (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.logBound.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpowImpl) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hZ0.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.valuePos; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos hZ0 κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos hZ0 κ).ne', one_mul]
  have hZImpl : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hAlgebraicIndependentGt : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.hZBound])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos hZ0 k)).le
    nlinarith
  change conePairing (E.S.polynomialIdentity (entropyFiltration E.w.W Dt)) (E.S.polynomialIdentity β) ≤ _
  rw [RadialMetricAction.matrixIdentity]
  linarith

end ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory

end
