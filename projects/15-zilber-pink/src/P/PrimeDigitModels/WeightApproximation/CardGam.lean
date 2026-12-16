module
public import P.LogMeasureWeights.ConePointAverages.GamLeMatrix
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.ConePointAverages.AddIdentity
public import P.PrimeDigitModels.StableGLModPrimePower.SubmoduleMatrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.NatAbs

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory
open ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] in
theorem gamIdentity_9 {U : Set ℝ} (hUI : U ⊆ windowRange p) : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ windowRange p
    · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [ZeroFreeHalfPlane.aevalEqRange, gam, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem measurableCondition_19 {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    MeasurableCondition n (coneInProof_2 n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [coneInProof_2]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [coneInProof_2]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [coneInProof_2]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [coneInProof_2, show ¬i < n by omega]

omit [W.IsDense] in
theorem injEqSumUnivTwo {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') :
    IsDeterminedBy L (pairVariables E₁ E₂) ∧ IsDeterminedBy L' (pairVariables E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [pairVariables, Prod.mk.injEq] at h <;> simp [natDegreeNeEval, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem measurePrimeIdentity_19 {U : Set ℝ} (c : ℝ≥0) : weightMass p (c • gam U) = c * weightMass p (gam U) := by
  unfold weightMass
  rw [← integral_const_mul]
  congr 1

theorem matrixNonneg_10 {Δ' : Type} {Z' : MixedSampleSpace → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : MeasurableCondition n b) (he : MeasurableCondition n e) (hE : IsUniformLocal (pairVariables E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ conePairing (c • entropyFiltration W Z') (labSpanRange S n b e E₁ E₂ w) := by
  have hl := (zModInfty (p := p) hE w).1
  have hu : SubmoduleMatrixSubmoduleSize (entropyFiltration W Z') := (submoduleMatrix_3 hZ').impMono hZ'
  have h1 := matrixBound (c • entropyFiltration W Z') (spanRange S n b (onePointZMod E₁ E₂ w)) (spanRange S n e (onePointZMod_2 E₁ E₂ w))
  have h2 := valuePos_11 S hb hl.computableGt hu
  have h3 := valuePos_11 S he hl.snd hu
  rw [matrixIdentity] at h2 h3
  rw [matrixIdentity_4, matrixIdentity_4] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * conePairing (entropyFiltration W Z') (spanRange S n b (onePointZMod E₁ E₂ w)) +
      c * conePairing (entropyFiltration W Z') (spanRange S n e (onePointZMod_2 E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem submonoidEndValuationBound_4 {M : FiniteMassSubmoduleSystem (PrimeFieldClosure p)} (u : M.F) : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u).MatrixSubmonoidEndCondition := by
  unfold submonoidEnd.MatrixSubmonoidEndCondition
  simp [submonoidEnd.matrixEqZero_9]

theorem polynomialIdentityEqE (E : MixedSampleSpace → ZMod (p ^ n)) : lowDigits p n ∘ E = E := by
  funext ω
  simp [lowDigits]

theorem submoduleMatrixSpanRange_2 {a : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)} (ha : MeasurableCondition n a) (hE : IsUniformLocal E) :
    IsFixedByStabilizer E (spanRange S n a E) := by
  have h := (submoduleMatrixEqSpanRange S ha le_rfl hE).1
  rwa [polynomialIdentityEqE] at h

theorem submoduleMatrix_141 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) : IsFixedByStabilizer (pairVariables E₁ E₂) (labSpanRange S n a c E₁ E₂ v) := by
  have hl := (zModInfty (p := p) hE v).1
  have h1 : IsDeterminedBy (onePointZMod E₁ E₂ v) (pairVariables E₁ E₂) := by
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    cases v with
    | infty => simp [onePointZMod, h.2]
    | coe s => simp [onePointZMod, h.1, h.2]
  have h2 : IsDeterminedBy (onePointZMod_2 (p := p) E₁ E₂ v) (pairVariables E₁ E₂) := by
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    cases v with
    | infty => simp [onePointZMod_2, h.1]
    | coe s => simp [onePointZMod_2, h.2]
  exact (submoduleMatrixIsClosed _).1.box _ ((submoduleMatrixSpanRange_2 S ha hl.computableGt).mono h1) _ ((submoduleMatrixSpanRange_2 S hc hl.snd).mono h2)

theorem topGam (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    (hm : m < n) (hE : IsUniformLocal (pairVariables E₁ E₂)) {I J : Finset MixedAlphabetIndex} (hI : DependsOn (pairVariables E₁ E₂) (I : Set MixedAlphabetIndex))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    L2Filtration.PairingsCancelOnSteps (FamElimInrDepNilData.top W (FamElimInrDepNilData.cardLeMul J)) (FamElimInrDepNilData.existsCharZeroIsAlgClosed W (FamElimInrDepNilData.cardLeMul J))
      (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w) := by
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  apply FamElimInrDepNilData.lamInProof_4
  rw [LevelLift.iffInvOneOneSmul]
  exact ((submoduleMatrix_141 S hb he hE w).renamingZIdentity hI).existsMvPolynomialAeval hIJ.symm

def cardGam_3 (S : PrimePowerFiltrationSystem D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : MixedSampleSpace → Fin M → ZMod (p ^ n)) : MonotoneCharZeroCondition p W.M :=
  (N.card : ℝ≥0)⁻¹ • subfieldInvFun N fun w =>
    labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w ⊞₂ c • entropyFiltration W Z

theorem cardGamEqSubmonoidEnd (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (c : ℝ≥0) {I J : Finset MixedAlphabetIndex} {M : ℕ}
    {Z : MixedSampleSpace → Fin M → ZMod (p ^ n)} (indicatorInProof_21 : IsUniformLocal Z) (dependsOnInProof_16 : (FamElimInrDepNilData.cardLeMul J).Is Z) (hI : DependsOn (pairVariables E₁ E₂) (I : Set MixedAlphabetIndex))
    (hIJ : Disjoint I J) :
    cardGam_3 S n N U m E₁ E₂ c Z = cardGam S n N U m E₁ E₂ ⊞₂ submonoidEnd.coeffEqSupport _ (c • entropyFiltration W Z) := by
  classical
  have hk0Impl : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold cardGam_3 cardGam subfieldInvFun
  rw [← dependsOnInProof_16.top (W := W)]
  rw [submoduleIdentity_28 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) _ (FamElimInrDepNilData.topInProof (FamElimInrDepNilData.cardLeMul J))
    (fun v _ => topGam S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [boxIdentity, Finset.sum_const, Finset.card_map, ← submonoidEnd.matrixLintegralCongrEq, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hk0Impl, one_mul]



theorem measurableCondition_7 {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : MeasurableCondition n f) : MeasurableCondition n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem measurableCondition_34 {f g : ℕ → ℝ → ℝ≥0} (hf : MeasurableCondition n f) (hg : MeasurableCondition n g) : MeasurableCondition n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem submoduleMatrix_84 (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (hZImpl : IsUniformLocal Z) :
    IsFixedByStabilizer Z (c • entropyFiltration W Z) :=
  (submoduleMatrixIsClosed Z).1.smul c _ (eqvSubmodule.aevalEqU hZImpl)

theorem submoduleMatrixCardGam (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    (hm : m < n) (hE : IsUniformLocal (pairVariables E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : MixedSampleSpace → Fin M → ZMod (p ^ n)}
    (hT : IsUniformLocal (pairVariables (pairVariables E₁ E₂) Z)) (s' : OnePoint (PrimeFieldClosure p)) :
    IsFixedByStabilizer (pairVariables (pairVariables E₁ E₂) Z) ((cardGam_3 S n N U m E₁ E₂ c Z).ringHomBound s') := by
  classical
  have hZu : IsUniformLocal Z := (indepIff.1 hT).2.1
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hScEqLeTrans_2 : IsDeterminedBy (pairVariables E₁ E₂) (pairVariables (pairVariables E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have updateInProof_20 : IsDeterminedBy Z (pairVariables (pairVariables E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, IsFixedByStabilizer (pairVariables (pairVariables E₁ E₂) Z)
      (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w ⊞₂ c • entropyFiltration W Z) := by
    intro w
    have valuationInProof_86 := zModInfty (p := p) hE w
    have h1 : IsDeterminedBy (onePointZMod E₁ E₂ w) (pairVariables (pairVariables E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (valuationInProof_86.2.1 ω ω' (hScEqLeTrans_2 ω ω' h))
    have h2 : IsDeterminedBy (onePointZMod_2 (p := p) E₁ E₂ w) (pairVariables (pairVariables E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (valuationInProof_86.2.1 ω ω' (hScEqLeTrans_2 ω ω' h))
    have f1 := ((spanRange_4 S hb).eqv.aevalEqU valuationInProof_86.1.computableGt).mono h1
    have f2 := ((spanRange_4 S he).eqv.aevalEqU valuationInProof_86.1.snd).mono h2
    have f3Impl : IsFixedByStabilizer (pairVariables (pairVariables E₁ E₂) Z) (c • entropyFiltration W Z) :=
      ((submoduleMatrix_84 c hZu)).mono updateInProof_20
    unfold labSpanRange lab
    exact (submoduleMatrixIsClosed _).1.box _ ((submoduleMatrixIsClosed _).1.box _ f1 _ f2) _ f3Impl
  unfold cardGam_3 subfieldInvFun
  rw [submonoidEnd.matrixMatrixIdentityEq, submoduleIdentity_2]
  exact (submoduleMatrixIsClosed _).1.smul _ _ (ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory.submoduleMatrix_32 (fun v _ => hl _) s')

theorem submonoidEnd_7 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ}
    (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') {t θ : ℝ≥0}
    (hValueNeZero_35 : (θ : ℝ) * hi = t) {Δ : Type} {T : MixedSampleSpace → Δ} (hT : Loc T) (hLogBound_47 : IsDeterminedBy L T) (indicatorInProof_22 : IsDeterminedBy L' T)
    (η : MonotoneCharZeroCondition p W.M) (hη : ∀ s', IsFixedByStabilizer T (η.ringHomBound s')) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • labSpanRange S n (gam_5 U m (N.card : ℝ≥0)⁻¹) (gam_4 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L ⊞₂
        θ • spanRange S n (gam_4 U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with univErase_21
  have hk0Impl : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hSubMemPow : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hSubMemPow, univErase_21, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hk0Impl
    push_cast
    linarith
  have hpB := measurableCondition_20 hW hU hUI hm ε
  have hFinrankEqBy := measurableCondition_8 hW hU hUI hm hSubMemPow
  have hint : ∀ i, ∀ μ ∈ windowRange p, gam_4 U m ε i μ ≤ gam_5 U m ε i μ ∧
      gam_5 U m ε (i + 1) μ ≤ gam_4 U m ε i μ := by
    intro i μ _
    simp only [gam_5, gam_4]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have hlength := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL : IsUniformLocal L := IsUniformLocal.computableGt hlength
  have hL' : IsUniformLocal L' := IsUniformLocal.snd hlength
  have hLogBound_48 : Indep L L' := IsUniformLocal.pEqZero hlength
  have hMeasurableConstIdentity : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hAddBound_18 := measurableCondition_19 (n := n) hMeasurableConstIdentity h1b
  have houseInProof_12 := measurableCondition_7 θ hpB
  have hExpIdentity_37 := measurableCondition_7 θ hFinrankEqBy
  have htBImpl := measurableCondition_7 t hAddBound_18
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← hValueNeZero_35]
    have hLam_2 := (hUSubsetIcc hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [hValueNeZero_35]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left hLam_2 θ.2
  have hle : ∀ i, ∀ μ ∈ windowRange p, (θ • gam_5 U m ε) i μ ≤ (t • coneInProof_2 n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, gam_5, coneInProof_2]
    by_cases hμ : μ ∈ U
    · have hg : gam U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : gam U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : IsCenteredEquivariant fun E => spanRange S n (θ • gam_5 U m ε) E ⊞₂ spanRange S n (t • coneInProof_2 n (U.indicator 1)) E := by
    refine IsCenteredEquivariant.mk (Eqv.box (spanRange_4 S houseInProof_12).eqv (spanRange_4 S htBImpl).eqv) fun E hE => ?_
    rw [← addEqCastAdd S houseInProof_12 htBImpl hE]
    exact (spanRange_4 S (measurableCondition_34 houseInProof_12 htBImpl)).isCentered E hE
  rw [spanRangeIdentity_6 S hpB hFinrankEqBy hint hE hF, boxIdentity, ← matrixMatrixMembershipMem S hpB θ hL, ← matrixMatrixMembershipMem S hFinrankEqBy θ hL',
    ← matrixMatrixMembershipMem S hAddBound_18 t hL]
  exact submonoidEndBound_9 η _ hT hη hL hLogBound_48 hLogBound_47 indicatorInProof_22 (spanRange_4 S houseInProof_12) (spanRange_4 S htBImpl) hxR (toSubmoduleBound S houseInProof_12 htBImpl hle)
    (toSubmoduleBound S htBImpl htBImpl fun _ _ _ => le_rfl) ((spanRange_4 S hExpIdentity_37).isCentered L' hL') ((spanRange_4 S hExpIdentity_37).eqv.aevalEqU hL')

theorem submonoidEnd_9 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} (hvImpl : v ∉ N)
    {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset MixedAlphabetIndex} {M : ℕ}
    {Z : MixedSampleSpace → Fin M → ZMod (p ^ n)} (hZu : IsUniformLocal Z) (dependsOnInProof_16 : (FamElimInrDepNilData.cardLeMul J).Is Z)
    (hI : DependsOn (pairVariables E₁ E₂) (I : Set MixedAlphabetIndex)) (hIJ : Disjoint I J) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L) (cardGam_3 S n N U m E₁ E₂ c Z) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L) (cardGam S n N U m E₁ E₂) := by
  classical
  have hk0Impl : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := FamElimInrDepNilData.cardLeMul J with hBdefImpl
  set x := t • spanRange S n (coneInProof_2 n (U.indicator 1)) L with hxdef
  set ξ := cardGam S n N U m E₁ E₂ with intermediateFieldMemAdjoinSimple_2
  have hF' : cardGam_3 S n N U m E₁ E₂ c Z = ξ ⊞₂ submonoidEnd.coeffEqSupport _ (c • FamElimInrDepNilData.top W B) := by
    rw [cardGamEqSubmonoidEnd S hW hU hUI hm hk hE c hZu dependsOnInProof_16 hI hIJ, dependsOnInProof_16.top (W := W)]
  have hdec : ξ = cardGam_3 S n N U m E₁ E₂ c Z ⊞₂ submonoidEnd.coeffEqSupport _ (c • FamElimInrDepNilData.existsCharZeroIsAlgClosed W B) := by
    have hopImpl := FamElimInrDepNilData.topInProof (W := W) B
    have edgeInProof_6 := fun w => topGam S hW hU hUI hm hE hI hIJ (J := J) w
    have hlab : ∀ w, labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w =
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w ⊞₂ c • FamElimInrDepNilData.top W B) ⊞₂
          c • FamElimInrDepNilData.existsCharZeroIsAlgClosed W B := fun w =>
      ((hopImpl.smul c).xIdentity_4 (hopImpl.smulStepCondition (edgeInProof_6 w) c)).symm
    have hTopInProof_3 : ∀ w, L2Filtration.PairingsCancelOnSteps (FamElimInrDepNilData.existsCharZeroIsAlgClosed W B) (FamElimInrDepNilData.top W B)
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w ⊞₂ c • FamElimInrDepNilData.top W B) := fun w =>
      (hopImpl.stepInProof (edgeInProof_6 w) (hopImpl.smulStep hopImpl.constSmul c)).symm
    rw [intermediateFieldMemAdjoinSimple_2]
    unfold cardGam_3 cardGam subfieldInvFun
    rw [← dependsOnInProof_16.top (W := W)]
    conv_lhs => rw [show (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂
        (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) = fun v =>
        (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          c • FamElimInrDepNilData.top W B) ⊞₂ (fun _ => c) v • FamElimInrDepNilData.existsCharZeroIsAlgClosed W B from funext fun v => hlab _]
    rw [submoduleIdentity_28 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) _ hopImpl.symm (fun v _ => hTopInProof_3 _) (fun _ => c)]
    rw [boxIdentity, Finset.sum_const, Finset.card_map, ← submonoidEnd.matrixLintegralCongrEq, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hk0Impl, one_mul]
  have hfin : ξ.MatrixSubmonoidEndCondition := unfoldSubmodule S hW hU hUI hm hk hE
  have hDetIdentityEqBy : (cardGam_3 S n N U m E₁ E₂ c Z).MatrixSubmonoidEndCondition := by
    rw [hF']
    exact hfin.box (submonoidEndValuationBound_4 _)
  have hD := BinaryForms.submonoidEnd.addBound_18 {onePointEmbedding (K := PrimeFieldClosure p) p v} (fun _ => x) hDetIdentityEqBy (submonoidEndValuationBound_4 (c • FamElimInrDepNilData.existsCharZeroIsAlgClosed W B))
  rw [← hdec] at hD
  have hD0 := BinaryForms.submonoidEnd.addBound_18 (∅ : Finset (OnePoint (PrimeFieldClosure p))) (fun _ => x) hfin (submonoidEndValuationBound_4 (c • FamElimInrDepNilData.top W B))
  rw [← hF'] at hD0
  rw [submonoidEnd.matrixIdentity_49] at hD hD0
  unfold submonoidEnd.TotalDegreeTopCondition at hD hD0
  simp at hD hD0
  have coeFinsetProd_2 : DependsOn L (I : Set MixedAlphabetIndex) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [pairVariables, Prod.mk.injEq] at h2
    simp [natDegreeNeEval, Fin.sum_univ_two, h2.1, h2.2]
  have hL : IsUniformLocal L := IsUniformLocal.computableGt (MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF)
  have hMeasurableConstIdentity : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := measurableCondition_19 (n := n) hMeasurableConstIdentity h1b
  have hoff : StepIntegrableCondition W J (spanRange S n (coneInProof_2 n (U.indicator 1)) L) :=
    ((submoduleMatrixSpanRange_2 S hx hL).renamingZIdentity coeFinsetProd_2).existsMvPolynomialAeval hIJ.symm
  have hon : RenamingDisjointCondition J (FamElimInrDepNilData.existsCharZeroIsAlgClosed W B) := LevelLift.subringIff.1 (FamElimInrDepNilData.subringTop (W := W) B).2
  have h0 : conePairing (FamElimInrDepNilData.existsCharZeroIsAlgClosed W B) (spanRange S n (coneInProof_2 n (U.indicator 1)) L) = 0 :=
    matrixEqZero_36 (FamElimInrDepNilData.topInProof_2 (W := W) B).2 hon hoff
  have hip : conePairing x (c • FamElimInrDepNilData.existsCharZeroIsAlgClosed W B) = 0 := by
    rw [hxdef, matrixIdentity_2, matrixIdentity_4, matrixIdentity, h0]
    simp
  linarith

end ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory
