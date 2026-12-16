module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod

public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.ProjectiveLineCones.LamLow
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.ProjectiveLineCones.MatrixNonneg
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Shift
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PointHyperplaneModels.ModelConstruction.LeComapMapLe
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DistLeMass
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FinsuppEqAdd
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.HUIoo
public import P.ResidueGeometry.FiltrationSystems.ElimInr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.NatCastApplyNsmulLeNsmulLeftTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}


theorem rangeImageSubring {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (ι : ℕ ↪ ℕ) (w : SpecAlgebraicClosureCarrier) :
    (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subringInProof_3 (coneRev S 1 a (submoduleZMod_53 ι r) w) := by
  have hfix := submoduleMatrix_22 S ha (IsOpenIsDenseTheory.subgroupZModFinrankIdentity (p := p) (ι := ι) (r := r)) w
  have hDepPos_3 : DependsOn (submoduleZMod_53 (p := p) ι r) ((coordIndices (p ^ (0 + 1)) ι (r + 1) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro x y h
    funext l
    exact dependsOnSubmoduleSubfield (m := 0) (l := (l : ℕ)) (I := coordIndices (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact LevelLift.subringIff.2 (hfix.renamingZIdentity hDepPos_3)

theorem zMod_8 {a b : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (hb : MeasurableConditionCondition 1 b) (ι : ℕ ↪ ℕ) (w : SpecAlgebraicClosureCarrier) {y : W.M.F}
    (hy : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W y) :
    coneRev S 1 (a + b) (submoduleZMod_53 ι r) w ⊞₂ y = coneRev S 1 a (submoduleZMod_53 ι r) w ⊞₂ (coneRev S 1 b (submoduleZMod_53 ι r) w ⊞₂ y) := by
  have hZImpl : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity (p := p) (ι := ι) (r := r)
  have hsmImpl : ∀ (c : ℝ≥0) (t : FinSignTypeAttributeData r), MeasurableConditionCondition 1 t → MeasurableConditionCondition 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : FinSignTypeAttributeData r, MeasurableConditionCondition 1 c ∧ z = coneRev S 1 c (submoduleZMod_53 ι r) w}
  have hK : SmulBoxSpanDisjointUnionRightData K := by
    refine ⟨⟨0 • a, hsmImpl 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [coneRevEq S ha 0 hZImpl w, RadialMetricAction.valueEqZero_3]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, hsmImpl c t ht, (coneRevEq S ht c hZImpl w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have httImpl : MeasurableConditionCondition 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨h1Impl, ⟨B', hB'⟩, h3Impl, h4Impl⟩ := ht' i
        refine ⟨fun m => (h1 m).add (h1Impl m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (h3Impl m μ)
        · simp only [Pi.add_apply, h4 m hm, h4Impl m hm, add_zero]
      exact ⟨t + t', httImpl, (addIdentity_40 S ht ht' hZImpl w).symm⟩
  have hN : ∀ x ∈ K, IsPolarToInvariants x ∧ (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subringInProof_3 x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨matrixCondition_10 S ht hZImpl w, rangeImageSubring S ht ι w⟩
  have h0 : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W (0 : W.M.F) := (FamElimInrDepNilData.isClosedInProof_4 _).1.zero
  have h := (distIdentity_23 hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [boxEqTop, xIdentity] at h
  rw [addIdentity_40 S ha hb hZImpl w, h]

theorem coneIdentity_51 (f f' g g' : ℝ → ℝ≥0) :
    artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (f + f')) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (g + g')) =
      artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 f) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 g) + artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 f') (ZeroFreeHalfPlane.Cone.coneInProof_2 1 g') := by
  funext i j μ
  simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem coneInProof_26 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : MeasurableConditionCondition 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 f) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 g)) := by
  obtain ⟨FInProof, hBf⟩ := hfb
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * FInProof + KerIsOfFinAddOrderRangeKerData, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2, hm']

omit [Fact p.Prime] in
theorem addApplySmulApply (ω c : ℕ → ℝ → ℝ≥0) : UnivFilterCondition_2 p (artinLSeries_15 r ω c) := by
  intro i j μ _
  simp only [artinLSeries_15, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem measurableGeGam {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • gam (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • gam (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (gam (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, gam (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [gam, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [gam, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • gam (U k)) = fun μ => ∑ k ∈ T, (a k • gam (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem gamEqZero_9 {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • gam (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have hFinsuppIdentity : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [gam, Set.indicator_of_notMem hFinsuppIdentity]

def coneGam_7 (r : ℕ) (U : Set ℝ) : FinSignTypeAttributeData r := fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)

omit [W.IsDense] in
theorem coneGam_6 (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p) :
    MeasurableConditionCondition 1 (coneGam_7 r U) := fun _ =>
  ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem coneEqWittVector_2 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ windowRange p)
    (hok : SubringLamCondition p (gam U) lam) (ι : ℕ ↪ ℕ) :
    ZeroFreeHalfPlane.Cone.lNeCard S 1 (coneGam_7 r U) (submoduleZMod_53 ι r) = S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
  rw [ArithmeticProofFramework.PrimePowerModules.IioEqRangeMapValEmbeddingUnivTheory.lowEqAdd, S.wittVectorIdentity_6 hok.pf (fun _ => le_rfl)]
  simp only [ZeroFreeHalfPlane.Cone.lNeCard, PrimePowerFiltrationSystem.fderivEqZero_2]
  refine spanIdentity fun α _ => ?_
  have hc : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by simpa using ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 (p := p) hUI 1
  have hf : (fun ω => submoduleZMod_53 ι r ω α) = isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p 0) (α : ℕ)) := by
    funext ω
    simp only [submoduleZMod_53, IsDenseAtTopTheory.finrankLeTotalDegree]
  rw [hf]
  simp [ZeroFreeHalfPlane.spanRange, ZeroFreeHalfPlane.Cone.coneInProof_2, hc, coneGam_7]

omit [W.IsDense] [Fact p.Prime] in
theorem gamIdentity_37 (U : Set ℝ) (δ σ : ℝ≥0) :
    coneGam_3 r U δ σ = δ • coneInProof_6 r 1 (gam U) + (σ - δ * (r : ℝ≥0) / 2) • coneGam_7 r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [coneGam_3, coneInProof_6, coneGam_7, ZeroFreeHalfPlane.Cone.coneInProof_2, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [coneGam_3, coneInProof_6, coneGam_7, ZeroFreeHalfPlane.Cone.coneInProof_2, hj]

theorem submoduleZModEqGam (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    (hok : SubringLamCondition p (gam U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : SpecAlgebraicClosureCarrier) :
    coneRev S 1 (coneGam_3 r U δ σ) (submoduleZMod_53 ι r) w =
      δ • coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
  have hU := IsOpenIsDenseTheory.coneGam (r := r) hW hUo hUI
  have hK := coneGam_6 (r := r) hW hUo hUI
  have hZImpl : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity
  have hGamIdentity_2 : MeasurableConditionCondition 1 (δ • coneInProof_6 r 1 (gam U)) := fun i => ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 _ (hU i)
  have hcKImpl : MeasurableConditionCondition 1 ((σ - δ * (r : ℝ≥0) / 2) • coneGam_7 r U) := fun i => ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 _ (hK i)
  rw [gamIdentity_37, addIdentity_40 S hGamIdentity_2 hcKImpl hZImpl, coneRevEq S hU _ hZImpl, coneRevEq S hK _ hZImpl,
    coneIdentity_7 S hK (fun _ => rfl) hZImpl, coneEqWittVector_2 S hUI hok]

theorem gamIdentityConeGam (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (δ σ : ℝ≥0) :
    MeasurableConditionCondition 1 (coneGam_3 r U δ σ) := by
  rw [gamIdentity_37]
  intro i
  have hU := IsOpenIsDenseTheory.coneGam (r := r) hW hUo hUI i
  have hK := coneGam_6 (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_34 (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 _ hU) (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 _ hK)

omit [Fact p.Prime] in
theorem gamLeP {U : Set ℝ} (hUI : U ⊆ windowRange p) (μ : ℝ) : (gam U μ : ℝ) ≤ p := by
  unfold gam
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem gamEqZero_4 {U : Set ℝ} (hUI : U ⊆ windowRange p) {μ : ℝ} (h : μ ∉ windowRange p) : gam U μ = 0 := by
  unfold gam
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem integrableGtGam_2 {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p) :
    Integrable (fun μ => (gam U μ : ℝ) ^ 2) (logMeasure p) := by
  have : IsFiniteMeasure (logMeasure p) := PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure
  have hm : Measurable (fun μ => (gam U μ : ℝ) ^ 2) := by
    unfold gam
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (gamLeP hUI μ) 2

theorem addEqMatrixZMod_3 {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * ProjectiveLineCones.matrixZMod r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [ProjectiveLineCones.matrixZMod, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem matrixZModIdentity_41 {U : Set ℝ} (hUI : U ⊆ windowRange p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    coneInProof_3 p 1 (coneGam_3 r U δ σ) (coneGam_3 r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * ProjectiveLineCones.matrixZMod r i + σ) ^ 2 * ∫ μ in windowRange p, (gam U μ : ℝ) ^ 2 ∂logMeasure p := by
  unfold coneInProof_3
  refine Finset.sum_congr rfl fun i _ => ?_
  have hCutEqMin : ZeroFreeHalfPlane.aevalEqRange p (coneGam_3 r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • gam U := by
    funext μ
    unfold ZeroFreeHalfPlane.aevalEqRange coneGam_3 ZeroFreeHalfPlane.Cone.coneInProof_2
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ windowRange p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [gamEqZero_4 hUI hμ]
  simp only [ZeroFreeHalfPlane.Cone.cardEqT, Finset.sum_range_one]
  rw [hCutEqMin]
  unfold weightInner
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [gamEqZero_4 hUI hμ]),
    ← addEqMatrixZMod_3 h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem mulLeSum_4 (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    onePointZMod_7 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := sumBound_6 N a
  calc onePointZMod_7 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem valueEqZero_1395 (N : Finset (OnePoint (ZMod p))) : onePointZMod_7 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((sumBound_6 N _).trans (by simp)) zero_le

theorem coneEqMatrixZMod {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ windowRange p) :
    ∑ i : Fin (r + 1), ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k))) 0 μ : ℝ) *
        ProjectiveLineCones.matrixZMod r i + ∑ v ∈ N, (((ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k))) 0 μ : ℝ) +
          r * ((ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((onePointZMod_7 N (fun v => a v k) : ℝ) * ProjectiveLineCones.matrixZMod r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (gam (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [ZeroFreeHalfPlane.Cone.toNNRealInProof_5, ZeroFreeHalfPlane.Cone.coneInProof_2, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨mvPolynomialInProof, hk0Impl⟩ := h
    have hg : ∀ k, gam (U k) μ = if k = mvPolynomialInProof then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold gam
        rw [Set.indicator_of_mem hk0Impl]
      · unfold gam
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' hk0Impl) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v mvPolynomialInProof * μ.toNNReal / μ.toNNReal) = fun v => a v mvPolynomialInProof := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single mvPolynomialInProof (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ mvPolynomialInProof) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v mvPolynomialInProof : ℝ) * μ.toNNReal + r * ((a v mvPolynomialInProof : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v mvPolynomialInProof : ℝ) + r * (a v mvPolynomialInProof : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, gam (U k) μ = 0 := fun k => by
      unfold gam
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, valueEqZero_1395, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem sumLeBound {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, coneInProof_3 p 1 (coneGam_3 r (U k) (onePointZMod_7 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (coneGam_3 r (U k) (onePointZMod_7 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k)))
        (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k))) 0 := by
  classical
  have hIooIdentity : MeasurableSet (windowRange p) := ZeroFreeHalfPlane.Cone.measurableSetInProof
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (gam (U k) μ : ℝ) ^ 2) ((logMeasure p).restrict (windowRange p)) :=
    fun k c => ((integrableGtGam_2 (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun hIooIdentity (fun μ hμ => coneEqMatrixZMod U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixZModIdentity_41 (hU k).2 (mulLeSum_4 N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end ArtinLSeries.NatCastApplyNsmulLeNsmulLeftTheory
