module

public import P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LeCoeToNNRealMeasurableFst
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {G : Type} [Group G]
def valuationPrimes {I : Type} (𝒰 : Ultrafilter I) {N : I → FiniteMassSubmoduleSystem.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε
structure LieFinrankCondition {I : Type} (𝒰 : Ultrafilter I) (N : I → FiniteMassSubmoduleSystem.{0} K) (Ω : FiniteMassSubmoduleSystem.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  idealInclusionIdentity_2 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  idealInclusionIdentity : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  idealInclusionIdentity_4 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  idealInclusionIdentity_6 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).comap t) = (cls κ S).comap t
  idealInclusionEqTop : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  idealInclusionIdentity_3 : ∀ ι [Fintype ι] S, FiniteMassSubmoduleSystem.rank (cls ι S) = ultralimit 𝒰 fun i => FiniteMassSubmoduleSystem.rank (S i)
  lim : (∀ i, (N i).F) → Ω.F
  stepEqIio : ∀ x, valuationPrimes 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → FiniteMassSubmoduleSystem.{0} K} {M Ω Ω' : FiniteMassSubmoduleSystem.{0} K}
private theorem appEqRel {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem existsSubGtCls (𝒰 : Ultrafilter I) (N : I → FiniteMassSubmoduleSystem.{0} K) (h : ∀ i, (N i).mass = 1) :
    ∃ Ω, Nonempty (LieFinrankCondition 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FiniteMassSubmoduleSystem.subGt 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.idealInclusion, fun ι _ => V.surjectiveComap, fun ι _ => V.idealInclusionIdentity_2,
    fun ι _ => V.idealInclusionIdentity, V.idealInclusionIdentity_4, V.idealInclusionIdentity_6, fun ι _ => V.idealInclusionEqTop, fun ι _ => V.idealInclusionIdentity_3, V.mvPolynomialIffHyperfilter,
    fun _ hx => (V.subInProof_35 Unit).stepEqIio hx⟩⟩⟩
namespace LieFinrankCondition
variable (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1)
theorem clsEqBot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.idealInclusionIdentity_4 (0 : Matrix ι ι K) fun _ => ⊤
private theorem appEqCls_2 : ∃ φ : (SubmoduleSystem.productSubmodules fun i => (N i).toSubmoduleSystem).Hom Ω.toSubmoduleSystem,
    ∀ ι [Fintype ι] S, φ.app ι (SubmoduleSystem.productSubmodulesSub S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (SubmoduleSystem.subInProof_52 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (SubmoduleSystem.sIdentity_10 S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := SubmoduleSystem.bijectiveSub.2 A
    try obtain ⟨T, rfl⟩ := SubmoduleSystem.bijectiveSub.2 B
  · simp only [← SubmoduleSystem.mapSupSubEq, SubmoduleSystem.sIdentity_10]; exact U.idealInclusionIdentity ι S T
  · simp only [← SubmoduleSystem.mapInfSubEq, SubmoduleSystem.sIdentity_10]; exact U.idealInclusionIdentity_2 ι S T
  · simp only [← SubmoduleSystem.subEqTop_8, SubmoduleSystem.sIdentity_10]; exact U.idealInclusionEqTop ι
  · simp only [← SubmoduleSystem.subEqBot_11, SubmoduleSystem.sIdentity_10]; exact U.clsEqBot ι
  · show U.cls _ (SubmoduleSystem.subInProof_52 _) = (U.cls _ (SubmoduleSystem.subInProof_52 _)).map t
    simpa only [← SubmoduleSystem.subTheoreGt, SubmoduleSystem.sIdentity_10] using U.idealInclusionIdentity_4 t S
  · show U.cls _ (SubmoduleSystem.subInProof_52 _) = (U.cls _ (SubmoduleSystem.subInProof_52 _)).comap t
    simpa only [← SubmoduleSystem.comapSubmoduleIdentity_9, SubmoduleSystem.sIdentity_10] using U.idealInclusionIdentity_6 t S
include h in
theorem limIdentity_8 : ∃ V : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 N Ω, (∀ ι [Fintype ι] S, V.idealInclusion S = U.cls ι S) ∧
    ∀ x, valuationPrimes 𝒰 x → V.mvPolynomialIffHyperfilter x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.appEqCls_2
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = SubmoduleSystem.productSubmodulesSub S := SubmoduleSystem.Sub.ext fun x => (hA x).trans SubmoduleSystem.iffSubmoduleMemIInf_2.symm
    rw [hφ]; exact U.idealInclusionIdentity_3 ι S
  · refine L2Filtration.ext (funext fun t => ?_)
    rw [CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio _ hx, U.stepEqIio x hx]
    simp only [FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.clsEqIdealInclusion, FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.idealInclusion, hφ]
include U h
theorem eNNRealLeMetric : Ω.mass = 1 :=
  let ⟨V, _⟩ := U.limIdentity_8 h
  tendsto_nhds_unique V.tendstoGtLam_4 (by simp only [h]; exact tendsto_const_nhds)
theorem tendstoGtLim {x y} (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) :
    Tendsto (fun i => conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  rw [← hV x hx, ← hV y hy]; exact CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtLim _ hx hy
theorem tendstoGtDist {x y} (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  rw [← hV x hx, ← hV y hy]; exact CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtDist _ hx hy
theorem tendstoGtLim_2 {x} (hx : valuationPrimes 𝒰 x) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 (U.lim x).firstMoment) := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  rw [← hV x hx]; exact CompleteRankLattice.UltrafilterSubmoduleSystemProduct.tendstoGtLim_2 _ hx
theorem limIdentity {x y} (hx : valuationPrimes 𝒰 x) (hy : valuationPrimes 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  obtain ⟨hb, e⟩ := (V.subInProof_35 Unit).limIdentity hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem limIdentity_2 (t : ℝ≥0) {x} (hx : valuationPrimes 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  obtain ⟨hs, e⟩ := (V.subInProof_35 Unit).limIdentity_2 hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem limIdentity_7 (A : ℝ≥0) {x} (hx : valuationPrimes 𝒰 x) :
    U.lim (fun i => (x i).truncate A) = (U.lim x).truncate A := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  have hc : valuationPrimes 𝒰 fun i => (x i).truncate A :=
    AemeasurableMeasurableFstTheory.FilterDistCondition.lowLeRfl (.of_forall fun i => L2Filtration.lowIteEqLeft _ A)
  rw [← hV x hx, ← hV _ hc]; exact CompleteRankLattice.UltrafilterSubmoduleSystemProduct.limIdentity_7 _ hx A
private theorem valuationPrimesEqLim_4 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, valuationPrimes 𝒰 (x n)) (n : ℕ) :
    valuationPrimes 𝒰 (fun i => distLimUnder (fun k => x k i) n) ∧
      U.lim (fun i => distLimUnder (fun k => x k i) n) = distLimUnder (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.limIdentity_8 h
  have existsSubalgebraIsAlgebraic (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : valuationPrimes 𝒰 y) : valuationPrimes 𝒰 fun i => c • y i :=
    ((V.subInProof_35 Unit).limIdentity_2 hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [distLimUnder, toNNRealIdentity_2 _ _ ht]
    have ha := existsSubalgebraIsAlgebraic (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := existsSubalgebraIsAlgebraic (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.subInProof_35 Unit).limIdentity ha hb).1, ?_⟩
    rw [U.limIdentity h ha hb, U.limIdentity_2 h _ ih.1, U.limIdentity_2 h _ (hx _), ih.2]
theorem valuationPrimesEqLim {x : ℕ → ∀ i, (N i).F} (hx : valuationPrimes 𝒰 (x 0)) (he : ∀ i, IsometryEquivCondition fun n => x n i)
    (hl : ∀ n i, (x n i).rankMeasure = (x 0 i).rankMeasure) (heImpl : IsometryEquivCondition fun n => U.lim (x n)) :
    valuationPrimes 𝒰 (fun i => trdegEqCardinal fun n => x n i) ∧
      U.lim (fun i => trdegEqCardinal fun n => x n i) = trdegEqCardinal fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.limIdentity_8 h
  have hxn n : valuationPrimes 𝒰 (x n) := L2Filtration.FilterDistCondition.valuationToNNRealCoe hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), radius (x 0 i) ^ 2 < B :=
    ⟨_, (((V.subInProof_35 Unit).tendstoGtLam hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have isOpenMemTarget n : ∀ᶠ i in (𝒰 : Filter I),
      dist (trdegEqCardinal fun k => x k i) (distLimUnder (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).distBound_148 n).trans ?_))
    gcongr
    exact (((he i).distEqPow_5 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : valuationPrimes 𝒰 fun i => trdegEqCardinal fun k => x k i := L2Filtration.FilterDistCondition.rootFilter fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.valuationPrimesEqLim_4 h hxn n).1, (isOpenMemTarget n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) heImpl.tendstoGtAtTop_5⟩
  rw [← (U.valuationPrimesEqLim_4 h hxn n).2, dist_comm]
  exact le_of_tendsto (U.tendstoGtDist h hT (U.valuationPrimesEqLim_4 h hxn n).1) (isOpenMemTarget n)
theorem subEqApp (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, Action (Γ i) (N i)) :
    ∃ a : Action G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.limIdentity_8 h
  obtain ⟨B, hB⟩ := V.subEqApp fun i => (⟨(b i).toAction, (b i).rank_hom_app⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.logLeNatAbs (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.surjectiveComap A
    simp only [hB]
    exact V.clsIdentity (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.idealInclusion T = (B.hom (π g)).app ι (V.idealInclusion S); rw [hB]
    exact V.clsIdentity ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem clsIdentity_2 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FiniteMassSubmoduleSystem.LaxHom M (N i)) :
    ∃ D : FiniteMassSubmoduleSystem.LaxHom M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).app ι S) → D.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).mapFiltration x) →
        valuationPrimes 𝒰 y ∧ D.mapFiltration x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.limIdentity_8 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    appEqRel s fun i hi => (d i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.idealInclusion X = V.idealInclusion Y := fun e => V.clsIdentity (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.idealInclusion X ≤ V.idealInclusion Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.monotoneIdealInclusion inf_le_right)
  let D : FiniteMassSubmoduleSystem.LaxHom M Ω := ⟨fun ι _ => ⟨fun A => V.idealInclusion (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).app ι).mono e⟩,
    fun ι _ A => by
      show FiniteMassSubmoduleSystem.rank (V.idealInclusion _) = _
      rw [V.idealInclusionIdentity_3, tendstoGtIdentity (g := fun _ => FiniteMassSubmoduleSystem.rank A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg FiniteMassSubmoduleSystem.rank (hF _ _ _ _ hi)).trans ((d i hi).rank_app ι A) :)), tendstoGtEqC],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).app_top ι).trans V.idealInclusionEqTop,
    fun t A => by
      show (V.idealInclusion _).map t ≤ V.idealInclusion _
      rw [← V.idealInclusionIdentity_4]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.idealInclusion _ ≤ (V.idealInclusion _).comap t
      rw [← V.idealInclusionIdentity_6]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.idealInclusion _ = (V.idealInclusion _).directSum (V.idealInclusion _)
      rw [← V.idealInclusionIdentity_12]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).app_directSum]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : valuationPrimes 𝒰 y := L2Filtration.FilterDistCondition.boxLimIdentity (μ := x.rankMeasure)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ matrixAntisymmEq_2 _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine L2Filtration.ext (funext fun a => ?_)
  rw [CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio _ ht, (D.mapFiltration x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem toRingHomEqAlgebraMap (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubmoduleSystem.Hom (N i).toSubmoduleSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N i) ((φ i hi).app ι S) = FiniteMassSubmoduleSystem.rank S) :
    ∃ Φ : M.toSubmoduleSystem.Hom Ω.toSubmoduleSystem, ∀ ι [Fintype ι] (S : M.Sub ι),
      FiniteMassSubmoduleSystem.rank (M := Ω) (Φ.app ι S) = FiniteMassSubmoduleSystem.rank S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.limIdentity_8 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    appEqRel s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.clsIdentity (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.idealInclusionIdentity ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.idealInclusionIdentity_2 ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.idealInclusionEqTop ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.clsEqBot ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).app_map t A).trans (U.idealInclusionIdentity_4 t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).app_comap t A).trans (U.idealInclusionIdentity_6 t _)⟩,
    fun ι _ S => ⟨(U.idealInclusionIdentity_3 ι _).trans ((tendstoGtIdentity (g := fun _ => FiniteMassSubmoduleSystem.rank S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg FiniteMassSubmoduleSystem.rank (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (tendstoGtEqC _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem limIdentity_10 (U' : LieFinrankCondition 𝒰 N' Ω') (d : ∀ i, FiniteMassSubmoduleSystem.LaxHom (N i) (N' i)) (D : FiniteMassSubmoduleSystem.LaxHom Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i))
    {x} (hx : valuationPrimes 𝒰 x) :
    D.mapFiltration (U.lim x) = U'.lim fun i => (d i).mapFiltration (x i) := by
  obtain ⟨V, hV, hl⟩ := U.limIdentity_8 h
  obtain ⟨V', hV', hl'⟩ := U'.limIdentity_8 fun i => (subAppEq_2 (d i)).trans (h i)
  have hy : valuationPrimes 𝒰 fun i => (d i).mapFiltration (x i) := L2Filtration.FilterDistCondition.valuationToNNRealCoe hx (.of_forall fun i => matrixAntisymmEq_2 _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.limIdentity_10 V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem limIdentity_11 (U' : LieFinrankCondition 𝒰 N' Ω') (d : ∀ i, FiniteMassSubmoduleSystem.LaxHom (N i) (N' i)) :
    ∃ D : FiniteMassSubmoduleSystem.LaxHom Ω Ω',
      (∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i)) ∧
      ∀ x, valuationPrimes 𝒰 x → D.mapFiltration (U.lim x) = U'.lim fun i => (d i).mapFiltration (x i) := by
  obtain ⟨V, hV, -⟩ := U.limIdentity_8 h
  obtain ⟨V', hV', -⟩ := U'.limIdentity_8 fun i => (subAppEq_2 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.clsIdentity_2 V' d
  have hD' : ∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.limIdentity_10 h U' d D hD' hx⟩
end LieFinrankCondition
theorem valuationPrimes.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass = 1) (hx : valuationPrimes 𝒰 x)
    (hy : valuationPrimes 𝒰 y) :
    valuationPrimes 𝒰 fun i => x i ⊞₂ y i := AemeasurableMeasurableFstTheory.FilterDistCondition.box hx hy
theorem valuationPrimes.const (x : M.F) : valuationPrimes 𝒰 (N := fun _ => M) fun _ => x :=
  L2Filtration.FilterDistCondition.boxLimIdentity (.of_forall fun _ => rfl)
theorem valuationPrimes.valuationToNNRealCoe {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : valuationPrimes 𝒰 x)
    (h : ∀ i, (y i).rankMeasure = (x i).rankMeasure) :
    valuationPrimes 𝒰 y := L2Filtration.FilterDistCondition.valuationToNNRealCoe hx (.of_forall h)

structure UltrafilterExtSrcClsData (𝒰 : Ultrafilter I) (S T : MetricSpaceCountablePolynomialDep K G) extends Ext S T where
  U : LieFinrankCondition 𝒰 (fun _ => S.src.M) T.src.M
  U' : LieFinrankCondition 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hAppEqCls : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hAppEqCls_2 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  grImpl : ∀ ι [Fintype ι] A, T.d.app ι (U.cls ι A) = U'.cls ι fun n => S.d.app ι (A n)
private theorem limIdentity_12 {O : FamIsClosedIInterData K G} {b : Action G Ω} (U : LieFinrankCondition 𝒰 (fun _ => O.M) Ω) (i : SubAppZModLeComapData O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.linearMapIff x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.limIdentity_8 fun _ => O.one
  refine .trans ?_ ((V.appGt (fun _ => (SubAppZModLeComapData.reflImpl O.a).valueNonnegPolynomialLe.toLaxHom) x).trans
    (hl _ (.const x)))
  exact L2Filtration.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem appEqCls (𝒰 : Ultrafilter I) (O : FamIsClosedIInterData K G) :
    ∃ (P : FamIsClosedIInterData K G) (U : LieFinrankCondition 𝒰 (fun _ => O.M) P.M) (i : SubAppZModLeComapData O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := existsSubGtCls 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.subEqApp (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.toRingHomEqAlgebraMap (fun _ => O.one) Set.univ univ_mem (fun _ _ => (SubAppZModLeComapData.reflImpl O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.eNNRealLeMetric fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem existsDiagAct (𝒰 : Ultrafilter I) (S : MetricSpaceCountablePolynomialDep K G) : ∃ T, Nonempty (UltrafilterExtSrcClsData 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := appEqCls 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := appEqCls 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.limIdentity_11 (fun _ => S.src.one) U' fun _ => S.d.toLaxHom
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.zMod_5 g ι (B n))
  · rw [limIdentity_12 U i hi, limIdentity_12 U' i' hi']
    exact hl _ (.const x)
namespace UltrafilterExtSrcClsData
variable {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T)
theorem limIdentity_6 (x) : E.i.linearMapIff x = E.U.lim fun _ => x :=
  limIdentity_12 E.U E.i E.hAppEqCls x
theorem limIdentity_4 (x) : E.i'.linearMapIff x = E.U'.lim fun _ => x :=
  limIdentity_12 E.U' E.i' E.hAppEqCls_2 x
theorem srcEqLim (g) {x} (hx : valuationPrimes 𝒰 x) :
    T.src.a.smul g (E.U.lim x) = E.U.lim fun n => S.src.a.smul g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.limIdentity_8 fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.smul g (x n)) (hx.valuationToNNRealCoe fun n => FiniteMassSubmoduleSystem.coneIdentity_3 _ _ (x n))]
  exact V.srcEqLim (b := ⟨T.src.a.toAction, T.src.a.rank_hom_app⟩) (fun _ => S.src.a.rank_hom_app g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem limIdentity_5 {x} (hx : valuationPrimes 𝒰 x) : T.d.linearMapIff (E.U.lim x) = E.U'.lim fun n => S.d.linearMapIff (x n) :=
  E.U.limIdentity_10 (fun _ => S.src.one) E.U' (fun _ => S.d.toLaxHom) T.d.toLaxHom E.grImpl hx
end UltrafilterExtSrcClsData

end ArithmeticProofFramework.ResidueGeometry
