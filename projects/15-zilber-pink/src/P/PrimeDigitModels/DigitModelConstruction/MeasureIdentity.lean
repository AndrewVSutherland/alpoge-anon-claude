module

public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.AevalIdentity

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle

import P.PrimeDigitModels.DigitModelConstruction.ExistsSub

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (matrixEqZero_7)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory (measureEqZero spanIdentity_16 expAddCircle addCircleLog)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (productUniformMeasure starIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

open Set in
private theorem measurableAevalIdentity_2 {p : ℕ} (c : ℝ) : Measurable (aevalIdentity_12 p c) := by
  unfold aevalIdentity_12
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem logbBound_2 {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem aevalIdentityMemIco_3 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : aevalIdentity_12 p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := logbBound_2 (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold aevalIdentity_12
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem aevalIdentityMemIco_4 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    aevalIdentity_12 p c μ ∈ Ico 1 (p : ℝ) :=
  aevalIdentityMemIco_3 (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem aevalIdentity_371 {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : IsBoundedWeight p γ) {c : ℝ}
    (hc : 0 < c) : IsBoundedWeight p (γ ∘ aevalIdentity_12 p c) := by
  refine ⟨hγ.1.comp (measurableAevalIdentity_2 c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, aevalIdentityMemIco_4 hc hμ, rfl⟩



private theorem matrixIdentity_661 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : SmulBoxMatrixInfixlData K)
    (hu : ∀ i ∈ s, u i ∈ K) (hvImpl : ∀ j ∈ t, v j ∈ K) :
    conePairing (boxSum s u) (boxSum t v) = ∑ i ∈ s, ∑ j ∈ t, conePairing (u i) (v j) := by
  rw [hK.matrixBound_2 (hK.spanMembership hu) hvImpl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [matrixIdentity, hK.matrixBound_2 (hvImpl j hj) hu]
  exact Finset.sum_congr rfl fun i _ => matrixIdentity _ _


open Set in
private theorem zModIdentity_206 {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, Set.ext fun i => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact ZMod.natCast_zmod_val c

open Set in
private theorem coordGt_5 {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (coordIndex p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : IsUniformLocal fun ω α => coordVar p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => coordIndex p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [coordVar]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => coordIndex p (n α)
  set T : (m : MixedAlphabetIndex) → Set (Fin (CoordinateAlphabet.size m)) :=
    fun m => {i | ∀ α, coordIndex p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have hsetImpl : {ω : MixedSampleSpace | (fun α => coordVar p (n α) ω) = c} = (S : Set MixedAlphabetIndex).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, coordVar, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (CoordinateAlphabet.size (coordIndex p (n α))))).toMeasure
      (T (coordIndex p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (coordIndex p (n α)) = {i : Fin (CoordinateAlphabet.size (coordIndex p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : CoordinateAlphabet.size (coordIndex p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := zModIdentity_206 hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => coordIndex p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [eventProbability, hsetImpl, Measure.real, productUniformMeasure, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem embeddingEqCoord_2 {p : ℕ} (k : ℕ) :
    linearForm p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = coordVar p k := by
  funext ω
  simp [linearForm]

open Set in
private theorem coordInProof_13 {p : ℕ} [Fact p.Prime] (k : ℕ) :
    IsUniformLocal (coordVar p k) := by
  rw [← embeddingEqCoord_2]
  exact DisjointLeftFactTheory.linearIndependentUniqueIffLinear _ (by simp)

open Set in
private theorem addCircle_2 {Γ : Type} [Fintype Γ] {Z Z' : MixedSampleSpace → Γ} (h : IsUniformLocal Z) (h' : IsUniformLocal Z') :
    SameLaw Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem logIdentity_128 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (aevalIdentity_12 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold aevalIdentity_12
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem icoMembership_3 {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem isClosedIdentity_4 {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x => f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
private def addSubgroupAddCircle {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x => a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
private theorem volumeIdentity_8 {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (hENNRealGt : ν univ = ENNReal.ofReal L) : ν = volume := by
  have hallImpl : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (addSubgroupAddCircle ν).zsmul_mem (show θ ∈ addSubgroupAddCircle ν from hν) n
    intro g
    have := (isClosedIdentity_4 ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨hallImpl⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, hENNRealGt] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurableInProof_20 {p : ℕ} : Measurable (DisjointLeftFactTheory.addCircleLog p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurableInProof_23 {p : ℕ} [Fact p.Prime] : Measurable (DisjointLeftFactTheory.expAddCircle p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem logMemIco_2 {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem expAddCircleEq_2 {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    DisjointLeftFactTheory.expAddCircle p (DisjointLeftFactTheory.addCircleLog p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (logMemIco_2 hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem mIdentity_32 {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (DisjointLeftFactTheory.addCircleLog p)).map (DisjointLeftFactTheory.expAddCircle p) = m := by
  rw [Measure.map_map measurableInProof_23 measurableInProof_20]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((icoMembership_3 hm).mono fun μ hμ => expAddCircleEq_2 hμ)

open Set in
private theorem aevalIdentityEqAdd_5 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    DisjointLeftFactTheory.addCircleLog p (aevalIdentity_12 p c μ) = DisjointLeftFactTheory.addCircleLog p c + DisjointLeftFactTheory.addCircleLog p μ := by
  show ((Real.log (aevalIdentity_12 p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [logIdentity_128 (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem measureEqVolume_4 {p : ℕ} [Fact p.Prime] :
    (logMeasure p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold logMeasure
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, logMemIco_2 hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

open Set in
private theorem measureEqVolume_3 {p : ℕ} [Fact p.Prime] : (logMeasure p).map (DisjointLeftFactTheory.addCircleLog p) = volume := by
  have h : DisjointLeftFactTheory.addCircleLog p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, measureEqVolume_4,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem denseRangeGt_2 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • DisjointLeftFactTheory.addCircleLog p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlpImpl : 0 < Real.log p := Real.log_pos hp1
  have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0Impl : 0 < k := by
    by_contra hk0Impl
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hk0Impl
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' hlpImpl.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using hk0Impl.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← Nat.cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set in
private theorem integralEqAevalIdentity {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
    {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ aevalIdentity_12 p √2) μ : ℝ) * (γ ∘ aevalIdentity_12 p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : DisjointLeftFactTheory.OrderDualCondition fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : DisjointLeftFactTheory.OrderDualCondition t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    DisjointLeftFactTheory.existsSub_3 (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : IsBoundedWeight p (γ ∘ aevalIdentity_12 p √2) := aevalIdentity_371 hγ (by positivity)
  have zetaInProof_5 : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ aevalIdentity_12 p √2) (Finsupp.single l 1) =
      D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (coordVar p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), embeddingEqCoord_2]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : FpSpace p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have hYIdentity_2 := WeightedProjectiveModel.matrixEqZero_7 (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [zetaInProof_5] at hYIdentity_2
  obtain ⟨K, hK, hmem, -⟩ := PrimeDigitModel.flat D (E := fun l : Fin 2 => coordVar p l)
    (coordGt_5 DisjointLeftFactTheory.injectiveGt_2 Fin.val_injective)
  have hsum : RadialMetricAction.conePairing (boxSum Finset.univ fun l : Fin 2 => D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (coordVar p l))
      (boxSum Finset.univ fun l : Fin 2 => D.weightedFiltration (γ ∘ aevalIdentity_12 p √2) (coordVar p l)) =
      2 * ∫ μ, ((γ ∘ aevalIdentity_12 p √2) μ : ℝ) * (γ ∘ aevalIdentity_12 p √2) μ ∂D.m := by
    rw [matrixIdentity_661 hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hYIdentity_2, RadialMetricAction.matrixIdentity _ (D.weightedFiltration _ (coordVar p 0)),
      PrimeDigitModel.lowIdentity D hγ' hγ' (coordInProof_13 _)]
    ring
  have e := (FiniteMassSubmoduleSystem.matrixIdentity_43 φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (FiniteMassSubmoduleSystem.matrixIdentity_43 ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, RadialMetricAction.matrixIdentity_9, PrimeDigitModel.lowIdentity D hγ hγ (coordInProof_13 _)] at e
  have htlImpl : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [htlImpl, Nat.cast_ofNat] at e
  have hs2Impl : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, hs2Impl]
  ring

set_option linter.unusedSectionVars false in
theorem PrimeDigitModel.existsSubalgebraAlgebraicIndependent (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → MixedSampleSpace → ZMod p} {E' : (Σ α, Fin (q α)) → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hEImpl : IsUniformLocal fun ω a => E' a ω) : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
        FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (E α) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := DisjointLeftFactTheory.injectiveGt_2 (p := p)
  obtain ⟨s, hs⟩ := DisjointLeftFactTheory.existsExistsInjectiveNatPair σ
  obtain ⟨t, ht⟩ := DisjointLeftFactTheory.existsExistsInjectiveNatPair ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := DisjointLeftFactTheory.existsSub_3 hq hs ht D
  obtain ⟨g, hg⟩ := conj' (coordGt_5 hnm (DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap hs)).1 hE.1
    (addCircle_2 (coordGt_5 hnm (DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (coordGt_5 hnm (DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap ht)).1 hEImpl.1
    (addCircle_2 (coordGt_5 hnm (DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap ht)) hEImpl)
  have hHyx : ∀ α, E α = moveVar g (coordVar p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have hLocIdentity_31 : ∀ a, E' a = moveVar g' (coordVar p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.rank_act g Unit _).trans (hφ S),
    fun S => (W.rank_act g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (coordInProof_13 _), hHyx]
  · change g' • FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, GaussianGeometry.arithmeticActionLeftMulMatrix, W.subgroupEquivNatAbsEq]
    congr 1
    refine (DisjointLeftFactTheory.spanIdentity_16 _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [hLocIdentity_31]
    exact D.eqv _ (aevalIdentity_371 γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (coordInProof_13 _)

open Set in
theorem mEqMeasure (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (aevalIdentity_12 p √2) = m) : m = logMeasure p := by
  have hinv : (m.map (DisjointLeftFactTheory.addCircleLog p)).map (DisjointLeftFactTheory.addCircleLog p √2 + ·) =
      m.map (DisjointLeftFactTheory.addCircleLog p) := by
    rw [Measure.map_map (measurable_const_add _) measurableInProof_20]
    conv_rhs => rw [← h]
    rw [Measure.map_map measurableInProof_20 (measurableAevalIdentity_2 _)]
    refine Measure.map_congr ((icoMembership_3 h0).mono fun μ hμ => ?_)
    exact (aevalIdentityEqAdd_5 (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have h1Impl : m.map (DisjointLeftFactTheory.addCircleLog p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurableInProof_20 MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := volumeIdentity_8 (denseRangeGt_2 hp) _ hinv h1Impl
  calc m = (m.map (DisjointLeftFactTheory.addCircleLog p)).map (DisjointLeftFactTheory.expAddCircle p) := (mIdentity_32 h0).symm
    _ = ((logMeasure p).map (DisjointLeftFactTheory.addCircleLog p)).map (DisjointLeftFactTheory.expAddCircle p) := by
      rw [hvol, measureEqVolume_3]
    _ = logMeasure p := mIdentity_32 DisjointLeftFactTheory.measureEqZero

open Set in
theorem PrimeDigitModel.measureIdentity_2 (D : PrimeDigitModel W) (hp : 3 ≤ p) : D.m = logMeasure p := by
  obtain ⟨hfin, hsupp, hENNRealGt⟩ := PrimeDigitModel.isFiniteMeasureEqReal D
  refine mEqMeasure hp D.m hsupp hENNRealGt ?_
  have matrixZMod_46 := measurableAevalIdentity_2 (p := p) √2
  ext A hA
  have hγ : IsBoundedWeight p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integralEqAevalIdentity D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ aevalIdentity_12 p √2 = (aevalIdentity_12 p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : aevalIdentity_12 p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (matrixZMod_46 hA)] at key
  rw [Measure.map_apply matrixZMod_46 hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
