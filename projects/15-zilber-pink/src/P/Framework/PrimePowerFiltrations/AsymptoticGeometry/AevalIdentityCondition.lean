module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.Field

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ThreeToNNReal

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem constMeasure : IsBoundedWeight p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem smulInProof_2 {γ : ℝ → NNReal} (c : NNReal) (hγ : IsBoundedWeight p γ) :
    IsBoundedWeight p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem linkInProof {γ γ' : ℝ → NNReal} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    IsBoundedWeight p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem tDistinct_4 (t : OnePoint (ZMod p)) : onePointZMod_15 t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem valueNeZero_5 (s : OnePoint (ZMod p)) : pointVector s ≠ 0 := by
  simpa using (linearIndependentZMod_5 (tDistinct_4 s).symm).ne_zero 0

private theorem addEqBox (B : WeightedProjectiveModel p M) {γ γ' : ℝ → NNReal} (hγ : IsBoundedWeight p γ)
    (hγ' : IsBoundedWeight p γ') (t : OnePoint (ZMod p)) :
    natDegreeNeEval B (γ + γ') t = ArithmeticProofFramework.RadialMetricAction.box (natDegreeNeEval B γ t) (natDegreeNeEval B γ' t) :=
  WeightedProjectiveModel.addIdentity_13 B hγ hγ' (valueNeZero_5 t)

private theorem smulApplyAddApplyEq (B : WeightedProjectiveModel p M) {γ : ℝ → NNReal} (hγ : IsBoundedWeight p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : natDegreeNeEval B (c • γ) t = c • natDegreeNeEval B γ t :=
  WeightedProjectiveModel.smulEq B hγ c (valueNeZero_5 t)

private theorem distBound_81 (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := distBound_8 p (Finset.map (onePointEmbedding p) N) (fun v => z (Function.invFun (onePointEmbedding p) v))
    (fun v => z' (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (onePointEmbedding p).injective _] at h
  exact h

private theorem memMapLeftInverseInvFun (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : ArithmeticProofFramework.L2Filtration.IsOpposite n n')
    (hz : ∀ v ∈ N, ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData n n' (z v)) : ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData n n' (fibZMod p N z s) := by
  refine (hn.iffStepAddComm).mp (onePointLab p _ _ _ hn fun v hvImpl => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvImpl
  rw [Function.leftInverse_invFun (onePointEmbedding p).injective u]
  exact (hn.iffStepAddComm).mpr (hz u hu)

private theorem boxIdentity_13 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : ArithmeticProofFramework.L2Filtration.IsOpposite n n')
    (hz : ∀ v ∈ N, ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData n n' (z v)) (c : NNReal) :
    fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (z v) (c • n)) s =
      ArithmeticProofFramework.RadialMetricAction.box (fibZMod p N z s) (((N.card : NNReal) * c) • n) := by
  have h := sumIdentity_6 p (Finset.map (onePointEmbedding p) N) (fun v => z (Function.invFun (onePointEmbedding p) v))
    (onePointEmbedding p s) hn (fun v hvImpl => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvImpl
      rw [Function.leftInverse_invFun (onePointEmbedding p).injective u]
      exact (hn.iffStepAddComm).mpr (hz u hu)) (fun _ => c)
  simpa [fibZMod, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem setoidGt_3 {B : WeightedProjectiveModel p M} {γ : ℝ → NNReal}
    (hγ : IsBoundedWeight p γ) {y : M.F} (hy : OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2 B γ y) :
    OnePointInftyCondition (fun v => OnePointMeasurableRealToNNRealTheory.setoidInProof B γ (Function.invFun (onePointEmbedding p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p u) = u :=
    Function.leftInverse_invFun (onePointEmbedding p).injective
  have h0 : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p))).symm
  have h1 : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (OnePoint.infty : OnePoint (PrimeFieldClosure p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact ElimInrCondition_2.setoidInProof_9 hγ hy h01Impl
  · exact ElimInrCondition_2.setoidInProof_9 hγ hy (OnePoint.coe_ne_infty _)
  · exact ElimInrCondition_2.setoidInProof_9 hγ hy (OnePoint.coe_ne_infty _)

private theorem boxIdentity_16 {B : WeightedProjectiveModel p M} {γ : ℝ → NNReal} (hγ : IsBoundedWeight p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2 B γ (y v))
    (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (ω • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v) (y v)) s =
      ArithmeticProofFramework.RadialMetricAction.box
        (ArithmeticProofFramework.RadialMetricAction.box ((((N.card : NNReal) * ω - onePointZMod_10 N ω) / 2) • OnePointMeasurableRealToNNRealTheory.V B γ)
          (onePointZMod_10 N ω • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ (existsMatrixTrace N ω s)))
        (fibZMod p N y s) := by
  have hRev : ArithmeticProofFramework.L2Filtration.IsOpposite (OnePointMeasurableRealToNNRealTheory.V B γ) (OnePointMeasurableRealToNNRealTheory.V' B γ) :=
    zeroNeOneSub B hγ
  have hValueNeZero_21 : ∀ v, ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData (OnePointMeasurableRealToNNRealTheory.V B γ) (OnePointMeasurableRealToNNRealTheory.V' B γ)
      (OnePointMeasurableRealToNNRealTheory.setoidInProof B γ v) := fun v => (setoidInProof_7 B hγ hγ v).1
  have hparImpl : ∀ v ∈ N, ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData (OnePointMeasurableRealToNNRealTheory.V B γ) (OnePointMeasurableRealToNNRealTheory.V' B γ) (y v) :=
    fun v hvImpl => ElimInrCondition_2.setoidInProof_7 hγ (hy v hvImpl)
  have hlinImpl : ∀ (c : NNReal) v, c • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v =
      ArithmeticProofFramework.RadialMetricAction.box (c • OnePointMeasurableRealToNNRealTheory.setoidInProof B γ v) ((c * (1 / 2)) • OnePointMeasurableRealToNNRealTheory.V B γ) := by
    intro c v
    rw [← (setoidIdentity_2 B hγ v).1, ArithmeticProofFramework.RadialMetricAction.boxIdentity, smul_smul]
  have hz : ∀ v ∈ N, ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData (OnePointMeasurableRealToNNRealTheory.V B γ) (OnePointMeasurableRealToNNRealTheory.V' B γ)
      (ArithmeticProofFramework.RadialMetricAction.box (ω • OnePointMeasurableRealToNNRealTheory.setoidInProof B γ v) (y v)) :=
    fun v hvImpl => ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.box hRev ((hValueNeZero_21 v).smul ω) (hparImpl v hvImpl)
  have hlab : ∀ v ∈ N, ArithmeticProofFramework.RadialMetricAction.box (ω • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v) (y v) =
      ArithmeticProofFramework.RadialMetricAction.box (ArithmeticProofFramework.RadialMetricAction.box (ω • OnePointMeasurableRealToNNRealTheory.setoidInProof B γ v) (y v))
        ((ω * (1 / 2)) • OnePointMeasurableRealToNNRealTheory.V B γ) := fun v hvImpl => by
    rw [hlinImpl]
    exact elimHyEq hRev ((hValueNeZero_21 v).smul ω) (hparImpl v hvImpl) _
  rw [memMapInvFunEq N s hlab, boxIdentity_13 N s hRev hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p u) = u :=
    Function.leftInverse_invFun (onePointEmbedding p).injective
  have htriImpl := hLMonoFibreGt p (matrixIdentity_7 B)
    (setoidGt hγ hI) N
    (fun v => y (Function.invFun (onePointEmbedding p) v))
    (fun v hvImpl => by simpa only [hinv] using setoidGt_3 hγ (hy v hvImpl))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at htriImpl
  change fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (ω • OnePointMeasurableRealToNNRealTheory.setoidInProof B γ v) (y v)) s =
    ArithmeticProofFramework.RadialMetricAction.box (onePointZMod_10 N ω • OnePointMeasurableRealToNNRealTheory.setoidInProof B γ (existsMatrixTrace N ω s)) (fibZMod p N y s) at htriImpl
  have hA := (hValueNeZero_21 (existsMatrixTrace N ω s)).smul (onePointZMod_10 N ω)
  have hY := memMapLeftInverseInvFun N s hRev hparImpl
  rw [htriImpl, hlinImpl, ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq (_ • OnePointMeasurableRealToNNRealTheory.V B γ),
    (ArithmeticProofFramework.RadialMetricAction.IdealIndRenameBindData.addIdentity_25 hRev hA _ _).1,
    ← elimHyEq hRev hA hY]
  have hle : onePointZMod_10 N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sumBound_6 N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem valueEqZero_93 (B : WeightedProjectiveModel p M) : OnePointMeasurableRealToNNRealTheory.V B 0 = 0 := by
  have h := flatMemEq B (constMeasure (p := p)) 0
  rwa [zero_smul, ArithmeticProofFramework.RadialMetricAction.valueEqZero_3] at h

private theorem constMeasureExactsMem (B : WeightedProjectiveModel p M) {γ : ℝ → NNReal} (hγ : IsBoundedWeight p γ)
    (v : OnePoint (ZMod p)) :
    OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v ∈ ArithmeticProofFramework.RadialMetricAction.AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := by
  classical
  have elimSym_2 : SignIdentityWittVectorCondition (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨constMeasure, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, constMeasure]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := SignIdentityWittVectorCondition.zModIff B elimSym_2
  rw [SignIdentityWittVectorCondition.fieldIdentity_8 B elimSym_2 (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [valueEqZero_93, ArithmeticProofFramework.RadialMetricAction.xIdentity] using h

private theorem indicatorToNNReal_6 {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    IsBoundedWeight q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def hikInProof (B : WeightedProjectiveModel p M) (g : eventuallyFixingGL p) : WeightedProjectiveModel p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    rank_app := fun ι _ S => (B.rank_app ι _).trans (B.a.rank_hom_app g ι S) }

private theorem zModIdentity_289 (B : WeightedProjectiveModel p M) (g : eventuallyFixingGL p) (γ : ℝ → NNReal) {d : FpSpace p} (hd : d ≠ 0) :
    (hikInProof B g).F γ d = B.F γ ((g : FpSpace p ≃ₗ[ZMod p] FpSpace p) d) := by
  unfold WeightedProjectiveModel.F
  split_ifs with h
  · exact congrArg (ArithmeticProofFramework.FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit)) ((B.B.ofWeight ⟨γ, h⟩).smul_F g d hd)
  · rfl

private theorem zModIdentity_315 (B : WeightedProjectiveModel p M) (g : eventuallyFixingGL p) (γ : ℝ → NNReal) {φ : FpDual p}
    (hφ : IsNonzeroFinitelySupported p φ) :
    (hikInProof B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : FpSpace p ≃ₗ[ZMod p] FpSpace p).symm : FpSpace p →ₗ[ZMod p] FpSpace p)) := by
  unfold WeightedProjectiveModel.H
  split_ifs with h
  · exact congrArg (ArithmeticProofFramework.FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit)) ((B.B.ofWeight ⟨γ, h⟩).smul_H g φ hφ)
  · rfl

private theorem zModEquiv_2 (g : eventuallyFixingGL p) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    IsNonzeroFinitelySupported p (φ ∘ₗ ((g : FpSpace p ≃ₗ[ZMod p] FpSpace p).symm : FpSpace p →ₗ[ZMod p] FpSpace p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : FpSpace p ≃ₗ[ZMod p] FpSpace p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : FpSpace p ≃ₗ[ZMod p] FpSpace p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem valueEqZero_426 (v : FpSpace p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem memSpanPairEq (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def zMod_197 (ψ : FpDual p) (w : FpSpace p) (hw : ψ w = 0) : FpSpace p ≃ₗ[ZMod p] FpSpace p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def subgroupZMod_82 (ψ : FpDual p) (w : FpSpace p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : eventuallyFixingGL p :=
  ⟨zMod_197 ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem subgroupZModEqAdd {ψ : FpDual p} {w : FpSpace p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : FpSpace p) : (subgroupZMod_82 ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem subgroupZModEqFinsuppLapply {ψ : FpDual p} {w : FpSpace p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : toLinearMapOnePoint (subgroupZMod_82 ψ w hw hψ) (coordFunctional p m) = coordFunctional p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem matrixDistinct_6 (i : ℕ) {d : FpSpace p} {φ : FpDual p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p i) = d ∧ toLinearMapOnePoint g (coordFunctional p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, toLinearMapOnePoint g (coordFunctional p m) = coordFunctional p m := by
  obtain ⟨k, hik, hdk, hCommRingCatIdentity⟩ :=
    ((eventually_gt_atTop i).and ((valueEqZero_426 d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : coordFunctional p i (e p k) = 0 := by simp [finsuppLapplyIdentity_2, hik']
  have hFinsuppLapplyIdentity_4 : ∀ᶠ n in atTop, coordFunctional p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [finsuppLapplyIdentity_2, hn.ne]
  let t₁ := subgroupZMod_82 (coordFunctional p i) (e p k) h1 hFinsuppLapplyIdentity_4
  let ψ : FpDual p := φ + (1 - φ (e p i)) • coordFunctional p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, hCommRingCatIdentity, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, memSpanPairEq, hik', ↓reduceIte]
    ring
  have hAtTopInProof : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn hknImpl
    simp [hψ, hn, memSpanPairEq, hknImpl.ne']
  let t₂ := subgroupZMod_82 ψ (d - (e p i + e p k)) h2 hAtTopInProof
  have hAffineSpaceULift : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk hAevalIdentity_62
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [subgroupZModEqAdd, subgroupZModEqAdd]
    simp [finsuppLapplyIdentity_2, Ne.symm hji, hψ, hAevalIdentity_62, memSpanPairEq, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : coordFunctional p i (e p i) = 1 := by simp [finsuppLapplyIdentity_2]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, hCommRingCatIdentity, Finsupp.coe_add, Pi.add_apply, memSpanPairEq, hik', ↓reduceIte]
      ring
    rw [subgroupZModEqAdd, subgroupZModEqAdd, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : FpDual p := coordFunctional p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change coordFunctional p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [finsuppLapplyIdentity_2]
  have hAtTopInProof_2 : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn hknImpl
    change coordFunctional p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [hAffineSpaceULift n (hik.trans hknImpl).ne' hknImpl.ne' hn, hn]
    simp [finsuppLapplyIdentity_2, (hik.trans hknImpl).ne]
  let t₃ := subgroupZMod_82 χ (e p i) h3 hAtTopInProof_2
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk hAevalIdentity_62
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change coordFunctional p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [hAffineSpaceULift j hji hjk hAevalIdentity_62, hAevalIdentity_62]
      simp [finsuppLapplyIdentity_2, Ne.symm hji]
    rw [subgroupZModEqAdd, this, zero_smul, add_zero, hAffineSpaceULift j hji hjk hAevalIdentity_62]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [subgroupZModEqAdd, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change coordFunctional p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, subgroupZModEqAdd, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change coordFunctional p i w = φ ((t₂ * t₁).1 w) + (coordFunctional p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj hAevalIdentity_62
    exact hfix j hj.ne (hj.trans hik).ne hAevalIdentity_62
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm injRingHom
    exact hfix m (hik.trans injRingHom).ne' injRingHom.ne' hm
  · filter_upwards [valueEqZero_426 d, eventually_gt_atTop k] with m hdm injRingHom
    have hmi : i ≠ m := (hik.trans injRingHom).ne
    change toLinearMapOnePoint t₂ (toLinearMapOnePoint t₁ (toLinearMapOnePoint t₃ (coordFunctional p m))) = coordFunctional p m
    rw [subgroupZModEqFinsuppLapply _ _ (by simp [memSpanPairEq, hmi]), subgroupZModEqFinsuppLapply _ _ (by simp [memSpanPairEq, injRingHom.ne]),
      subgroupZModEqFinsuppLapply _ _ (by simp [hdm, memSpanPairEq, hmi, injRingHom.ne])]

private theorem existsSubgroupZMod_5 {d d' : FpSpace p} (hlinImpl : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at hlinImpl
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have hd0Impl : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (hlinImpl 1 0 (by simp [hd0Impl])).1
  have hφ : ((d l)⁻¹ • coordFunctional p l) d = 1 := inv_mul_cancel₀ hl
  have hFinsuppLapplyIdentity_2 : ∀ᶠ n in atTop, ((d l)⁻¹ • coordFunctional p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [finsuppLapplyIdentity_2, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := matrixDistinct_6 0 hFinsuppLapplyIdentity_2 hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have hNeInProof : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (hlinImpl (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (Finsupp.ext fun l => by simpa using h l)
  have hValueNeZero_41 : l' ≠ 0 := by
    rintro rfl
    simp [memSpanPairEq] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • coordFunctional p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have hDifferentiableAtIdentity_2 : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • coordFunctional p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [finsuppLapplyIdentity_2, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := matrixDistinct_6 1 hDifferentiableAtIdentity_2 hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [finsuppLapplyIdentity_2, hValueNeZero_41])
  have ht : coordFunctional p 1 (u 0 • e p 0) = 0 := by simp [finsuppLapplyIdentity_2]
  have hIntegralIdentityIdentity_4 : ∀ᶠ n in atTop, coordFunctional p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [finsuppLapplyIdentity_2, hn.ne]
  refine ⟨g₂ * h * subgroupZMod_82 (coordFunctional p 1) (u 0 • e p 0) ht hIntegralIdentityIdentity_4, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + coordFunctional p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [finsuppLapplyIdentity_2, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + coordFunctional p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : coordFunctional p 1 (e p 1) = 1 := by simp [finsuppLapplyIdentity_2]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def aevalIdentity_3 (γ : ℝ → ℝ≥0) : M.F := field B (hom (algebraMapIdentity N) γ) fun t => hom (completionIdentity N s t) γ

def differentiableOnGtFderiv (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := existsMatrixTrace N (γ μ / μ.toNNReal) s

theorem completionIdentityGt_3 (hγ : IsBoundedWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    SignIdentityWittVectorCondition (differentiableOnGtFderiv N s γ') (hom (algebraMapIdentity N) γ) fun t => hom (completionIdentity N s t) γ := by
  refine ⟨EvalBoundThreeData.measurableRealToNNRealContinuous (cardInProof_22 N) hγ,
    fun t => EvalBoundThreeData.measurableRealToNNRealContinuous (cardCompletionIdentity N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := toNNRealDistinct N s t hμ
  simp only [differentiableOnGtFderiv]
  rw [← h μ h0]
  exact ht

theorem completionIdentityGt (hγ : IsBoundedWeight p γ) : SignIdentityWittVectorCondition (differentiableOnGtFderiv N s γ) (hom (algebraMapIdentity N) γ) fun t => hom (completionIdentity N s t) γ := by
  exact completionIdentityGt_3 N s hγ fun _ _ => rfl

theorem completionIdentityGt_2 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    SignIdentityWittVectorCondition (differentiableOnGtFderiv N s (γ + γ')) (hom (algebraMapIdentity N) γ) (fun t => hom (completionIdentity N s t) γ) ∧
      SignIdentityWittVectorCondition (differentiableOnGtFderiv N s (γ + γ')) (hom (algebraMapIdentity N) γ') fun t => hom (completionIdentity N s t) γ' := by
  refine ⟨completionIdentityGt_3 N s hγ fun μ hμ => ?_, completionIdentityGt_3 N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem mulEqSubringIdentity (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    aevalIdentity_3 B N s (γ + γ') = aevalIdentity_3 B N s γ ⊞₂ aevalIdentity_3 B N s γ' := by
  obtain ⟨h1, h2⟩ := completionIdentityGt_2 N s hγ hγ' h0
  rw [aevalIdentity_3, aevalIdentity_3, aevalIdentity_3, ← SignIdentityWittVectorCondition.fieldIdentity_5 B h1 h2,
    EvalBoundThreeData.addIdentity_176 (cardInProof_22 N) h0]
  congr 1
  funext t
  exact EvalBoundThreeData.addIdentity_176
    (cardCompletionIdentity N s t) h0

theorem aevalIdentityIdentity_90 {I : Set ℝ} (hγ : IsBoundedWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    aevalIdentity_3 B N s (ω • γ) = algebraMapIdentity N ω • V B γ ⊞₂ onePointZMod_10 N ω • natDegreeNeEval B γ (existsMatrixTrace N ω s) := by
  have elimSym_2 := completionIdentityGt_3 N s (smulInProof_2 ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact indicatorIdentity_10 f hf ω I
  have hMatrixBound : ∀ t, hom (completionIdentity N s t) (ω • γ) = completionIdentity N s t ω • γ := fun t =>
    hhom _ (cardCompletionIdentity N s t).zero
  rw [aevalIdentity_3, SignIdentityWittVectorCondition.fieldIdentity_8 B elimSym_2 (s := existsMatrixTrace N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (cardInProof_22 N).zero, hMatrixBound,
      flatMemEq B hγ, smulApplyAddApplyEq B hγ]
    simp [completionIdentity]
  · rw [hMatrixBound]
    simp [completionIdentity, Ne.symm hu]

private theorem oneIdentity_82 (B : WeightedProjectiveModel p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    aevalIdentity_3 B N s 0 = 0 := by
  have h := aevalIdentityIdentity_90 B N s constMeasure (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (cardInProof_22 N).zero,
    valueEqZero_167 N, ArithmeticProofFramework.RadialMetricAction.valueEqZero_3, ArithmeticProofFramework.RadialMetricAction.valueEqZero_3,
    ArithmeticProofFramework.RadialMetricAction.boxEqTop] at h
  exact h

theorem distLeCard_10 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (aevalIdentity_3 B N s γ) (aevalIdentity_3 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, EvalBoundThreeData (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := EvalBoundThreeData.subLeMul_4 (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact SignIdentityWittVectorCondition.distLeCard_13 B (completionIdentityGt_3 N s hγ fun _ _ => rfl)
    (completionIdentityGt_3 N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (cardInProof_22 N))
    fun t => key _ (cardCompletionIdentity N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.SuccCondition (y v))

def AevalIdentityCondition_3 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  fibZMod p N (fun v => natDegreeNeEval B γ v ⊞₂ y v) s = aevalIdentity_3 B N s γ ⊞₂ fibZMod p N y s

theorem constIndicatorIdentity : AevalIdentityCondition_3 B N s y 0 := by
  have hl : ∀ v, B.F 0 (pointVector v) = 0 := fun v =>
    valueEqZero_121 B constMeasure (valueNeZero_5 v) fun _ _ => rfl
  simp only [AevalIdentityCondition_3, OnePointMeasurableRealToNNRealTheory.natDegreeNeEval, hl, ArithmeticProofFramework.RadialMetricAction.xIdentity, oneIdentity_82]

include hy

theorem AevalIdentityCondition_3.h0SmulApply {I : Set ℝ} (hγ : IsBoundedWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : AevalIdentityCondition_3 B N s y γ') : AevalIdentityCondition_3 B N s y (ω • γ + γ') := by
  have hSmulIdentity_16 := smulInProof_2 ω hγ
  have h0Impl : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have hlab : ∀ v ∈ N, ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B (ω • γ + γ') v) (y v) =
      ArithmeticProofFramework.RadialMetricAction.box (ω • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v)
        (ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ' v) (y v)) := fun v hvImpl => by
    rw [addEqBox B hSmulIdentity_16 hγ' v, ← smulApplyAddApplyEq B hγ ω v]
    exact ArithmeticProofFramework.RadialMetricAction.AlgebraMapCondition_3.elimInProof (constMeasureExactsMem B hSmulIdentity_16 v)
      (ArithmeticProofFramework.RadialMetricAction.AlgebraMapCondition_3.comapBoundZeroLeOneLe (constMeasureExactsMem B hγ' v))
      (exactsInProof_2 (hy v hvImpl) _)
  have hpos : ∀ v ∈ N, ElimInrCondition_2 B γ (ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ' v) (y v)) := fun v hvImpl =>
    ElimInrCondition_2.box (matrixIdentityBox_2 hγ' hγ h0 v)
      (matrixIdentityBox hγ (hy v hvImpl))
  have hX : ArithmeticProofFramework.RadialMetricAction.box ((((N.card : NNReal) * ω - onePointZMod_10 N ω) / 2) • V B γ)
      (onePointZMod_10 N ω • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ (existsMatrixTrace N ω s)) = aevalIdentity_3 B N s (ω • γ) :=
    (aevalIdentityIdentity_90 B N s hγ hI ω).symm
  have hY : fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ' v) (y v)) s =
      ArithmeticProofFramework.RadialMetricAction.box (aevalIdentity_3 B N s γ') (fibZMod p N y s) := h
  obtain ⟨h1, h2⟩ := completionIdentityGt_2 N s hSmulIdentity_16 hγ' h0Impl
  unfold AevalIdentityCondition_3
  rw [memMapInvFunEq N s hlab, boxIdentity_16 hγ hI ω N hpos s, hX,
    hY, mulEqSubringIdentity B N s hSmulIdentity_16 hγ' h0Impl]
  exact (ArithmeticProofFramework.RadialMetricAction.AlgebraMapCondition_3.elimInProof (SignIdentityWittVectorCondition.zModIff B h1)
    (ArithmeticProofFramework.RadialMetricAction.AlgebraMapCondition_3.comapBoundZeroLeOneLe (SignIdentityWittVectorCondition.zModIff B h2))
    (exactsInProof_2
      ((WeightedProjectiveModel.succCondition B).fib N y s hy) _)).symm

theorem toNNRealGt_2 {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    IsBoundedWeight p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      AevalIdentityCondition_3 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨constMeasure, constIndicatorIdentity B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := indicatorToNNReal_6 (q := p) hκ n
    refine ⟨linkInProof (smulInProof_2 _ hb) ih.1,
      AevalIdentityCondition_3.h0SmulApply B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem measurableLtMul (hγ : IsBoundedWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hLe_2 : (0 : ℝ) < δ := hδ
  have hExpEqBy_16 : 0 < (δ : ℝ) * μ := mul_pos hLe_2 hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) hExpEqBy_16.le
  have hValueEqZero_51 : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have hC0Impl : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ hExpEqBy_16 hLe_2]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right hValueEqZero_51 hLe_2.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hLe_2.le hμ.1) hC0Impl
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ hExpEqBy_16] at h1
    rw [div_lt_iff₀ hExpEqBy_16] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem realUniv (hγ : IsBoundedWeight p γ) : AevalIdentityCondition_3 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with hLogIdentity_4
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v) (y v)) s)
        (ArithmeticProofFramework.RadialMetricAction.box (aevalIdentity_3 B N s γ) (fibZMod p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := measurableLtMul hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with indicatorInProof_23
    have hAevalGtElim_2 : IsBoundedWeight p γ' ∧ AevalIdentityCondition_3 B N s y γ' :=
      toNNRealGt_2 B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := hAevalGtElim_2
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [indicatorInProof_23, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v) (y v)) s)
        (fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (distBound_81 N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v) (y v))
            (ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact distLeReal B hγ hγ' (valueNeZero_5 v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hValuationEqBy : dist (ArithmeticProofFramework.RadialMetricAction.box (aevalIdentity_3 B N s γ') (fibZMod p N y s))
        (ArithmeticProofFramework.RadialMetricAction.box (aevalIdentity_3 B N s γ) (fibZMod p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact distLeCard_10 B N s hγ hγ' hε hd
    have hf'' : fibZMod p N (fun v => ArithmeticProofFramework.RadialMetricAction.box (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ' v) (y v)) s =
        ArithmeticProofFramework.RadialMetricAction.box (aevalIdentity_3 B N s γ') (fibZMod p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (ArithmeticProofFramework.RadialMetricAction.box (aevalIdentity_3 B N s γ') (fibZMod p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) hValuationEqBy
      _ = δ * K := by rw [hLogIdentity_4]; ring
  unfold AevalIdentityCondition_3
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem aevalIdentityIdentity_14 (hγ : IsBoundedWeight p γ) : fibZMod p N (natDegreeNeEval B γ) s = aevalIdentity_3 B N s γ := by
  have h := realUniv B N s (y := fun _ => 0)
    (fun _ _ => (WeightedProjectiveModel.succCondition B).cone.zero) hγ
  have h0 : fibZMod p N (fun _ => (0 : M.F)) s = 0 := valueEqZero_45 p _ _
  unfold AevalIdentityCondition_3 at h
  simpa only [ArithmeticProofFramework.RadialMetricAction.boxEqTop, h0] using h

omit hy in
theorem iciBound {d d' : FpSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : WeightedProjectiveModel p M, B'.m = B.m ∧
    (∀ y, B.SuccCondition y → B'.SuccCondition y) ∧ ∀ γ, IsBoundedWeight p γ → ∀ v, B.F γ (onePointZMod_9 p d d' v) = natDegreeNeEval B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := existsSubgroupZMod_5 hd
  refine ⟨hikInProof B g, rfl, fun y hy d₁ φ hφ hHasDerivAtEqDifferentiableAt => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => hHasDerivAtEqDifferentiableAt (by rw [h, map_zero])
    rw [zModIdentity_289 B g 1 hd₁, zModIdentity_315 B g 1 hφ]
    exact hy _ _ (zModEquiv_2 g hφ) (by simpa using hHasDerivAtEqDifferentiableAt)
  · change B.F γ (onePointZMod_9 p d d' v) = (hikInProof B g).F γ (pointVector v)
    rw [zModIdentity_289 B g γ (valueNeZero_5 v)]
    congr 1
    rcases v with _ | t
    · simp [pointVector, onePointZMod_9, hg1]
    · simp [pointVector, onePointZMod_9, hg0, hg1]

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
