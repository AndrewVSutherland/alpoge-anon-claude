module
public import P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import P.Framework.GaussianModels.CentralLimitModels.LimValid
import P.Framework.GaussianModels.CentralLimitModels.MatrixEqUniv
import P.Framework.GaussianModels.CentralLimitModels.ExistsSubmoduleEval
import P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) (W : ℕ → PosMoveAddData) (𝒰 : Ultrafilter ℕ)
theorem existsMatrixModel : ∃ J Δ, P.IsAdmissibleTendstoCondition W 𝒰 J Δ :=
  ⟨fun s => ultralimit 𝒰 fun i => P.J (s.mapLabels (W i).matrixInProof_44), fun ℓ => fun s => ultralimit 𝒰 fun i => P.Δ ℓ (s.mapLabels (W i).matrixInProof_44),
    fun s hs => ⟨(P.matrixGt_25 P.model.comapAlgebraMap 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.matrixGt_25 (P.model.letIBGt hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem matrixIdentity_835 (W : PosMoveAddData) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    L2Filtration.jointRankMeasure (P.F (W.matrixInProof_44 x)) (P.F (W.matrixInProof_44 x')) = W.castGtNeSec (L2Filtration.jointRankMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.matrixEqUniv_3, W.matrixEqUniv_3]
  exact P.evalIffEqMeasure (hI.elimConditionMonoFinite Finset.subset_union_left) (hI'.elimConditionMonoFinite Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem isAdmissibleInProof_13 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
  ⟨fun b => by cases b <;> simpa [FilteredColumnSystem.twoColumnTest], fun _ => ⟨true, fun _ => by simp [FilteredColumnSystem.twoColumnTest]⟩⟩

variable {W} in
private theorem actionEqY_2 (hW : PosMoveAddData.AtTopMeasureCondition W) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂ L2Filtration.jointRankMeasure (P.F ((W i).matrixInProof_44 x)) (P.F ((W i).matrixInProof_44 x'))) atTop
          (𝓝 (∫ z, f z ∂measureInProof_5 p q r)) := by
  set μ := L2Filtration.jointRankMeasure (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨L2Filtration.memLpGtMeasure _ _, L2Filtration.memLpGtMeasure_2 _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.addEqRange aevalIffImpMap P.model hx).1, L2Filtration.firstMoment, ← L2Filtration.map_fst_jointRankMeasure _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have prodEqMul : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.addEqRange aevalIffImpMap P.model hx').1, L2Filtration.firstMoment, ← L2Filtration.map_snd_jointRankMeasure (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have i2Impl := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.tendstoBound_15 μ h2 (Prod.ext ((fst_integral i2Impl).trans m1) ((snd_integral i2Impl).trans prodEqMul))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := L2Filtration.memLpGtMeasure (P.F x) (P.F x')
    have f2 := L2Filtration.memLpGtMeasure_2 (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [L2Filtration.dist_sq_eq_integral_sq_sub, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.matrixIdentity_835 _ hx hx', integralEqGaussianReal p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hl : P.IsAdmissibleTendstoCondition W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : PosMoveAddData.AtTopMeasureCondition W)
include hl h𝒰 hW

private theorem IsAdmissibleTendstoCondition.evalEqZero {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.actionEqY_2 hW hx hx'
  have matrixEqFinitePlace : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (isAdmissibleInProof_13 hx hx' ϑ)).1
  simp only [PosMoveAddData.matrixIdentity_351, P.rep.withLpIdentity aevalIffImpMap P.model ((W _).matrixInProof_402 hx) ((W _).matrixInProof_402 hx')] at t
  rw [← maxIdentity_6 hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) matrixEqFinitePlace).mono_left h𝒰).const_add ϑ)

theorem IsAdmissibleTendstoCondition.uniformMordellCountSharpIffRoot : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ := by
  have comapSubtype : FilterTendstoIsAdmissibleLimData 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨comapSubtype.bGt P.model.columnFunctionalAxioms, comapSubtype.letIInProof P.model.primeDefectAxioms fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => comapSubtype.eq hs' hs fun n => P.model.unit (s.mapLabels (W n).matrixInProof_44) i q hq
      ((W n).matrixIsAdmissible hs) ((W n).matrixIsAdmissible hs'),
    fun s ξ hξ hs => comapSubtype.evalIff P.model s hξ hs, fun s hs => comapSubtype.convexOnGt P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.evalEqZero h𝒰 hW hx hx', P.rep.distEqValuationBound aevalIffImpMap P.model hx hx' hc]
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)
include r

private theorem IsAdmissibleTendstoCondition.tendstoGt_8 {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} × ℝ) ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := P.M) (w.eval (subInProof_62 PartitionPath.IsFinitelySupportedFiltration fun x => P.F ((W i).matrixInProof_44 x)))) 𝒰
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := M) (w.eval (subInProof_62 PartitionPath.IsFinitelySupportedFiltration F)))) :=
  r.tendstoGt_8 aevalIffImpMap (hl.uniformMordellCountSharpIffRoot h𝒰 hW) _ PartitionPath.IsFinitelySupportedFiltration (fun _ h => h) aevalIffImpMap.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).matrixInProof_44 x)) (fun i => by rw [(W i).matrixEqZero_19, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).matrixIsAdmissible hs)).symm) w

private theorem IsAdmissibleTendstoCondition.distEqPow_6 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ L2Filtration.jointRankMeasure (F x) (F x') = measureInProof_5 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.actionEqY_2 hW hx hx'
  refine ⟨p, q, s, hd, leAntisymmContEq (l := (𝒰 : Filter ℕ))
    (fun i => L2Filtration.jointRankMeasure (P.F ((W i).matrixInProof_44 x)) (P.F ((W i).matrixInProof_44 x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [L2Filtration.jointRankMeasure_Ici_prod_Ici]
  exact hl.tendstoGt_8 h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem IsAdmissibleTendstoCondition.distIdentity_11 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.distEqPow_6 h𝒰 hW r hx hx'
  have := L2Filtration.dist_sq_eq_integral_sq_sub (F x) (F x')
  rw [e, integralEqPow, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem IsAdmissibleTendstoCondition.subEqSubmoduleSystem (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) : ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.distEqPow_6 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (L2Filtration.jointRankMeasure_Ici_prod_Ici (F x) (F x') a b).symm.trans (by rw [e, realIdentity_2])⟩
theorem IsAdmissibleTendstoCondition.inlMemInr : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := existsSubmoduleEval hS
  obtain ⟨w', rfl, hw'⟩ := existsSubmoduleEval hT
  obtain ⟨v, hvImpl⟩ := submoduleInProof_72.subEqEval.{0} w w'
  have lim := hl.tendstoGt_8 h𝒰 hW r v
  simp only [hvImpl] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).disjointInProof_4 hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.tendstoGt_8 h𝒰 hW r w).mul (hl.tendstoGt_8 h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).matrixInProof_402 hy, (W i).matrixBiUnion hyI, rfl⟩

private theorem IsAdmissibleTendstoCondition.addMonoidAlgebraEqSupport {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : radius (F x) = radius (P.F x) :=
  (r.addEqRange aevalIffImpMap (hl.uniformMordellCountSharpIffRoot h𝒰 hW) hx).2.trans (P.rep.addEqRange aevalIffImpMap P.model hx).2.symm

private theorem IsAdmissibleTendstoCondition.wIdentity {y x x' : PartitionPath MixedAlphabetIndex} (hy : y.IsFinitelySupportedFiltration) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : PartitionPath MixedAlphabetIndex} (hz : z.IsFinitelySupportedFiltration) => hl.addMonoidAlgebraEqSupport h𝒰 hW r hz
  have hMatrixIdentity_147 : ∀ {a b : PartitionPath MixedAlphabetIndex}, a.IsFinitelySupportedFiltration → b.IsFinitelySupportedFiltration → conePairing (F a) (F b) = conePairing (P.F a) (P.F b) := fun ha hb => by
    rw [conePairing, conePairing, n ha, n hb, hl.distIdentity_11 h𝒰 hW r ha hb]
  have nb : radius (F x ⊞₂ F x') ^ 2 = radius (P.F y) ^ 2 := by
    rw [powEqMatrix, h, powEqMatrix, n hx, n hx', hMatrixIdentity_147 hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = radius (P.F x') := by rw [dist_comm, distIdentity_4]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = radius (P.F x) := by rw [boxMidIdentityEq, dist_comm, distIdentity_4]
  refine RadialMetricAction.wIdentity ((n hy).trans ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 nb).symm).le ?_
  rw [nb, hMatrixIdentity_147 hy hx, hMatrixIdentity_147 hy hx', h, conePairing, conePairing, e1, e2]
  linarith
theorem IsAdmissibleTendstoCondition.add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.wIdentity h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem IsAdmissibleTendstoCondition.lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | hLamBound_3
  · rw [NNReal.coe_zero, hx.valuationEqZero, RadialMetricAction.valueEqZero_3, xIdentity]
  have hT : (PartitionPath.F (coordinatePartition I)).IsFinitelySupportedFiltration := ⟨I, PartitionPath.zeroLeOneMove le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.evalIffEqScaleRoots aevalIffImpMap P.model hT hLamBound_3] at e
  rw [← r.evalIffEqScaleRoots aevalIffImpMap (hl.uniformMordellCountSharpIffRoot h𝒰 hW) hT hLamBound_3]
  exact hl.wIdentity h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (aevalIffImpMap.scale hT (by positivity)) ⟨I, hx⟩ e
theorem IsAdmissibleTendstoCondition.distIdentity_24 (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.distIdentity_11 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.distIdentity_11 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.dist_lift ϱ I x x' hx hx']
end RepresentedGaussianModel

end ArithmeticProofFramework
