module

public import P.GaussianGeometryMethod.UltralimitSequences.InfDepth
import P.GaussianGeometryMethod.UltralimitSequences.XBelow
import P.GaussianGeometryMethod.UltralimitSequences.OfDiscrete
import P.GaussianGeometryMethod.UltralimitSequences.ElimLePow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits
open OptionMapProdMapTheory

theorem leSelfAddLtOrGe {n : ℕ} (o : Fin n) (i : ℕ) : SubMembershipCondition (infInProof o (i + 1)) (infInProof o i) :=
    fun l => by
  rw [addEqElim, subMembershipIdentity, subMembershipIdentity, subMembershipIdentity_16, subMembershipIdentity_16]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : infInProof o i ⟨l, hn⟩ = 1 := by
      simp [infInProof, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := subMembershipIdentity_3 (infInProof o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [subMembershipEqZero_3 o i (by omega)]
    simp

theorem exactsLeRflLe_2 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    subMembership (elimInProof_7 o t) l ≤ subMembership (elimInProof_7 o t') l := by
  rw [subMembershipIdentity_16, subMembershipIdentity_16]
  split_ifs
  exacts [h, le_rfl]

namespace ConeActMulActionDepthData
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem mulIdentity_332 {X z} (h : R.MeasureUniformOnCondition X z) (s t : ℝ≥0) : W.elimInProof_26 o (s * t) X = s • W.elimInProof_26 o t X := by
  rw [elimInProof_26, elimInProof_26, ← W.combIdentityFamEq (FamImpl.famInProof_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [elimInProof_7, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem powIdentity_73 {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) :
    idealEqLog (W.elimInProof_26 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, elimInProof_26, W.matrixEqMin (FamImpl.famInProof_2 h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [elimInProof_7, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [elimInProof_7, hj]) (by simp)]
  simp only [elimInProof_7, ite_true, min_self]
  ring

theorem mulBoundInProof_40 {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : idealEqLog (W.elimInProof_26 o t X) ≤ t * √W.z2Impl := by
  have hz : 0 ≤ W.z2Impl := mul_nonneg (Nat.cast_nonneg _) W.hValuePos_7.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.powIdentity_73 h, mul_pow, Real.sq_sqrt hz, z2Impl]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.hValuePos_7.le) (sq_nonneg _)

theorem rangeMembership_4 {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (t : ℝ≥0) (α : σ) :
    W.elimInProof_26 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.iteEqRightIteEqLeftGt h α (elimInProof_7 o t)⟩

theorem sumEqZeroGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = elimInProof_7 o t j) :
    W.K Z a = W.elimInProof_26 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      matrixInProof (W.elimInProof_26 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.elimInProof_26 o t (Z α) = W.K Z fun p => if p.1 = α then elimInProof_7 o t p.2 else 0 :=
    (W.iteEqRightIteEqLeftGt h α _).symm
  have hsum : a = (fun p => if p.1 = α then elimInProof_7 o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.addIdentity_24 h, ← hsum], ?_⟩
  rw [hs, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem distLeMul_34 {X Y : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteInProof (infInProof o) r)) (W.elimInProof_26 o r X) ≤ (o : ℕ) * √W.z2Impl := by
  have hF := FamImpl.famInProof_2 h
  have hs : W.elimInProof_26 o r X = W.K ![X, Y] fun p => if p.1 = 0 then elimInProof_7 o r p.2 else 0 :=
    (W.iteEqRightIteEqLeftGt hF 0 _).symm
  have hz : 0 ≤ W.z2Impl := mul_nonneg (Nat.cast_nonneg _) W.hValuePos_7.le
  have s0 : ∀ j, elimInProof_7 o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [elimInProof_7]
  have e0 := mul_le_mul_of_nonneg_right (elimLePow o r) W.hValuePos_7.le
  have e1 := mul_le_mul_of_nonneg_right (elimLePow o 0) W.hValuePos_7.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.distEqMin hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, z2Impl]
  simp only [ofDiscreteInProof, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem distLeMul_68 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.elimInProof_26 o r Z)) (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.z2Impl := by
  obtain ⟨h', statement_eq_proof_type⟩ := finInfIdentity (W := W) (leSelfAddLtOrGe o) hWeightedHomogeneousComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 (o := o) h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 (o := o) h' r)
  rw [← statement_eq_proof_type] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem distLeMul_23 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z}
    (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties} (hZImpl : R.MeasureUniformOnCondition Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.elimInProof_26 o r Z)) (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.z2Impl := by
  have small : R.BelowInProof ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine MeasureRealNonnegMeasureRealMonoTheory.belowInProof_2 hb _ ?_
    filter_upwards [MeasureRealNonnegMeasureRealMonoTheory.finInfLeExp hl r le_rfl, IndexOfDiscreteTheory.valuePos_18]
      with i hi hJImpl
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (MeasureRealNonnegMeasureRealMonoTheory.finInfNonneg 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) hJImpl.le
  have hZ' : R.MeasureUniformOnCondition (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi)
      (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.mulIdentity_332 hZImpl, W.mulIdentity_332 hZ', MetricSpaceZeroMulActionCombClass.zero_smul',
      MetricSpaceZeroMulActionCombClass.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardInProof_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCondition_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardInProof_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_68 hWeightedHomogeneousComponent hc hr hl c₁ (o := o)
  have d₂ := W.distLeMul_68 hWeightedHomogeneousComponent hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem distLePow_8 [DecidableEq σ] {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖)
    {Z : σ → submoduleProjectiveVarieties} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 Z z)
    (h' : R.LocMeasureCondition_2 (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = elimInProof_7 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.elimInProof_26 o t (Z α))) (W.ν 𝔭 (W.elimInProof_26 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * idealEqLog (W.K Z a) + 4 * δ ^ 2 := by
  have hF := FamImpl.famInProof_2 h
  have hF' := FamImpl.famInProof_2 h'
  obtain ⟨e, o₁⟩ := W.sumEqZeroGt hF a α ha
  obtain ⟨e', o₂⟩ := W.sumEqZeroGt hF' a α ha
  rw [Function.update_self] at e' o₂
  have sumMemSubmodule_2 : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.embeddingSubtypeEq hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [sumMemSubmodule_2] at e' o₂
  have clean : W.contDiffAtEqFderiv 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.elimInProof_26 o t (Z α)) = 0 :=
    hc Z z h hz _ (W.rangeMembership_4 hF t α) _ ⟨_, rfl⟩
  have key := ProbabilityTheoryMeasurableIdTheory.distLePow_3 W hWeightedHomogeneousComponent (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have hValueNonneg : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : idealEqLog (W.K Z fun p => if p.1 = α then 0 else a p) ≤ idealEqLog (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, o₁]
    nlinarith [MetricSpaceZeroMulActionCombClass.powEqFinrank (W.elimInProof_26 o t (Z α)), sq_nonneg (idealEqLog (W.elimInProof_26 o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn hValueNonneg]

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits
