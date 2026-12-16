import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition3
import P.ResidueGeometry.GroupActionModules.SupportLeUniv
import P.CellFunctionalCalculus.CellStabilisers.TorCell
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules

namespace PrimeSubfieldCondition_2
variable {L : Type} [CompleteRankLattice L]

theorem distBound_35 {x y : L2Filtration L} {δ : ℝ} (hδ : 0 ≤ δ) (h : CondSuccCondition x y δ) : dist x y ≤
    δ * √(totalRank L) :=
  L2Filtration.distLeMul_4 hδ (fun a => h.1 a) fun a => h.2 a

theorem isClosedInProof_8 (x : L2Filtration L) (δ : ℝ) : IsClosed {z : L2Filtration L | CondSuccCondition x z δ} := by
  have eq : {z : L2Filtration L | CondSuccCondition x z δ} = {z | x.shift (-δ) ≤ z} ∩ {z | z ≤ x.shift δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [L2Filtration.natAbsEqStep, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [L2Filtration.natAbsEqStep, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (L2Filtration.isClosedBound.preimage (continuous_const.prodMk continuous_id)).inter
    (L2Filtration.isClosedBound.preimage (continuous_id.prodMk continuous_const))

theorem tendstoPeriodic (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem xEqY_2 (p : ℕ) [Fact p.Prime] {y y' : L2Filtration L} {c : ℝ}
    (h : ∀ᶠ D in atTop, CondSuccCondition y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendstoPeriodic p |c|).mul_const √(totalRank L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact distBound_35 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end PrimeSubfieldCondition_2

open PrimeSubfieldCondition_2 in
theorem hyPos : PrimeSubfieldCondition_2 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have rangeBound_2 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendstoPeriodic p |c|).mul_const √(totalRank (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (distBound_35 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := L2Filtration.completeSpace (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete rangeBound_2
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosedInProof_8 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine xEqY_2 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := distBound_35 hc h
    rwa [show totalRank (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end Arithmetic.AllDegreesForm

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm
namespace PrimeMatrixCondition_7

open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

theorem linearIndependentEqCoeff {A σ : Type} [Fintype A] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hw : OrthonormalCondition w) :
    ∃ (i : σ ↪ A) (v : A → A → PrimeFieldClosure p), LinearIndependent (PrimeFieldClosure p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → PrimeFieldClosure p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PrimeFieldClosure p) r := hw
  have hs : LinearIndepOn (PrimeFieldClosure p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PrimeFieldClosure p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PrimeFieldClosure p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem isUnitDet_11 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p))
    (v : A → A → PrimeFieldClosure p)
    (hvImpl : LinearIndependent (PrimeFieldClosure p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hmapImpl : (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PrimeFieldClosure p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hdetImpl : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hmapImpl, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hdetImpl]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hvImpl)).ne_zero

theorem matrixEqOne_50 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p))]
  exact hu.mul_val_inv

end PrimeMatrixCondition_7

open PrimeMatrixCondition_7 in
theorem matrixWittVector_3 : PrimeMatrixCondition_7 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hvImpl, hvw⟩ := linearIndependentEqCoeff w hw
  let h : Matrix A A (WittVectorSubfieldCarrier p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have mulLeAdd : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [mulLeAdd, hvw]
    · simp [h, hx]
  have hu := isUnitDet_11 h v hvImpl hres
  exact ⟨i, _, matrixEqOne_50 h hu, fun α => ⟨rfl, fun l => mulLeAdd α l⟩⟩

end Arithmetic.AllDegreesForm

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow)

variable {p : ℕ} [Fact p.Prime]

private theorem subfieldIdentity_11 (D e : ℕ) (t : PrimeFieldClosure p) : subfieldInProof_7 (D + e) t ^ p ^ e =
    subfieldInProof_7 D t := by
  apply (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).injective
  conv_rhs => rw [subfieldInProof_7, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (PrimeFieldClosure p) p (D + e)).apply_symm_apply t]
  simp only [subfieldInProof_7, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem powIdentity_206 (D e : ℕ) (a : ℝ) :
    coeffFinsuppMeasurableId p (D + e) (a + 1 / (p : ℝ) ^ D) = coeffFinsuppMeasurableId p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold coeffFinsuppMeasurableId
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def ArithmeticAllDegreesFormCondition_85 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (N : MatrixZModCondition M) (p D : ℕ)
    (u : (mvPolynomialMatrix M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, MeasurableSetRangeCountableCellData φ ∧ PderivGtCondition p D φ ∧ u.1 = N.instMulIdentityCard fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {N : MatrixZModCondition M} {D : ℕ}

omit [Fact p.Prime] in
private theorem ArithmeticAllDegreesFormCondition_85.fderivIdentity {u : (mvPolynomialMatrix M)ˣ} (h : ArithmeticAllDegreesFormCondition_85 N p D u) :
    ArithmeticAllDegreesFormCondition_85 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, ← addIdentityIdentity (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← addIdentityEqOne (C := N.framePre)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem ArithmeticAllDegreesFormCondition_85.isOpenMemTarget {u : (mvPolynomialMatrix M)ˣ} (h : ArithmeticAllDegreesFormCondition_85 N p D u) {c : ℝ} {y : M.F}
    (hy : N.TorCondition p D c y) :
    CondSuccCondition (subgroupSub u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hLogEmbeddingIdentity, hu'⟩ := ArithmeticAllDegreesFormCondition_85.fderivIdentity ⟨φ, hs, hper, hu⟩
  refine subgroupSubIff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hLogEmbeddingIdentity a]
end Periodic

section CMFieldPropertiesImpl
variable {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

private theorem torInProof_6 (D e : ℕ) (s : (PrimeFieldClosure p)ˣ) :
    ArithmeticAllDegreesFormCondition_85 (X.nlImpl 0) p D (((X.nlImpl 0).tor p D (s ^ p ^ e))⁻¹ * (X.nlImpl 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (coeffFinsuppMeasurableId p (D + e) a - ((p ^ e : ℕ) : ℤ) * coeffFinsuppMeasurableId p D a),
    ((MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor).map₂
        (MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := powIdentity_206 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [powIdentity_206, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, MatrixZModCondition.torEqPow, MatrixZModCondition.torEqPow, MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, ← addIdentityIdentity]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor).map _
    · exact (MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor).map _

private theorem gamEqSubgroupSub (D e : ℕ) (w : VectorModPow p m) (t : PrimeFieldClosure p) : ∃ u : (mvPolynomialMatrix Ω)ˣ,
    ArithmeticAllDegreesFormCondition_85 (X.nlImpl 0) p D u ∧
    X.gam 0 w (D + e) (subfieldInProof_7 (D + e) t) =
        subgroupSub u⁻¹ * X.gam 0 w D (subfieldInProof_7 D t) * subgroupSub u := by
  by_cases ht : subfieldInProof_7 (D + e) t = 0
  · have ht' : subfieldInProof_7 D t = 0 := by rw [← subfieldIdentity_11 D e, ht,
                                          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, MeasurableSetRangeCountableCellData.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (addIdentityEqOne (C := (X.nlImpl 0).framePre)).symm
    · rw [ht, ht', gamEqOne, gamEqOne, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : subfieldInProof_7 D t ≠ 0 := by
      rw [← subfieldIdentity_11 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, subfieldIdentity_11])
    refine ⟨_, torInProof_6 X D e s, ?_⟩
    simp only [SubfieldActSubgroupZModModulesData.gam, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem gamIdentity_30 (D : ℕ) (l : VectorModPow p m × PrimeFieldClosure p) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D (submoduleSubfieldSubfield D (l :: u)) = X.gam 0 l.1 D (subfieldInProof_7 D l.2) • X.finrankEqSubmodule D (submoduleSubfieldSubfield D u) := by
  simp only [finrankEqSubmodule, subInProof_6, submoduleSubfieldSubfield, List.map_cons, List.prod_cons, mul_smul]

private theorem existsAtTop_3 (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.nlImpl 0).TorCondition p D c (X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) := by
  obtain ⟨c, hc⟩ := X.valuationBound_38 (u.map fun l => (l.1, fun k : ℕ => subfieldInProof_7 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.valuationBound_13 (u.map fun l => (l.1, fun k : ℕ => subfieldInProof_7 k l.2)) D D =
      X.finrankEqSubmodule D (submoduleSubfieldSubfield D u) := by
    simp only [valuationBound_13, submoduleSubfieldSubfield_2.at, submoduleSubfieldSubfield, List.map_map]
    rfl
  exact e ▸ hD D

private theorem nilEventually_2 : SubmoduleSubfieldSubfieldCondition_3 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact CondSuccCondition.reflImpl _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := existsAtTop_3 X u
    obtain ⟨c₂, h₂⟩ := existsAtTop_3 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hvImpl, hg⟩ := gamEqSubgroupSub X D e l.1 l.2
    rw [gamIdentity_30] at h₂ ⊢
    rw [gamIdentity_30, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hvImpl.isOpenMemTarget (h₁.isOpenMemTarget hxy)).trans hxy.symm
    have n₃ : CondSuccCondition (X.gam 0 l.1 D (subfieldInProof_7 D l.2) • subgroupSub v • X.finrankEqSubmodule (D + e) (submoduleSubfieldSubfield (D + e) u))
        (X.gam 0 l.1 D (subfieldInProof_7 D l.2) • X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hvImpl.fderivIdentity.isOpenMemTarget (h₂.isOpenMemTarget n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldPropertiesImpl

theorem nilEventually : ArithmeticAllDegreesFormCondition_41 := fun _ _ _ _ _ X _ => nilEventually_2 X

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def PrimeSubfieldCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittVectorSubfieldCarrier p), ∃ t : ℕ → PrimeFieldClosure p,
  (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem succWittVector : PrimeSubfieldCondition_4 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end
