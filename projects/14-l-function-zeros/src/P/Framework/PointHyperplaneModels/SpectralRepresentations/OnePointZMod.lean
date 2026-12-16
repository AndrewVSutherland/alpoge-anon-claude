module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel ZeroNeOneOnePointTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem BoundedWeight.memLpInProof_2 (γ : BoundedWeight (p := p)) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have on : ∀ᵐ μ ∂m, μ ∈ Set.Ico (1 : ℝ) p := h
  exact .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C
    (on.mono fun μ hμ => by rw [Real.norm_eq_abs, NNReal.abs_eq]; exact hC ⟨μ, hμ, rfl⟩)

variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
theorem PointHyperplaneModel.Compatible.distIdentity_57 {X Y : PointHyperplaneModel a} (h : Compatible X Y) (s) :
    dist (X.pointFiltration s) (Y.pointFiltration s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  simp only [integrableOnEqIoi, setoidEqPow, h.matrixIdentity_115]; ring

namespace SpectralRepresentation
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : PointHyperplaneModel a}
  (B : SpectralRepresentation X)
def onePointZMod_31 (γ γ' : BoundedWeight (p := p)) (s t : OnePoint (ZMod p)) : M.F :=
  (B.ofWeight γ).pointFiltration s ⊞₂ (B.ofWeight γ').pointFiltration t
variable {s t u : OnePoint (ZMod p)}
theorem setoidIdentity_25 (γ δ : BoundedWeight) (s) :
    (B.ofWeight (γ.add δ)).pointFiltration s = (B.ofWeight γ).pointFiltration s ⊞₂ (B.ofWeight δ).pointFiltration s :=
  (B.add γ δ (γ.add δ) fun _ => rfl).setoidInProof s
theorem smulEqSetoid (c : ℝ≥0) (γ : BoundedWeight) (s) : (B.ofWeight (γ.smul c)).pointFiltration s = c • (B.ofWeight γ).pointFiltration s :=
  ((B.smul c γ (γ.smul c) fun _ => rfl).setoidInProof s).trans (PointHyperplaneModel.smulEqSetoid c _ s)
theorem constEqSetoid (γ : BoundedWeight) (s t) : B.onePointZMod_31 γ (.const 0) s t = (B.ofWeight γ).pointFiltration s := by
  simp only [onePointZMod_31, (B.constEqv 0).setoidInProof t, PointHyperplaneModel.smulEqSetoid, RadialMetricAction.valueEqZero_3, boxEqTop]
theorem smulBoxIdentityEq (γ γ' : BoundedWeight) (s t) : B.onePointZMod_31 γ' γ s t = B.onePointZMod_31 γ γ' t s := boxMidIdentityEq _ _
theorem smulIdentity_4 (c : ℝ≥0) (γ γ' : BoundedWeight) (s t) :
    B.onePointZMod_31 (γ.smul c) (γ'.smul c) s t = c • B.onePointZMod_31 γ γ' s t := by
  simp only [onePointZMod_31, smulEqSetoid, boxIdentity]
theorem setoidIdentitySetoidEq (h : s ≠ t) (γ γ' δ δ' : BoundedWeight) :
    B.onePointZMod_31 (γ.add δ) (γ'.add δ') s t = B.onePointZMod_31 γ γ' s t ⊞₂ B.onePointZMod_31 δ δ' s t := by
  have c := B.topBoxCondition
  simp only [onePointZMod_31, setoidIdentity_25]
  exact IdealIndRenameBindData.elimBoxEq_2 ((B.ofWeight δ).setoidInProof_4 h) ((B.ofWeight δ').setoidInProof_4 h.symm) (setoidInProof_6 (c γ δ) h)
    (setoidInProof_10 (c γ' δ) h) (setoidInProof_10 (c γ δ') h.symm) (setoidInProof_6 (c γ' δ') h.symm)
    (setoidInProof_10 (c δ δ') h.symm)
private theorem setoidIdentity_23 (h : s ≠ t) (γ γ' δ' : BoundedWeight) :
    B.onePointZMod_31 γ γ' s t ⊞₂ ((B.ofWeight δ').pointFiltration s ⊞₂ (B.ofWeight γ').pointFiltration s) = (B.ofWeight (γ.add δ')).pointFiltration s := by
  have c := B.topBoxCondition
  rw [setoidIdentity_25, onePointZMod_31]
  exact IdealIndRenameBindData.hnEq ((B.ofWeight γ').setoidInProof_4 h.symm) (setoidInProof_10 (c γ γ') h.symm)
    (setoidInProof_10 (c δ' γ') h.symm)
theorem distEqIntegral_4 (h : s ≠ t) (γ γ' δ δ' : BoundedWeight) : dist (B.onePointZMod_31 γ γ' s t) (B.onePointZMod_31 δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  set N := B.ofWeight (δ'.add γ')
  have topInProof := N.setoidInProof_4 h
  have par : ∀ η η', IdealIndRenameBindData (N.pointFiltration s) (N.pointFiltration t) (B.onePointZMod_31 η η' s t) := fun η η' =>
    IdealIndRenameBindData.box topInProof (setoidInProof_6 (B.topBoxCondition _ _) h) (setoidInProof_10 (B.topBoxCondition _ _) h)
  have e := IdealIndRenameBindData.distBound topInProof (par γ γ') (par δ δ')
  rw [setoidIdentity_25, B.setoidIdentity_23 h, boxMidIdentityEq ((B.ofWeight δ').pointFiltration s), B.setoidIdentity_23 h] at e
  rw [← e, (B.topBoxCondition _ _).distIdentity_57, (B.distEqSubmodule _ _).1]
  congr 2 with μ
  simp only [BoundedWeight.add, NNReal.coe_add]
  ring
theorem distStrictBound_2 (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m) {γ γ' δ δ' : BoundedWeight} {ε : ℝ} (hε : 0 < ε)
    (isOpenMemTarget : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.onePointZMod_31 γ γ' s t) (B.onePointZMod_31 δ δ' s t) < ε := by
  have int := (((γ.memLpInProof_2 hm).sub (γ'.memLpInProof_2 hm)).sub ((δ.memLpInProof_2 hm).sub (δ'.memLpInProof_2 hm))).integrable_sq
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _) int
  simp only [Pi.sub_apply] at mono
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1
    (by rw [B.distEqIntegral_4 h]; linarith [sq_nonneg ε])
theorem powEqZeroIffTwoNeZeroEq (h : s ≠ t) {γ γ' δ δ' : BoundedWeight} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.onePointZMod_31 γ γ' s t = B.onePointZMod_31 δ δ' s t := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, B.distEqIntegral_4 h, div_eq_zero_iff]
  refine .inl (integral_eq_zero_of_ae (.of_forall fun μ => ?_))
  have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  linarith
theorem logbPrimeIdentity_6 (hst : s ≠ t) (hsuImpl : s ≠ u) (htu : t ≠ u) (γ γ' : BoundedWeight) :
    B.onePointZMod_31 γ γ' s t ⊞₂ B.onePointZMod_31 γ γ' s u = (2 : ℝ≥0) • (B.ofWeight (γ.logbPrime γ')).pointFiltration s := by
  set P := B.ofWeight (γ.logbPrime γ')
  set N := B.ofWeight (γ'.logbPrime γ)
  have e : ∀ μ, γ.1 μ + (γ'.logbPrime γ).1 μ = (γ.logbPrime γ').1 μ + γ'.1 μ := fun μ =>
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have supportIdentity : pairing P N = 0 := by
    rw [B.pairing_ofWeight_eq_integral]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : IdealIndRenameBindData (N.pointFiltration t) (N.pointFiltration u) (P.pointFiltration s) := by
    show conePairing _ _ + conePairing _ _ = 0
    rw [(B.topBoxCondition _ _).matrixEqZero_12 supportIdentity, (B.topBoxCondition _ _).matrixEqZero_12 supportIdentity, add_zero]
  rw [B.powEqZeroIffTwoNeZeroEq hst e, B.powEqZeroIffTwoNeZeroEq hsuImpl e, onePointZMod_31, onePointZMod_31,
    IdealIndRenameBindData.hnEq (N.setoidInProof_4 htu) par par, ← one_add_one_eq_two, ← addIdentity_5,
    _root_.one_smul]
end SpectralRepresentation

end ArithmeticProofFramework.ResidueGeometry
