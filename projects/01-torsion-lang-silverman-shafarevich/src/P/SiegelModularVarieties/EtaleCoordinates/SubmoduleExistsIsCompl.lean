import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ}

private def linearMapMulLeft_6 (J : matrixSymplecticGroup g ℝ) : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma addIdentity_879 (J a : matrixSymplecticGroup g ℝ) :
    linearMapMulLeft_6 J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [linearMapMulLeft_6, mul_assoc]

private lemma lMembership_7 {J : matrixSymplecticGroup g ℝ} {L : Submodule ℝ (matrixSymplecticGroup g ℝ)} (hJImpl : J * J = -1)
    (hN : SubMatrixLowRelEqCases J L) {a : matrixSymplecticGroup g ℝ} (ha : a ∈ L) : linearMapMulLeft_6 J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [hJImpl, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, hJImpl, mul_neg_one]
  have key : linearMapMulLeft_6 J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [addIdentity_879]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma mulAssocMulNegOneMem {J : matrixSymplecticGroup g ℝ} (hJImpl : J * J = -1) (a : matrixSymplecticGroup g ℝ) :
    linearMapMulLeft_6 J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, hJImpl, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, hJImpl, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, addIdentity_879, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma aIdentity_170 {J a : matrixSymplecticGroup g ℝ} (hJImpl : J * J = -1) (ha : a ∈ pp J) :
    linearMapMulLeft_6 J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, hJImpl, neg_one_mul, neg_neg]
  rw [addIdentity_879, h]
  module

private lemma finrankEqLinearMap_3 {J : matrixSymplecticGroup g ℝ} {L : Submodule ℝ (matrixSymplecticGroup g ℝ)} (hJImpl : J * J = -1)
    (hN : SubMatrixLowRelEqCases J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((linearMapMulLeft_6 J).restrict fun _ ha => lMembership_7 hJImpl hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((linearMapMulLeft_6 J).restrict fun _ ha => lMembership_7 hJImpl hN ha) :=
    { map_mem := fun x => ⟨lMembership_7 hJImpl hN x.2, mulAssocMulNegOneMem hJImpl x⟩
      map_id := fun x hx => Subtype.ext (aIdentity_170 hJImpl hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma linearMapEqFinBasis {J : matrixSymplecticGroup g ℝ} {L : Submodule ℝ (matrixSymplecticGroup g ℝ)} (π : matrixSymplecticGroup g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, linearMapMulLeft_6 J a ∈ L) :
    LinearMap.trace ℝ L ((linearMapMulLeft_6 J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (linearMapMulLeft_6 J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((linearMapMulLeft_6 J).restrict hL _)]
  rfl

theorem submoduleExistsIsCompl : TopologicalSpaceSubmoduleCondition := by
  intro g X _ s J L hs hJcImpl hJImpl x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (linearMapMulLeft_6 (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [addIdentity_879]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn hJcImpl
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [finrankEqLinearMap_3 (hJImpl z hz).1 (hJImpl z hz).2, linearMapEqFinBasis π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end SiegelModularVarieties.SequenceOfBlowupsCondition
