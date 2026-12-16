module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry BinaryForms
namespace IntegralBiUnionFinsetVolumeRealIocTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k)

theorem distBound_66 {p : L × L} (hp : p ≠ 0) :
    E.saturatedFiltration.ringHomEqSupport ≤ ∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (-(E.g v 0 1), E.g v 0 0)) - radius (E.saturatedFiltration.fiber p) ^ 2 := by
  have h1 := E.toData.onePointInftyEq
  have h2 := E.saturatedFiltration.powIdentity_8 hp
  have h3 : ∀ v, E.saturatedFiltration.matrixLimUnder (E.g v) (E.z v) (E.R v) ≤ conePairing (E.z v) (E.saturatedFiltration.fiber (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (BinaryForms.limUnderLeMatrix (E.det v) E.saturatedFiltration (E.z v) (E.R v) (E.int v)).2
  simp only [BinaryForms.Data.TotalDegreeTopCondition] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem comapDistinctEqAdd_2 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)) :
    E.toData.sectionCoeffCountAt a = j + 1 := by
  have hc : ⌈a⌉ = (E.sumR : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [BinaryForms.Data.sectionCoeffCountAt, hc]
  omega

theorem rangeBound_6 : ∑ j ∈ Finset.range (2 * E.sumR), (E.toData.saturatedHull (j + 1)).degree ≤ E.saturatedFiltration.ringHomEqSupport := by
  set f : ℝ → ℝ := fun a => (E.saturatedFiltration.step a).degree with hf
  have rEqZero : ∀ a, 0 ≤ f a := fun a => BinaryForms.SaturatedFamily.valueNonneg_33 _
  have hint : Integrable f := BinaryForms.MonotoneOnToRealTheory.integrableGtStep_6 E.saturatedFiltration
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.sumR)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hvalImpl : ∀ j, ∫ a in s j, f a = (E.toData.saturatedHull (j + 1)).degree := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData.saturatedHull (j + 1)).degree)
      (fun a ha => by simp only [hf]; rw [show E.saturatedFiltration.step a = E.toData.saturatedHull (E.toData.sectionCoeffCountAt a) from rfl,
        comapDistinctEqAdd_2 h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.sumR), (E.toData.saturatedHull (j + 1)).degree
      = ∑ j ∈ Finset.range (2 * E.sumR), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (hvalImpl j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.sumR), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall rEqZero)
    _ = E.saturatedFiltration.ringHomEqSupport := rfl

theorem aevalIdentityIdentity_6 (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem oneNeZeroSupportMonomial (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.subalgebraMvPolynomial ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [BinaryForms.Data.natDegreeNeEval, aevalIdentityIdentity_6 h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem valueEqZero_324 : h.onePoint (E.sections 0) = 0 := by
  have : h.e (Fin 0) (E.sections 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.onePoint, this, ← ArakelovDegree.trivEqDeg h.deg, ArakelovDegree.subEqZero_9, zero_div]

theorem addLePow_16 {d k R : ℝ} (hd1Impl : 1 ≤ d) (hk1Impl : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have hkkImpl : k ≤ k ^ 2 := by nlinarith
  have hValueEqZero_15 : 1 ≤ k * R := by nlinarith
  have hPowIdentity_396 : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have honeImpl : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, hValueEqZero_15⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem addBound_99 {c1 dEqAdd K Λ linearIndependentInProof_56 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (hCardLeR : dEqAdd = K) (hR2Impl : dEqAdd + 1 ≤ 2 * K)
    (hValueNonneg_145 : 0 ≤ linearIndependentInProof_56) (hLogBound_43 : linearIndependentInProof_56 ≤ 2 * Λ) : 2 * dEqAdd * (c1 * (dEqAdd + 1) * linearIndependentInProof_56) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst hCardLeR
  have h1 : (dEqAdd + 1) * linearIndependentInProof_56 ≤ (2 * dEqAdd) * (2 * Λ) := mul_le_mul hR2Impl hLogBound_43 hValueNonneg_145 (by linarith)
  have h2 : 0 ≤ 2 * dEqAdd * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end IntegralBiUnionFinsetVolumeRealIocTheory
end ZeroFreeHalfPlane.Field
