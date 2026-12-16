module
public import P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.SupUnivEqISupInfUnivEqIInf
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
open RadialMetricAction
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {M' : FiniteMassSubmoduleSystem.{0} K}
  {U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M'} {C : ℝ}
theorem stepIff_3 {x : ∀ i, (M i).F} {y : M'.F} :
    StepIciData U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.idealInclusion fun i => (x i).step b := by
  refine ⟨fun h a => h (fun b => SubmoduleSystem.productSubmodulesSub fun i => (x i).step b) (fun _ _ => SubmoduleSystem.iffSubmoduleMemIInf_2) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (SubmoduleSystem.Sub.ext fun w => SubmoduleSystem.iffSubmoduleMemIInf_2.trans (hA b w).symm)
theorem StepIciData.isomorphicImpl {x : ∀ i, (M i).F} {y y' : M'.F} (h : StepIciData U x y) (h' : StepIciData U x y') : y = y' :=
  L2Filtration.ext (funext fun a => (stepIff_3.1 h a).trans (stepIff_3.1 h' a).symm)
theorem ofForallLamIdentity {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).LowStepFtopData R) : FilterDistCondition 𝒰 x :=
  L2Filtration.FilterDistCondition.lowInt R (.of_forall fun i => (h i).lamIdentity_2)
theorem filterBound_2 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, FilterDistCondition 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).truncate A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (L2Filtration.distBound_80 _ (Finset.le_sup hj)).trans (by linarith)
theorem FilterDistCondition.evalEqZero {x y : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (L2Filtration.distBound_80 _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (L2Filtration.distBound_80 _ (le_max_right A B)).trans (by linarith [hi.2])
theorem FilterDistCondition.filterLeB (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), radius (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : ArithmeticProofFramework.totalRank ((M i).Sub Unit) ≤ max C 0 := by
    rw [FiniteMassSubmoduleSystem.subEqCard_3, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((L2Filtration.lowIteEqLeft (x i) A).mulBoundInProof_97 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).truncate A) + dist ((x i).truncate A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold radius at h₁; linarith)
private theorem aIdentity_73 (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) {y : M'.F}
    (h : StepIciData U x y) : y = (U.subInProof_110 hC).mvPolynomialIffHyperfilter x :=
  L2Filtration.ext (funext fun a => (stepIff_3.1 h a).trans ((U.subInProof_110 hC).stepEqIio hx a).symm)
theorem FilterDistCondition.existsIntMeasurable (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M') (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) :
    ∃ y, StepIciData U x y :=
  ⟨(U.subInProof_110 hC).mvPolynomialIffHyperfilter x, stepIff_3.2 fun a => (U.subInProof_110 hC).stepEqIio hx a⟩
theorem StepIciData.tendstoGtLim (hC : ∀ i, (M i).mass ≤ C) {x x' : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) (hx' : FilterDistCondition 𝒰 x')
    {y y' : M'.F} (h : StepIciData U x y) (h' : StepIciData U x' y') :
    Tendsto (fun i => conePairing (x i) (x' i)) 𝒰 (𝓝 (conePairing y y')) := by
  rw [aIdentity_73 hC hx h, aIdentity_73 hC hx' h']
  exact (U.subInProof_110 hC).tendstoGtLim hx hx'
theorem StepIciData.filterLeDist (hC : ∀ i, (M i).mass ≤ C) {x x' : ∀ i, (M i).F} (hx : FilterDistCondition 𝒰 x) (hx' : FilterDistCondition 𝒰 x')
    {y y' : M'.F} (h : StepIciData U x y) (h' : StepIciData U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [aIdentity_73 hC hx h, aIdentity_73 hC hx' h']
  exact le_of_tendsto ((U.subInProof_110 hC).tendstoGtDist hx hx') hε
theorem StepIciData.smul {x : ∀ i, (M i).F} {y : M'.F} (h : StepIciData U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    StepIciData U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine stepIff_3.2 fun a => ?_
  rw [L2Filtration.stepBoundInProof hc, stepIff_3.1 h]
  simp only [L2Filtration.stepBoundInProof hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.idealInclusion fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.idealInclusion fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem stepIff_2 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.idealInclusion fun i => (x i).step a) = y.step a) :
    StepIciData U x y :=
  stepIff_3.2 fun a => by simp only [h]; exact y.left a
theorem StepIciData.idealInclusionEqIio {x : ∀ i, (M i).F} {y : M'.F} (h : StepIciData U x y) {R : ℕ} (hx : ∀ i, IsIntegerStepWithin (x i) R) (a : ℝ) :
    (U.idealInclusion fun i => (x i).step a) = y.step a := by
  rw [stepIff_3.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.monotoneIdealInclusion fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.idealInclusion fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.idealInclusion (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem StepIciData.mulGeValuation {x : ∀ i, (M i).F} {y : M'.F} (h : StepIciData U x y) {R : ℕ} (hx : ∀ i, IsIntegerStepWithin (x i) R) :
    IsIntegerStepWithin y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.idealInclusionEqIio hx]
  · exact congrArg U.idealInclusion (funext fun i => (hx i).1 a)
  · exact (congrArg U.idealInclusion (funext fun i => (hx i).2.1)).trans U.idealInclusionEqTop
  · exact (congrArg U.idealInclusion (funext fun i => (hx i).2.2)).trans U.clsEqBot
private theorem stepIdentity_4 [Infinite K] {N : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (E : Data N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.saturatedFiltration.fiber p).step a = (E.saturatedHullFamily (E.sectionCoeffCountAt a) (E.sectionCoeffCountAt a)).map (monomialRow p _) := by
  rw [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact E.isSaturatedIdentity _ hp
section CMFieldPropertiesImpl
variable {k : ℕ} {D : ∀ i, Data (M i) k} {D' : Data M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.idealInclusion fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem idealInclusionIdentity_28 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.idealInclusion fun i => piSubspace fun j => A j i) = piSubspace fun j => U.idealInclusion (A j) := by
  simp only [piSubspace]
  rw [U.idealInclusionIdentity_15]
  exact iInf_congr fun j => U.idealInclusionIdentity_6 _ _
include hg hR hz
theorem idealInclusionIdentity_26 (e : ℕ) : (U.idealInclusion fun i => (D i).sections e) = D'.sections e := by
  simp only [Data.sections, hg, hR]
  rw [U.idealInclusionIdentity_15]
  refine iInf_congr fun v => ?_
  rw [U.idealInclusionIdentity_4, idealInclusionIdentity_28]
  exact congrArg _ (congrArg piSubspace (funext fun j => hz v _))
theorem idealInclusionIdentity_24 (e e' : ℕ) : (U.idealInclusion fun i => (D i).generatedSections e e') = D'.generatedSections e e' := by
  simp only [Data.generatedSections]
  rw [U.idealInclusionIdentity_16]
  exact iSup_congr fun j => by rw [U.idealInclusionIdentity_4, idealInclusionIdentity_26 hg hR hz]
theorem idealInclusionIdentity_27 (e e' : ℕ) : (U.idealInclusion fun i => (D i).saturatedHullFamily e e') = D'.saturatedHullFamily e e' := by
  have hCardLeR : ∀ i, (D i).sumR = D'.sumR := fun i => by simp only [Data.sumR, hR]
  have hl : ∀ i, (D i).vanishingPoly = D'.vanishingPoly := fun i => by simp only [Data.vanishingPoly, hg, hR]
  have h : ∀ i, (D i).saturatedHullFamily e e' = ((D i).generatedSections (min e (2 * D'.sumR + 1)) (e' + 2 * D'.sumR)).comap
      (polyMulMatrix D'.vanishingPoly e' (e' + 2 * D'.sumR)) := fun i => by simp only [Data.saturatedHullFamily]; rw [hl i, hCardLeR i]
  rw [funext h, U.idealInclusionIdentity_6, idealInclusionIdentity_24 hg hR hz]; rfl
theorem idealInclusionEqStep [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.idealInclusion fun i => ((D i).saturatedFiltration.fiber p).step a) = (D'.saturatedFiltration.fiber p).step a := by
  have hidx : ∀ i, (D i).sectionCoeffCountAt a = D'.sectionCoeffCountAt a := fun i => by simp only [Data.sectionCoeffCountAt, Data.sumR, hR]
  have h : ∀ i, ((D i).saturatedFiltration.fiber p).step a = ((D i).saturatedHullFamily (D'.sectionCoeffCountAt a) (D'.sectionCoeffCountAt a)).map (monomialRow p _) :=
    fun i => by rw [stepIdentity_4 _ hp, hidx]
  rw [funext h, U.idealInclusionIdentity_4, idealInclusionIdentity_27 hg hR hz, stepIdentity_4 _ hp]
end CMFieldPropertiesImpl
end ArithmeticProofFramework.BinaryForms
