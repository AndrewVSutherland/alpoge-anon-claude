module
public import P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.TendstoIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) (s : OnePoint K)

private theorem filterBound_4 {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem matrixBound_185 {V : OneCoordFiltration M} (h : conePairing V (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) (a : ℝ) :
    conePairing (L2Filtration.ofLatticeElement (V.step a)) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement (V.step a)) (z v) :=
  L2Filtration.matrixBound_80 N (fun _ => PerfectRingLaxTheory.matrixBound_63 p N z s _) (sumIdentity_12 p N z s) h a
theorem stepConditionIdentity_7 (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (h : ∀ j, conePairing (L2Filtration.ofLatticeElement (C.c j)) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement (C.c j)) (z v)) :
    C.stepCondition_4 (frobeniusLimit p N z s) = frobeniusLimit p N (fun v => C.stepCondition_4 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := castSuccIffApp C
  have hm : ∀ x : M.F, (C.stepCondition_4 x).firstMoment = x.firstMoment := fun x => L2Filtration.measurableSndEq _ _ _ x
  refine L2Filtration.xEqY_7 (fun a => PerfectRingLaxTheory.stepBoundInProof_31 p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.subInProof_32 Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, sumIdentity_12, le_refl]
theorem distBound_143 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : OneCoordSub M, FiniteMassSubmoduleSystem.rank O ≤ δ →
    dist (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) s) (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := PerfectRingLaxTheory.distBound_29 N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, radius ((z v).truncate A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => valueNonneg ((z v).truncate A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(FiniteMassSubmoduleSystem.rank O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (PerfectRingLaxTheory.distLeCard_14 p N (fun v => (z v).truncate A) s A.coe_nonneg
    (fun v _ => L2Filtration.lowIteEqLeft (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (distBound_8 p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) (fun v => constantCoeffMemRange ⊤ O le_top ((z v).truncate A)) s).trans
    (Finset.sum_le_sum fun v _ => distBound_96 ⊤ O le_top (z v) ((z v).truncate A))
  have h3 := (distBound_96 ⊤ O le_top _ _).trans (distBound_8 p N (fun v => (z v).truncate A) z s)
  simp only [dist_comm ((z _).truncate A)] at h3
  linarith [dist_triangle4 (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) s)
    (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top ((z v).truncate A)) s) (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N (fun v => (z v).truncate A) s))
    (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z s)), dist_comm (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top ((z v).truncate A)) s)
    (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N (fun v => (z v).truncate A) s))]
theorem distBound_215 (A : ℝ≥0) : dist (frobeniusLimit p N z s) ((frobeniusLimit p N z s).truncate (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).truncate A) := by
  have hw : (frobeniusLimit p N (fun v => (z v).truncate A) s).LowStepFtopData ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact PerfectRingLaxTheory.cardInProof_58 p N _ s fun v _ => L2Filtration.lowIteEqLeft (z v) A
  exact (L2Filtration.distBound_53 hw).trans (by gcongr; exact distBound_8 p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {M' : FiniteMassSubmoduleSystem.{0} K} (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem filterBoundCardGt (hx : ∀ v ∈ N, FilterDistCondition 𝒰 (x v)) : FilterDistCondition 𝒰 fun i => frobeniusLimit p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := filterBound_2 N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (distBound_215 p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact filterBound_4 hε _
theorem distCardGt (hx : ∀ v ∈ N, FilterDistCondition 𝒰 (x v)) (y : OnePoint K → OneCoordFiltration M') (hy : ∀ v ∈ N, StepIciData U (x v) (y v)) :
    StepIciData U (fun i => frobeniusLimit p N (fun v => x v i) s) (frobeniusLimit p N y s) := by
  obtain ⟨L, hL⟩ := FilterDistCondition.existsIntMeasurable U hC (filterBoundCardGt p N s hC x hx)
  suffices e : L = frobeniusLimit p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, valuationAlgebraMap_5⟩ := PerfectRingLaxTheory.tendstoIdentity p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have hLeTop : ∀ v, FilterDistCondition 𝒰 (w v) := fun v => ofForallLamIdentity fun i => PerfectRingLaxTheory.lowTopLeIff (hw v i)
  have hPowIdentity_685 : ∀ v, FilterDistCondition 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    ofForallLamIdentity (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (PerfectRingLaxTheory.lowTopLeIff (hw v i)).smul _
  choose y' hy' using fun v => FilterDistCondition.existsIntMeasurable U hC (hLeTop v)
  have d1 : dist L (frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine StepIciData.filterLeDist hC (filterBoundCardGt p N s hC x hx) (filterBoundCardGt p N s hC _ fun v _ => hPowIdentity_685 v) hL
      (PerfectRingLaxTheory.powGt_19 p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (valuationAlgebraMap_5.mono fun i hi => ?_)
    refine (distBound_8 p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (frobeniusLimit p N y s) ≤ N.card * δ := by
    refine (distBound_8 p N _ _ s).trans
      ((Finset.sum_le_sum fun v hvImpl => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact StepIciData.filterLeDist hC (hx v hvImpl) (hPowIdentity_685 v) (hy v hvImpl) ((hy' v).smul hc) (valuationAlgebraMap_5.mono fun i hi => hi v hvImpl)
  linarith [dist_triangle L (frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (frobeniusLimit p N y s),
    filterBound_4 hε N.card]
omit hC [Infinite K] in
theorem _root_.ArithmeticProofFramework.BinaryForms.iffKeySubmoduleSystem {x : ∀ i, (M i).F} (hx : L2Filtration.FilterDistCondition 𝒰 x) (y : M'.F) : StepIciData U x y ↔ y = U.mvPolynomialIffHyperfilter x := by
  have h : StepIciData U x (U.mvPolynomialIffHyperfilter x) := stepIff_3.2 fun a => (U.subInProof_35 Unit).stepEqIio hx a
  exact ⟨fun h' => h'.isomorphicImpl h, fun e => e ▸ h⟩
theorem ultraUltrafilterGt (hx : ∀ v ∈ N, L2Filtration.FilterDistCondition 𝒰 (x v)) :
    frobeniusLimit p N (fun v => U.mvPolynomialIffHyperfilter (x v)) s = U.mvPolynomialIffHyperfilter fun i => frobeniusLimit p N (fun v => x v i) s :=
  (iffKeySubmoduleSystem U (filterBoundCardGt p N s hC x hx) _).1
    (distCardGt p N s U hC x hx _ fun v hvImpl => (iffKeySubmoduleSystem U (hx v hvImpl) _).2 rfl)
end Ultra
theorem appGtGt {I : Type} {𝒰 : Ultrafilter I} (C : I → M.SubAntiAntitoneCastSuccLeSuccData) {M' : FiniteMassSubmoduleSystem.{0} K}
    (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) M') {V : OneCoordFiltration M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : conePairing V (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) :
    (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration (frobeniusLimit p N z s) =
      frobeniusLimit p N (fun v => (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration (z v)) s := by
  have hgr : ∀ i, (C i).valueNonnegPolynomialLe.mapFiltration (frobeniusLimit p N z s) = frobeniusLimit p N (fun v => (C i).valueNonnegPolynomialLe.mapFiltration (z v)) s := fun i =>
    stepConditionIdentity_7 p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [L2Filtration.topIdentity_3, sumIdentity_12, le_refl]
      · simp only [L2Filtration.botEqZero, matrixEqZero_2, Finset.sum_const_zero, le_refl]
      · exact matrixBound_185 p N z s h t
  have hENNRealGt : ∀ i, (C i).grImpl.mass ≤ M.mass := fun i => by
    have hlg := (C i).valueNonnegPolynomialLe.rank_app Unit ⊤; rw [(C i).valueNonnegPolynomialLe.app_top Unit] at hlg; exact hlg.le
  rw [FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appGt U _ (frobeniusLimit p N z s), funext hgr, ← ultraUltrafilterGt p N s U hENNRealGt (fun v i => (C i).valueNonnegPolynomialLe.mapFiltration (z v))
    fun v _ => FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt (𝒰 := 𝒰) (fun i => (C i).valueNonnegPolynomialLe) (z v)]
  exact rangeConditionOnePointEq p N _ _ s fun v _ => (FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.appGt U _ (z v)).symm
end ArithmeticProofFramework.ResidueGeometry
