module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StarPosSpec
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
namespace LeOfTendstoOfTendstoSqueezeZeroTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (Λ : Frobenius K)

def lab (f : ℕ) (x : OneCoordFiltration M) : OneCoordFiltration M := (Λ.Q f)⁻¹ • roundedTruncation (f * Λ.q ^ f) (Λ.Q f • x)

theorem labEqZIdentity (f : ℕ) (x : OneCoordFiltration M) : Λ.Q f • lab Λ f x = roundedTruncation (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [lab, smul_smul, mul_inv_cancel₀ (Λ.starPos f).ne', one_smul]

theorem distBound_73 (f : ℕ) (x : OneCoordFiltration M) : dist (lab Λ f x) x ≤
    √M.mass / Λ.Q f + dist (x.truncate f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.starPos f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [Frobenius.Q, mul_comm]
  have h1 : dist (lab Λ f x) (x.truncate f) ≤ √M.mass / Λ.Q f := by
    calc dist (lab Λ f x) (x.truncate f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.truncate f).discretize 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.truncate f) := by
          rw [lab, roundedTruncation, hR, L2Filtration.mulIdentity_66 hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.truncate f) ((Λ.Q f • x.truncate f).discretize 1 0 one_pos) := by
          rw [RadialMetricAction.distIdentity, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.mass) := by
          gcongr
          exact L2Filtration.distLeMul one_pos _
      _ = √M.mass / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (lab Λ f x) (x.truncate f) x]

theorem tendstoGtLab (hq : 1 < Λ.q) (x : OneCoordFiltration M) : Tendsto (lab Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [Frobenius.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have hSupIdentity : Tendsto (fun f : ℕ => dist (x.truncate f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((L2Filtration.tendstoGeAtTop x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => distBound_73 Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.mass)).div_atTop hQ).add hSupIdentity)

private theorem tendstoGtAtTop_107 {a : ℝ≥0} {u : ℕ → OneCoordFiltration M} {y : OneCoordFiltration M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [RadialMetricAction.distIdentity] using hu.const_mul (a : ℝ)

private theorem matrixEqZero_178 (u : OnePoint K) : toZeroMatrix u 0 0 * (homogeneousCoords u).1 + toZeroMatrix u 0
    1 * (homogeneousCoords u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [toZeroMatrix, homogeneousCoords]

private theorem matrixNeZero_79 (t : OnePoint K) : onePointMatrix (toZeroMatrix t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [onePointMatrix, toZeroMatrix, Prod.ext_iff]

private theorem matrixNeZero_78 {u t : OnePoint K} (h : u ≠ t) :
    toZeroMatrix u 0 0 * (onePointMatrix (toZeroMatrix t)).1 + toZeroMatrix u 0 1 * (onePointMatrix (toZeroMatrix t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [onePointMatrix, toZeroMatrix, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)

def eNNRealIdentity (f : ℕ) : submonoidEnd Λ M := (Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f

theorem submonoidEndEq (f : ℕ) (s : OnePoint K) : (eNNRealIdentity Λ N z f).ringHomBound s = frobeniusFiber Λ N z s f := by
  rw [eNNRealIdentity, submonoidEnd.matrixMatrixIdentityEq, SaturatedFiltration.matrixTendstoNhdsUniqueEq, frobeniusFiber]

theorem labGt_2 (f : ℕ) : submonoidEnd.DegMatrixCondition N (fun v => lab Λ f (z v)) (eNNRealIdentity Λ N z f) := by
  classical
  have isIntegralInProof_184 : Λ.Q f • submonoidEnd.valuationBound_3^[f] (eNNRealIdentity Λ N z f) = (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0 := by
    refine submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
    rw [submonoidEnd.matrixMatrixIdentityEq, BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.valuationBoundIdentity_25, submonoidEndEq, frobeniusFiber, smul_smul,
      mul_inv_cancel₀ (Λ.starPos f).ne', one_smul, Frobenius.sIdentity_7, SaturatedFiltration.matrixTendstoNhdsUniqueEq]
    simp
  have H := Data.eRealSubmonoidEnd (frobeniusData Λ N z f) Λ (N.image (Λ.down f))
      (fun v => Λ.Q f • lab Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.down f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun hvImpl => ⟨(N.image (Λ.down f)).equivFin ⟨v, hvImpl⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.down f)).equivFin.symm w).2⟩)
    (fun v => matrixEqZero_178 _) (fun v => (labEqZIdentity Λ f _).symm)
  rw [← isIntegralInProof_184] at H
  exact BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.starPosSpec f H

omit [Infinite K] in
theorem negOneSmulNegNeZeroEq (c : SaturatedFiltration M) (s : OnePoint K) : c.fiber (onePointMatrix (toZeroMatrix s)) = c.fiber (homogeneousCoords s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : onePointMatrix (toZeroMatrix (OnePoint.infty : OnePoint K)) = (-1 : K) • homogeneousCoords OnePoint.infty := by
      simp [onePointMatrix, toZeroMatrix, homogeneousCoords]
    refine L2Filtration.ext (funext fun a => ?_)
    simp only [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp, h]
    exact SaturatedFamily.matrixMatrixIdentityEq _ _ (by norm_num)
  | coe a => simp [onePointMatrix, toZeroMatrix, homogeneousCoords]

omit [Infinite K] in
theorem offMemImage {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (frobeniusData Λ N z f).subalgebraMvPolynomial (onePointMatrix (toZeroMatrix (Λ.down f s))) := by
  classical
  refine ⟨matrixNeZero_79 _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.down f)).equivFin.symm v).2
  show toZeroMatrix _ 0 0 * _ + toZeroMatrix _ 0 1 * _ ≠ 0
  refine matrixNeZero_78 ?_
  rw [← hwv]
  exact fun e => hs (BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.injectiveInProof_24 f e ▸ hw)

theorem matrixBound_218 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : SaturatedFiltration M) :
    conePairing (eNNRealIdentity Λ N z f) (c.submonoidEnd_3 Λ f) / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • frobeniusFiber Λ N z s f) (c.submonoidEnd_3 Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.starPos f
  have hcard : (N.image (Λ.down f)).card = N.card :=
    Finset.card_image_of_injective _ (BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.injectiveInProof_24 f)
  have key := geOfTendstoEventuallyGtAtTopLe (frobeniusData Λ N z f) (by rw [hcard]; exact h2)
      (by rw [matrixEqOne_2]; exact one_ne_zero)
    (offMemImage Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [negOneSmulNegNeZeroEq] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.starPos f).ne']
  rw [eNNRealIdentity, RadialMetricAction.matrixIdentity_4, SaturatedFiltration.matrixIdentity_123, SaturatedFiltration.constSubmonoidEndEq, frobeniusFiber, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem tendstoGtAtTop_81 (η : submonoidEnd Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => submonoidEnd.isAdmissibleEqRange η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem matrixBound_86 {h : submonoidEnd Λ M} (hh : Tendsto (eNNRealIdentity Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : OneCoordFiltration M} (hx : Tendsto (frobeniusFiber Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : submonoidEnd Λ M) : conePairing h η / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendstoGtAtTop_81 Λ η
  have hl : Tendsto (fun n => conePairing (eNNRealIdentity Λ N z (f n)) ((c n).submonoidEnd_3 Λ (f n)) / ξ) atTop
      (𝓝 (conePairing h η / ξ)) :=
    (BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLim (hh.comp hf) hc).div_const _
  have hr := BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtMatrix_2 s (tendstoGtAtTop_107 (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => matrixBound_218 Λ N z h2 hs hξ h0 (f n) (c n)

end LeOfTendstoOfTendstoSqueezeZeroTheory
end ArithmeticProofFramework.ResidueGeometry
