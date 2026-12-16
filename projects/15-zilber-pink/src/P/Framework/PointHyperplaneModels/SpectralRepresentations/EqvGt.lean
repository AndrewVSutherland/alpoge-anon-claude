module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Spec

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory.Spec
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : PointHyperplaneModel a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem castDiv : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem measurableInvSuppGt : IntegralIdentityLogCondition S.n fun x => x⁻¹ := by
  refine .memLpOfBound measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem submonoidLeIntegral {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : IntegralIdentityLogCondition S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    submonoidInProof_7 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (pairing X (S.J.I ψ) - pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht0Impl := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp ht0Impl).le]
  have hptImpl : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have mvPolynomialInlIdentityMem := (polynomialIdentity_35 (n := S.n) (p := p) t).smul c
  have posOfNeZero := measurableInvSuppGt S hlo
  have ofRealIdentity_2 := posOfNeZero.intermediateFieldGt mvPolynomialInlIdentityMem (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, polynomialIdentity_2]
    split_ifs with h
    · rw [hptImpl]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * polynomialIdentity_2 p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (eqvInProof (S.J.eqvSmul c (polynomialIdentity_35 t) mvPolynomialInlIdentityMem (.of_forall fun _ => rfl))) ?_
    simpa only [PointHyperplaneModel.mulIdentity_29, c, PointHyperplaneModel.xIdentity_5,
      inv_mul_cancel₀ (by simp [mul_pos hp ht0Impl] : (p * t).toNNReal ≠ 0)] using eqvInProof_2 X
  have key := addBound_148 hD (S.J.boxCondition_4 mvPolynomialInlIdentityMem ofRealIdentity_2 posOfNeZero (.of_forall fun x => by ring)) (S.base posOfNeZero).symm
    (S.J.compat mvPolynomialInlIdentityMem hψ) (S.base hψ).symm (S.J.compat posOfNeZero hψ)
  rw [S.J.matrixInProof ofRealIdentity_2 hψ] at key
  have hI := integral_mono_ae (ofRealIdentity_2.integrableGtGaussianReal hψ) (hψ.integrableInProof.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, polynomialIdentity_2, h2, ↓reduceIte]
    rw [hptImpl, inv_sub_inv hx'.ne' ht0Impl.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem detEqOne_2 : Le (S.J.I fun x => x⁻¹) X := by
  have posOfNeZero := measurableInvSuppGt S hlo
  have hF := valueNonpos_8 (castDiv hlo) one_pos S.supp
    (fun φ => submonoidInProof_7 X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (pairing X (S.J.I φ) - pairing (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.boxCondition_4 hφ hψ hχ (.of_forall h)
      linarith [submonoidBound_3 hs X (S.J.I fun x => x⁻¹), addIdentity_161 hs (S.base hφ) (S.base hψ),
        addIdentity_161 hs (S.J.compat hφ posOfNeZero) (S.J.compat hψ posOfNeZero)])
    (fun δ _ t ht φ hφ hs => submonoidLeIntegral S hlo ht hφ hs) posOfNeZero
  beta_reduce at hF
  exact setoidConditionEqOrNe (S.base posOfNeZero) (by linarith)

omit hlo in
theorem mulLePolynomialIdentity {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : Compatible X W)
    (h : Compatible (S.J.I (polynomialIdentity_2 p s)) W) :
    s * pairing X W ≤ pairing (S.J.I (polynomialIdentity_2 p s)) W := by
  have := (S.lower s hs).leAddOfNonnegRightValueNonnegLe (xIdentitySmul hX _) h
  rwa [mulIdentity_49, Real.coe_toNNReal _ h0] at this

theorem subLeIntegral_2 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : IntegralIdentityLogCondition S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    pairing X (S.J.I ψ) - pairing (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have mvPolynomialInlIdentityMem := polynomialIdentity_35 (n := S.n) (p := p) (t - δ)
  have posOfNeZero := measurableInvSuppGt S hlo
  have h1 := mulLePolynomialIdentity S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat mvPolynomialInlIdentityMem hψ)
  have e1 : ∫ x, polynomialIdentity_2 p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [polynomialIdentity_2, not_le.2 (hx h).1])
  rw [S.J.matrixInProof mvPolynomialInlIdentityMem hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.integrableInProof.const_mul (t - δ)⁻¹).sub (posOfNeZero.integrableGtGaussianReal hψ))
    (hψ.integrableInProof.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.integrableInProof.const_mul _) (posOfNeZero.integrableGtGaussianReal hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.matrixInProof posOfNeZero hψ]
  linarith

theorem eqvGt : Eqv (S.J.I fun x => x⁻¹) X := by
  have posOfNeZero := measurableInvSuppGt S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have mvPolynomialInlIdentityMem := polynomialIdentity_35 (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := detEqOne_2 S hlo
  have hF := valueNonpos_8 (castDiv hlo) h2 S.supp
    (fun φ => pairing X (S.J.I φ) - pairing (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.boxCondition_4 hφ hψ hχ (.of_forall h)
      linarith [addIdentity_161 hs (S.base hφ) (S.base hψ),
        addIdentity_161 hs (S.J.compat hφ posOfNeZero) (S.J.compat hψ posOfNeZero)])
    (fun δ hδ t ht φ hφ hs => subLeIntegral_2 S hlo hδ ht hφ hs) mvPolynomialInlIdentityMem
  beta_reduce at hF
  have hZP := S.J.compat posOfNeZero mvPolynomialInlIdentityMem
  have hSchemeEqO := hO.topBoxCondition_2 hZP (S.base mvPolynomialInlIdentityMem).symm
  have hIsIntegralEqBy_5 := eqvInProof_22 hO
  have h1 := mulLePolynomialIdentity S h2.le (by linarith [castDiv (p := p) hlo]) hIsIntegralEqBy_5 hSchemeEqO.symm
  have h4 : pairing X O ≤ 0 := by nlinarith [hO.tendstoGtAtTop_4 hZP hSchemeEqO, matrixIdentityEq_4 (S.J.I (polynomialIdentity_2 p (lo / 2))) O]
  refine eqvInProof_16 (S.base posOfNeZero) ?_
  linarith [hO.tendstoGtAtTop_4 (S.base posOfNeZero) hIsIntegralEqBy_5.symm, hO.tendstoGtAtTop_4 (topConstSmul (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.tendstoGtAtTop_4 hO.1 (topConstSmul O),
    hO.1.valueNonneg_57, matrixIdentityEq_4 (S.J.I fun x => x⁻¹) X, matrixIdentityEq_4 O (S.J.I fun x => x⁻¹), matrixIdentityEq_4 O X]

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory.Spec
