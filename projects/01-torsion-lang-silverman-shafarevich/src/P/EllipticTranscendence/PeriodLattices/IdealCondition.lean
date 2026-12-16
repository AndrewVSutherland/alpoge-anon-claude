import Mathlib
import P.EllipticTranscendence.PeriodLattices.WeierstrassP
import P.EllipticTranscendence.PeriodLattices.PeriodPair

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.J.PeriodPairLatticeTheory_2

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem riemannZetaIdentity_3 : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.riemannZetaEqPow]
    ring
  · rw [IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.riemannZetaEqPow]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem powDistinct_35 (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ h).g₂ ^ 3 - 27 * (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ h).g₃ ^ 2 ≠ 0 ∧
      JInvariantUnlikelyIntersections.P.germInProof (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ h) = JInvariantUnlikelyIntersections.discriminantInProof τ := by
  obtain ⟨hα, hβ⟩ := riemannZetaIdentity_3
  set α : ℂ := 60 * (2 * riemannZeta 4) with hLogIdentity_17
  set β : ℂ := 140 * (2 * riemannZeta 6) with hAddIdentity_9
  have hG := IsogenyEstimates.TranscendenceMethod.periodPair_24 (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ h) τ rfl rfl
  have hA : (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, hLogIdentity_17]
    ring
  have hB : (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, hAddIdentity_9]
    ring
  have h6Impl : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * h6Impl
  have hd0Impl : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact hd0Impl, ?_⟩
  rw [JInvariantUnlikelyIntersections.P.germInProof, hA, hB, hd, JInvariantUnlikelyIntersections.discriminantInProof, div_eq_div_iff hd0Impl hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem lamBound_14 (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      JInvariantUnlikelyIntersections.P.germInProof L' = JInvariantUnlikelyIntersections.P.germInProof L := by
  obtain ⟨e2, e3Impl⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_21 L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, e3Impl]; ring, ?_⟩
  rw [JInvariantUnlikelyIntersections.P.germInProof, JInvariantUnlikelyIntersections.P.germInProof, e2, e3Impl,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem powDistinct_41 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ JInvariantUnlikelyIntersections.P.germInProof L = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (L.ω₂ / L.ω₁) := by
  have h1 := IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.valueNeZero_183 L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := powDistinct_35 τ hτ
  obtain ⟨sd, sj⟩ := lamBound_14 (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq τ).symm

theorem leAntisymmLogEq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.unfoldPeriodPairEq L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.unfoldPeriodPairEq L L' h]

theorem powNeZero_2 (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.latticeIdentity_3 L
  obtain ⟨e2, e3Impl⟩ := leAntisymmLogEq L L' hL.symm
  rw [e2, e3Impl]
  exact (powDistinct_41 L' hpos).1

theorem powIdentity_667 (L : PeriodPair) (l : ℂ) (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) :
    JInvariantUnlikelyIntersections.P.germInProof L = (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ := by
  rw [← IsogenyEstimates.TranscendenceMethod.U.weierstrassCurveIdentity L l h]
  have hc : (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L (IsogenyEstimates.arrIdentity l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5]
    ring
  have hD : (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L (IsogenyEstimates.arrIdentity l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5]
    ring
  rw [hc, hD, JInvariantUnlikelyIntersections.P.germInProof]
  ring

theorem sNeLattice (L L' : PeriodPair) (hj : JInvariantUnlikelyIntersections.P.germInProof L = JInvariantUnlikelyIntersections.P.germInProof L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, hL1Impl, hpos⟩ := IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.latticeIdentity_3 L
  obtain ⟨e2, e3Impl⟩ := leAntisymmLogEq L L1 hL1Impl.symm
  have hA := powNeZero_2 L1
  have ha := powNeZero_2 L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [JInvariantUnlikelyIntersections.P.germInProof, JInvariantUnlikelyIntersections.P.germInProof, e2, e3Impl, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, hs2Impl, hEquivIdentity⟩ := IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.sNePow _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, f3Impl⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_21 L1 (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 _ _ hp) s hs rfl rfl
  have submoduleSpanInProof_52 : (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 _ _ hp).lattice = L'.lattice :=
    JInvariantUnlikelyIntersections.J.weierstrassPInProof_4 _ L' (by rw [f2, hs2Impl]) (by rw [f3Impl, hEquivIdentity])
  refine ⟨s, hs, ?_⟩
  rw [← submoduleSpanInProof_52, ← hL1Impl]
  have hmapImpl : (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [hmapImpl, Submodule.map_coe]
  rfl

theorem aIdentity_31 (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have himImpl := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at himImpl
  have ha : a = 0 := by
    rcases mul_eq_zero.mp himImpl with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem divOneImPos : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2 := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := sNeLattice (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ)
    (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ' hτ') (by rw [(powDistinct_35 τ hτ).2, (powDistinct_35 τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have prodEqMul : (τ' : ℂ) ∈ (fun z => s * z) '' ((IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have maxLeMaxRightMap : s ∈ ((IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have modelInProof : s * (τ : ℂ) ∈ ((IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨x2Impl, hx2, e2⟩ := prodEqMul
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, hrtImpl⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨complexInProof_21, n1, h3⟩ := PeriodPair.mem_lattice.mp maxLeMaxRightMap
  obtain ⟨complexInProof_20, n2Impl, h4⟩ := PeriodPair.mem_lattice.mp modelInProof
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = x2Impl at hrtImpl
  change (complexInProof_21 : ℂ) * 1 + n1 * τ' = s at h3
  change (complexInProof_20 : ℂ) * 1 + n2Impl * τ' = s * τ at h4
  have E1Impl : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← hrtImpl, mul_one]
  have i1Impl := aIdentity_31 τ' (a := r * n1 + t * n2Impl - 1) (b := r * complexInProof_21 + t * complexInProof_20) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have i2Impl := aIdentity_31 τ' (a := p * n1 + q * n2Impl) (b := p * complexInProof_21 + q * complexInProof_20 - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + E1Impl)
  have hdetImpl : (t * p - r * q) * (n2Impl * complexInProof_21 - complexInProof_20 * n1) = 1 := by
    have ha : r * n1 + t * n2Impl = 1 := by linarith [i1Impl.1]
    have hb : r * complexInProof_21 + t * complexInProof_20 = 0 := i1Impl.2
    have hc : p * n1 + q * n2Impl = 0 := i2Impl.1
    have hd : p * complexInProof_21 + q * complexInProof_20 = 1 := by linarith [i2Impl.2]
    linear_combination (p * complexInProof_21 + q * complexInProof_20) * ha + hd - (r * complexInProof_21 + t * complexInProof_20) * hc
  have hpmImpl : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hdetImpl
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * E1Impl - ((p : ℂ) + q * τ) * E2
  have hKeyIdentity_13 := congrArg Complex.re key
  have lieAlgebraIsKilling_3 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at hKeyIdentity_13 lieAlgebraIsKilling_3
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * lieAlgebraIsKilling_3 - (q : ℝ) * τ.im * hKeyIdentity_13
  have hdet1 : t * p - r * q = 1 := by
    rcases hpmImpl with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at E1Impl
    exact zero_ne_one E1Impl
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact hdet1⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem powDistinctPowIdentity : JInvariantUnlikelyIntersections.P.PeriodPairLIdentityCondition :=
  ⟨fun L h => (powDistinct_41 L h).2, powIdentity_667, sNeLattice⟩

end

end JInvariantUnlikelyIntersections.J.PeriodPairLatticeTheory_2

namespace JInvariantUnlikelyIntersections.J

theorem periodPair_13 : JInvariantUnlikelyIntersections.P.PeriodPairLIdentityCondition := PeriodPairLatticeTheory_2.powDistinctPowIdentity

theorem periodPair_11 : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2 := PeriodPairLatticeTheory_2.divOneImPos

theorem idealCondition_4 : JInvariantUnlikelyIntersections.P.IdealCondition := ⟨weierstrassPInProof_4, periodPair_13, periodPair_11⟩

end JInvariantUnlikelyIntersections.J
