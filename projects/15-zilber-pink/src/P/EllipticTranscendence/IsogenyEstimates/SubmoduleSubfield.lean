import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleFinrankCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.UnfoldIsSeparable
import P.EllipticTranscendence.IsogenyEstimates.PowIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L.MapOneEqZeroDerivTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem inverseIdentity_4 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem affineIdentity {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem affineIdentity_5 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem valuationIdentity_146 {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section periodPair_42

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1Impl : L) (hx : x1 ∈ O) (hy : y1Impl ∈ O)

def submoduleSubfield_32 : submoduleSubfield O x1 y1Impl hx hy →+* L := (algebraMap O L).comp (isLocalizationLift O x1 y1Impl hx hy)

theorem algebraMapIdentity_129 (p : MvPolynomial (Fin 2) O) :
    isLocalizationLift O x1 y1Impl hx hy (algebraMap _ (submoduleSubfield O x1 y1Impl hx hy) p) = mvPolynomialInProof_124 O x1 y1Impl hx hy p := by
  unfold isLocalizationLift; exact IsLocalization.lift_eq _ _

theorem submoduleSubfieldEqX1 : submoduleSubfield_32 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) = x1 := by
  simp [submoduleSubfield_32, submoduleSubfield_22, algebraMapIdentity_129, mvPolynomialInProof_124]

theorem submoduleSubfieldIdentity_15 : submoduleSubfield_32 O x1 y1Impl hx hy (submoduleSubfield_4 O x1 y1Impl hx hy) = y1Impl := by
  simp [submoduleSubfield_32, submoduleSubfield_4, algebraMapIdentity_129, mvPolynomialInProof_124]

theorem isUnitInProof_31 (a : submoduleSubfield O x1 y1Impl hx hy) (h : IsUnit (isLocalizationLift O x1 y1Impl hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (submoduleSubfield O x1 y1Impl hx hy) p s
  have hs : IsUnit (mvPolynomialInProof_124 O x1 y1Impl hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (mvPolynomialInProof_124 O x1 y1Impl hx hy p) := by
    have := congrArg (isLocalizationLift O x1 y1Impl hx hy) hspec
    rw [map_mul, algebraMapIdentity_129, algebraMapIdentity_129] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (submoduleSubfield O x1 y1Impl hx hy) (idealMvPolynomial_4 O x1 y1Impl hx hy) p s).2 hpc

theorem isUnitInProof_81 (a : submoduleSubfield O x1 y1Impl hx hy) (h : O.valuation (submoduleSubfield_32 O x1 y1Impl hx hy a) = 1) : IsUnit a :=
  isUnitInProof_31 O x1 y1Impl hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem submoduleSubfieldIdentity_10 (hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1))) :
    submoduleSubfield_4 O x1 y1Impl hx hy ^ 2 = submoduleSubfield_22 O x1 y1Impl hx hy ^ 3 - (1 + submoduleSubfield_3 O x1 y1Impl hx hy) * submoduleSubfield_22 O x1 y1Impl hx hy ^ 2 +
      submoduleSubfield_3 O x1 y1Impl hx hy * submoduleSubfield_22 O x1 y1Impl hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold submoduleSubfield_3
  linear_combination (-(submoduleSubfield_4 O x1 y1Impl hx hy ^ 2)) * h

theorem submoduleSubfieldIdentity_16 (u : submoduleSubfield O x1 y1Impl hx hy) :
    submoduleSubfield_23 O x1 y1Impl hx hy u = 3 * u ^ 2 - 2 * (1 + submoduleSubfield_3 O x1 y1Impl hx hy) * u + submoduleSubfield_3 O x1 y1Impl hx hy := by
  simp [submoduleSubfield_23, submoduleZMod_10]; ring

theorem toAffineNonsingular_6 {E : Type} [Field E] (α : submoduleSubfield O x1 y1Impl hx hy →+* E) (l' : E)
    (hl : α (submoduleSubfield_3 O x1 y1Impl hx hy) = l') (isUnitInProof_124 : IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy))
    (hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1))) :
    (weierstrassCurveSubmodule l').toAffine.Nonsingular (α (submoduleSubfield_22 O x1 y1Impl hx hy)) (α (submoduleSubfield_4 O x1 y1Impl hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (submoduleSubfieldIdentity_10 O x1 y1Impl hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [weierstrassCurveSubmodule, arrIdentity]
    linear_combination this
  · have := (isUnitInProof_124.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [weierstrassCurveSubmodule] using this

theorem isUnitEqPoint {E : Type} [Field E] [DecidableEq E] (α : submoduleSubfield O x1 y1Impl hx hy →+* E) (l' : E)
    (hl : α (submoduleSubfield_3 O x1 y1Impl hx hy) = l') (isUnitInProof_124 : IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy))
    (h1 : (weierstrassCurveSubmodule l').toAffine.Nonsingular (α (submoduleSubfield_22 O x1 y1Impl hx hy)) (α (submoduleSubfield_4 O x1 y1Impl hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((submoduleSubfield_24 O x1 y1Impl hx hy j).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) →
      ∃ hi : (weierstrassCurveSubmodule l').toAffine.Nonsingular (α (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1)
          (α (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (submoduleSubfield_4 O x1 y1Impl hx hy) ≠ (weierstrassCurveSubmodule l').toAffine.negY (α (submoduleSubfield_22 O x1 y1Impl hx hy)) (α (submoduleSubfield_4 O x1 y1Impl hx hy)) := by
    have h0 := (isUnitInProof_124.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, weierstrassCurveSubmodule]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (weierstrassCurveSubmodule l').toAffine.Nonsingular (α (submoduleSubfield_24 O x1 y1Impl hx hy 2).1) (α (submoduleSubfield_24 O x1 y1Impl hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have hslImpl := slope_of_Y_ne (W := (weierstrassCurveSubmodule l').toAffine) rfl hay
    apply affineIdentity_5
    · show α ((weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_22 O x1 y1Impl hx hy)
        (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy))) = _
      rw [hslImpl, submoduleSubfieldIdentity_16]
      simp only [addX, negY, weierstrassCurve_15, weierstrassCurveSubmodule, arrIdentity, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, inverseIdentity_4 α _ isUnitInProof_124, hl]
      ring
    · show α ((weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addY (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_22 O x1 y1Impl hx hy)
        (submoduleSubfield_4 O x1 y1Impl hx hy)
        (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy))) = _
      rw [hslImpl, submoduleSubfieldIdentity_16]
      simp only [addY, negAddY, addX, negY, weierstrassCurve_15, weierstrassCurveSubmodule, arrIdentity, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, inverseIdentity_4 α _ isUnitInProof_124, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (weierstrassCurveSubmodule l').toAffine.Nonsingular (α (submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).1)
        (α (submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have hNeInProof : α (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 ≠ α (submoduleSubfield_22 O x1 y1Impl hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne hNeInProof]
    have hslImpl := slope_of_X_ne (W := (weierstrassCurveSubmodule l').toAffine) (y₁ := α (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2)
      (y₂ := α (submoduleSubfield_4 O x1 y1Impl hx hy)) hNeInProof
    apply affineIdentity_5
    · show α ((weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 (submoduleSubfield_22 O x1 y1Impl hx hy)
        (((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
          Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy))) = _
      rw [hslImpl]
      simp only [addX, weierstrassCurve_15, weierstrassCurveSubmodule, arrIdentity, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, inverseIdentity_4 α _ hu2, hl]
      ring
    · show α ((weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addY (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 (submoduleSubfield_22 O x1 y1Impl hx hy)
        (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2
        (((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
          Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy))) = _
      rw [hslImpl]
      simp only [addY, negAddY, addX, negY, weierstrassCurve_15, weierstrassCurveSubmodule, arrIdentity, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, inverseIdentity_4 α _ hu2, hl]
      ring

end periodPair_42

end

end IsogenyEstimates.L.MapOneEqZeroDerivTheory

namespace IsogenyEstimates.L.MapOneEqZeroDerivTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem valuationLeOne_46 (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem valuationIdentity_54 (O : ValuationSubring L) (N : ℕ) (valuationInProof_104 : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  valuationIdentity_146 O 2 N (by exact_mod_cast valuationLeOne_46 O 2) (valuationLeOne_46 O N) valuationInProof_104

theorem pointIdentity_10 {l a : L} (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact affineIdentity rfl (by simp [negY, weierstrassCurveSubmodule])

variable [DecidableEq L]

theorem pointEqZero_5 {l a : L} (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← pointIdentity_10 h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem x1Membership (hint : IsogenyEstimates.C.SubmoduleCharZeroCondition_5) (analyticAtInProof x1 y1Impl : L) (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (hordImpl : addOrderOf (Point.some x1 y1Impl h) = N)
    (hU : ValuationAnalyticAtCondition O analyticAtInProof N) : x1 ∈ O ∧ y1Impl ∈ O := by
  obtain ⟨valuationInProof_104, -, hvl, hAddX⟩ := hU
  have wittVector_115 : N • Point.some x1 y1Impl h = 0 := hordImpl ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 y1Impl h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O analyticAtInProof N (by omega) valuationInProof_104 hvl hAddX _ wittVector_115 hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff y1Impl).1 h2⟩

theorem valuationIsUnit (hyuImpl : IsogenyEstimates.C.SubmoduleCharZeroCondition_6) (hdiff : IsogenyEstimates.C.SubmoduleCharZeroCondition_4) (analyticAtInProof x1 y1Impl : L)
    (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (hordImpl : addOrderOf (Point.some x1 y1Impl h) = N) (hU : ValuationAnalyticAtCondition O analyticAtInProof N) (hx : x1 ∈ O) (hy : y1Impl ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation y1Impl = 1 ∧
      IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy) ∧ IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)) ∧
      submoduleSubfield_32 O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy) = analyticAtInProof ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((submoduleSubfield_24 O x1 y1Impl hx hy i).1 - submoduleSubfield_22 O x1 y1Impl hx hy) := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = Point.some x1 y1Impl h := ⟨_, rfl⟩
  rw [← hPdef] at hordImpl
  obtain ⟨valuationInProof_104, -, hvl, hAddX⟩ := hU
  have hAlgebraMapNeZero : analyticAtInProof ≠ 0 := by rintro rfl; simp at hvl
  have hl1Impl : analyticAtInProof ≠ 1 := by rintro rfl; simp at hAddX
  have hNpos : 0 < N := by omega
  have wittVector_115 : N • P = 0 := hordImpl ▸ addOrderOf_nsmul_eq_zero _
  have hsmImpl : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (hordImpl ▸ hi)
  have hP0 : P ≠ 0 := by simpa using hsmImpl 1 one_pos (by omega)
  obtain ⟨hv2Impl, -⟩ := valuationIdentity_54 O N valuationInProof_104
  have hyv : O.valuation y1Impl = 1 := by
    have := hyuImpl L O analyticAtInProof N hNpos valuationInProof_104 hvl hAddX P wittVector_115 hP0 (hsmImpl 2 (by norm_num) (by omega))
    rw [hPdef] at this; exact this
  have hValuationIdentity_87 : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, hv2Impl, valuationInProof_104, one_mul]
  have hDifferentiableIdentity : ∀ (a : L) (ha : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := pointEqZero_5 ha N
    have hQ1Impl : 2 • Point.some a 0 ha = 0 := by simpa using pointEqZero_5 ha 1
    have hNeInProof : P ≠ Point.some a 0 ha := fun he => hsmImpl 2 (by norm_num) (by omega) (by rw [he]; exact hQ1Impl)
    have hne' : P ≠ -Point.some a 0 ha := by rw [pointIdentity_10]; exact hNeInProof
    have hAevalGtElim : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have hMulEqMulNsmul : (2 * N) • P = 0 := by rw [mul_nsmul', wittVector_115, smul_zero]
    have := hdiff L O analyticAtInProof (2 * N) (by omega) hValuationIdentity_87 hvl hAddX _ _ hMulEqMulNsmul hQ hP0 hAevalGtElim hNeInProof hne'
    rw [hPdef] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using hDifferentiableIdentity 0 (toAffineNonsingular_2 hAlgebraMapNeZero)
  have he1 : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [weierstrassCurveSubmodule, arrIdentity]; ring, Or.inl ?_⟩
    simp only [weierstrassCurveSubmodule, arrIdentity]
    intro hc; apply hl1Impl; linear_combination hc
  have hValuationIdentity_66 : O.valuation (x1 - 1) = 1 := hDifferentiableIdentity 1 he1
  have isUnitInProof_124 : IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy) := isUnitInProof_81 O x1 y1Impl hx hy _
    (by rw [map_mul, map_ofNat, submoduleSubfieldIdentity_15, map_mul, hv2Impl, hyv, one_mul])
  have hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)) := isUnitInProof_81 O x1 y1Impl hx hy _
    (by rw [map_mul, map_sub, map_one, submoduleSubfieldEqX1, map_mul, hvx, hValuationIdentity_66, one_mul])
  have hl : submoduleSubfield_32 O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy) = analyticAtInProof := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have hPowLeS_5 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hValuationIdentity_66; exact zero_ne_one hValuationIdentity_66
    have he : y1Impl ^ 2 = x1 ^ 3 - (1 + analyticAtInProof) * x1 ^ 2 + analyticAtInProof * x1 := by
      have := (equation_iff x1 y1Impl).1 h.1
      simp only [weierstrassCurveSubmodule, arrIdentity] at this; linear_combination this
    unfold submoduleSubfield_3
    rw [map_sub, map_mul, map_pow, inverseIdentity_4 _ _ hw, map_mul, map_sub, map_one, submoduleSubfieldEqX1, submoduleSubfieldIdentity_15, he]
    field_simp
    ring
  have h1Impl := toAffineNonsingular_6 O x1 y1Impl hx hy (submoduleSubfield_32 O x1 y1Impl hx hy) analyticAtInProof hl isUnitInProof_124 hw
  have logHeightInProof_11 : Point.some _ _ h1Impl = P := by rw [hPdef]; exact affineIdentity (submoduleSubfieldEqX1 ..) (submoduleSubfieldIdentity_15 ..)
  refine ⟨hvx, hValuationIdentity_66, hyv, isUnitInProof_124, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi2Impl hiN
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := isUnitEqPoint O x1 y1Impl hx hy (submoduleSubfield_32 O x1 y1Impl hx hy) analyticAtInProof hl isUnitInProof_124 h1Impl j
      (fun j' hj' hJDistinct => IH j' (by omega) hj' (by omega))
    rw [logHeightInProof_11] at hPi
    have hS : pointSubmodule ((j + 2) • P) = submoduleSubfield_32 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have hNS : N • ((j + 2) • P) = 0 := by rw [smul_comm, wittVector_115, smul_zero]
    have hS0 := hsmImpl (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => hsmImpl (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have hAddDistinct_11 : (j + 2) • P ≠ -P := fun he => hsmImpl (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have hvImpl := hdiff L O analyticAtInProof N hNpos valuationInProof_104 hvl hAddX _ _ hNS wittVector_115 hS0 hP0 hST hAddDistinct_11
    rw [hS, hPdef] at hvImpl
    apply isUnitInProof_81
    rw [map_sub, submoduleSubfieldEqX1]; exact hvImpl

end Main

end

end IsogenyEstimates.L.MapOneEqZeroDerivTheory

namespace IsogenyEstimates.L

open WeierstrassCurve.Affine

theorem analyticAtX1Membership (hint : IsogenyEstimates.C.SubmoduleCharZeroCondition_5) (hyuImpl : IsogenyEstimates.C.SubmoduleCharZeroCondition_6) (hdiff : IsogenyEstimates.C.SubmoduleCharZeroCondition_4) : IsogenyEstimates.L.CharZeroAnalyticAtCondition := by
  intro L _ _ _ analyticAtInProof x1 y1Impl h N O hN hordImpl hU
  obtain ⟨hx, hy⟩ := MapOneEqZeroDerivTheory.x1Membership hint analyticAtInProof x1 y1Impl h N O hN hordImpl hU
  obtain ⟨hvx, hValuationIdentity_66, -, isUnitInProof_124, hw, hl, hu⟩ := MapOneEqZeroDerivTheory.valuationIsUnit hyuImpl hdiff analyticAtInProof x1 y1Impl h N O hN hordImpl hU hx hy
  refine ⟨hx, hy, hvx, hValuationIdentity_66, isUnitInProof_124, hu, hw, hl, ?_⟩
  intro E _ _ α i hi0Impl hiN
  have h1 := MapOneEqZeroDerivTheory.toAffineNonsingular_6 O x1 y1Impl hx hy α _ rfl isUnitInProof_124 hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact MapOneEqZeroDerivTheory.isUnitEqPoint O x1 y1Impl hx hy α _ rfl isUnitInProof_124 h1 j (fun j' hj' hJDistinct => hu j' hj' (by omega))

end IsogenyEstimates.L

namespace IsogenyEstimates.L.MapOneEqZeroDerivTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1Impl : L) (hx : x1 ∈ O) (hy : y1Impl ∈ O)

theorem existsDerivation_3 (hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1))) :
    ∃ d : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy), AlgebraMapCondition_19 (O := O) d ∧
      d (submoduleSubfield_22 O x1 y1Impl hx hy) = 2 * submoduleSubfield_4 O x1 y1Impl hx hy ∧
      d (submoduleSubfield_4 O x1 y1Impl hx hy) = submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let D0Impl : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := IsogenyEstimates.G.unfoldFormallyEtale ℤ (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy)
    (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl (D0Impl.restrictScalars ℤ)
  have hR : ∀ p, (D0Impl.restrictScalars ℤ) p = D0Impl p := fun _ => rfl
  have hClosedBallMembership : algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) (MvPolynomial.X 0) = submoduleSubfield_22 O x1 y1Impl hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) (MvPolynomial.X 1) = submoduleSubfield_4 O x1 y1Impl hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← hClosedBallMembership, hD', hR]
    simp only [D0Impl, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, hClosedBallMembership, hX1, smul_eq_mul]
    linear_combination (2 * submoduleSubfield_4 O x1 y1Impl hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [D0Impl, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, hClosedBallMembership, hX1, smul_eq_mul]
    rw [submoduleSubfieldIdentity_16]
    unfold submoduleSubfield_3
    linear_combination (submoduleSubfield_22 O x1 y1Impl hx hy ^ 2 - submoduleSubfield_22 O x1 y1Impl hx hy) * h

theorem submoduleSubfieldEqZero_5 (d : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy)) (hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)))
    (hdx : d (submoduleSubfield_22 O x1 y1Impl hx hy) = 2 * submoduleSubfield_4 O x1 y1Impl hx hy)
    (hdy : d (submoduleSubfield_4 O x1 y1Impl hx hy) = submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy)) :
    d (submoduleSubfield_3 O x1 y1Impl hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have hDistBound_9 : d (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)) =
      (2 * submoduleSubfield_22 O x1 y1Impl hx hy - 1) * (2 * submoduleSubfield_4 O x1 y1Impl hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := powIdentity_316 d _ _ h
  rw [hDistBound_9] at hdu
  rw [submoduleSubfieldIdentity_16] at hdy
  unfold submoduleSubfield_3 at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * submoduleSubfield_4 O x1 y1Impl hx hy) * h

theorem isUnitEqSubmoduleSubfield (d : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy)) (isUnitInProof_124 : IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy))
    (hw : IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)))
    (hdx : d (submoduleSubfield_22 O x1 y1Impl hx hy) = 2 * submoduleSubfield_4 O x1 y1Impl hx hy)
    (hdy : d (submoduleSubfield_4 O x1 y1Impl hx hy) = 3 * submoduleSubfield_22 O x1 y1Impl hx hy ^ 2 - 2 * (1 + submoduleSubfield_3 O x1 y1Impl hx hy) * submoduleSubfield_22 O x1 y1Impl hx hy +
      submoduleSubfield_3 O x1 y1Impl hx hy)
    (hdl : d (submoduleSubfield_3 O x1 y1Impl hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((submoduleSubfield_24 O x1 y1Impl hx hy j).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) →
      d (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) * (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 ∧
      d (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 = ((n + 2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) *
        (3 * (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 ^ 2 - 2 * (1 + submoduleSubfield_3 O x1 y1Impl hx hy) * (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 +
          submoduleSubfield_3 O x1 y1Impl hx hy) ∧
      (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 ^ 2 = (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 ^ 3 -
        (1 + submoduleSubfield_3 O x1 y1Impl hx hy) * (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 ^ 2 +
          submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (submoduleSubfield_24 O x1 y1Impl hx hy 2).1 =
        (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) ^ 2 +
          (1 + submoduleSubfield_3 O x1 y1Impl hx hy) - submoduleSubfield_22 O x1 y1Impl hx hy - submoduleSubfield_22 O x1 y1Impl hx hy := by
      show (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_22 O x1 y1Impl hx hy)
        (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) = _
      simp only [addX, weierstrassCurve_15]; ring
    have hy2 : (submoduleSubfield_24 O x1 y1Impl hx hy 2).2 =
        -((submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) *
          ((submoduleSubfield_24 O x1 y1Impl hx hy 2).1 - submoduleSubfield_22 O x1 y1Impl hx hy) + submoduleSubfield_4 O x1 y1Impl hx hy) := by
      rw [show (submoduleSubfield_24 O x1 y1Impl hx hy 2).2 = (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addY (submoduleSubfield_22 O x1 y1Impl hx hy)
          (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_4 O x1 y1Impl hx hy)
          (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) from rfl,
        show (submoduleSubfield_24 O x1 y1Impl hx hy 2).1 = (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX (submoduleSubfield_22 O x1 y1Impl hx hy)
          (submoduleSubfield_22 O x1 y1Impl hx hy)
          (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, weierstrassCurve_15]; ring
    have key := powIdentity_421 d (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_4 O x1 y1Impl hx hy) (submoduleSubfield_3 O x1 y1Impl hx hy)
      (Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) _ _ _ (submoduleSubfieldIdentity_10 O x1 y1Impl hx hy hw)
      (Ring.mul_inverse_cancel _ isUnitInProof_124) hdx hdy hdl (by rw [submoduleSubfieldIdentity_16]) hx2 hy2
    show d (submoduleSubfield_24 O x1 y1Impl hx hy 2).1 = 2 * ((2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) * (submoduleSubfield_24 O x1 y1Impl hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).1 =
        (((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
          Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) ^ 2 +
          (1 + submoduleSubfield_3 O x1 y1Impl hx hy) - (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy := by
      show (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 (submoduleSubfield_22 O x1 y1Impl hx hy)
        (((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
          Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) = _
      simp only [addX, weierstrassCurve_15]; ring
    have hy3Impl : (submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).2 =
        -((((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
          Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) *
          ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).1 - (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1) + (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2) := by
      rw [show (submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).2 = (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addY
          (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2
          (((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
            Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) from rfl,
        show (submoduleSubfield_24 O x1 y1Impl hx hy (n + 3)).1 = (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX
          (submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 (submoduleSubfield_22 O x1 y1Impl hx hy)
          (((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).2 - submoduleSubfield_4 O x1 y1Impl hx hy) *
            Ring.inverse ((submoduleSubfield_24 O x1 y1Impl hx hy (n + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, weierstrassCurve_15]; ring
    have key := powIdentity_156 d (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_4 O x1 y1Impl hx hy) (submoduleSubfield_3 O x1 y1Impl hx hy) _ _ _
      ((n + 2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) _ _ _ (submoduleSubfieldIdentity_10 O x1 y1Impl hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 hy3Impl
    have hk : ((n + 1 + 2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) = ((n + 2 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end IsogenyEstimates.L.MapOneEqZeroDerivTheory

namespace IsogenyEstimates.L

open WeierstrassCurve.Affine

theorem analyticAtHdiff (hyuImpl : IsogenyEstimates.C.SubmoduleCharZeroCondition_6) (hdiff : IsogenyEstimates.C.SubmoduleCharZeroCondition_4) : IsogenyEstimates.L.CharZeroAnalyticAtCondition_2 := by
  intro L _ _ _ analyticAtInProof x1 y1Impl h N O hN hordImpl hU hx hy
  obtain ⟨hvx, hValuationIdentity_66, hyv, isUnitInProof_124, hw, hl, hu⟩ :=
    MapOneEqZeroDerivTheory.valuationIsUnit hyuImpl hdiff analyticAtInProof x1 y1Impl h N O hN hordImpl hU hx hy
  obtain ⟨d, hOL, hdx, hdy⟩ := MapOneEqZeroDerivTheory.existsDerivation_3 O x1 y1Impl hx hy hw
  have hdl := MapOneEqZeroDerivTheory.submoduleSubfieldEqZero_5 O x1 y1Impl hx hy d hw hdx hdy
  have hValuationSubringEqLeOfLt := hdy
  rw [MapOneEqZeroDerivTheory.submoduleSubfieldIdentity_16] at hValuationSubringEqLeOfLt
  have hpts := MapOneEqZeroDerivTheory.isUnitEqSubmoduleSubfield O x1 y1Impl hx hy d isUnitInProof_124 hw hdx hValuationSubringEqLeOfLt hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h1Impl := MapOneEqZeroDerivTheory.toAffineNonsingular_6 O x1 y1Impl hx hy (MapOneEqZeroDerivTheory.submoduleSubfield_32 O x1 y1Impl hx hy) analyticAtInProof hl isUnitInProof_124 hw
  have logHeightInProof_11 : Point.some _ _ h1Impl = Point.some x1 y1Impl h :=
    MapOneEqZeroDerivTheory.affineIdentity (MapOneEqZeroDerivTheory.submoduleSubfieldEqX1 ..) (MapOneEqZeroDerivTheory.submoduleSubfieldIdentity_15 ..)
  obtain ⟨hi, hPi⟩ := MapOneEqZeroDerivTheory.isUnitEqPoint O x1 y1Impl hx hy (MapOneEqZeroDerivTheory.submoduleSubfield_32 O x1 y1Impl hx hy) analyticAtInProof hl isUnitInProof_124 h1Impl m
    (fun j hj hjm => hu j hj (by omega))
  have wittVector_115 : (m + 3) • Point.some x1 y1Impl h = 0 := hordImpl ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 y1Impl h = -Point.some x1 y1Impl h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact wittVector_115
  rw [logHeightInProof_11, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, weierstrassCurveSubmodule, zero_mul, sub_zero] at hY
  have hh : submoduleSubfield_5 O x1 y1Impl hx hy (m + 3) = (submoduleSubfield_24 O x1 y1Impl hx hy (m + 2)).1 - submoduleSubfield_22 O x1 y1Impl hx hy := rfl
  have hDenLeH : MapOneEqZeroDerivTheory.submoduleSubfield_32 O x1 y1Impl hx hy (d (submoduleSubfield_5 O x1 y1Impl hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * y1Impl := by
    rw [hh, map_sub, (hpts m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, MapOneEqZeroDerivTheory.submoduleSubfieldIdentity_15, hY]
    push_cast; ring
  refine ⟨d, hOL, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i hi0Impl hiN
    rcases i with _ | _ | j
    · omega
    · show d (submoduleSubfield_22 O x1 y1Impl hx hy) = 2 * ((1 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) * submoduleSubfield_4 O x1 y1Impl hx hy ∧
        d (submoduleSubfield_4 O x1 y1Impl hx hy) = ((1 : ℕ) : submoduleSubfield O x1 y1Impl hx hy) * submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := hpts j (fun j' hj' hJDistinct => hu j' hj' (by omega))
      rw [MapOneEqZeroDerivTheory.submoduleSubfieldIdentity_16]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : MapOneEqZeroDerivTheory.submoduleSubfield_32 O x1 y1Impl hx hy (submoduleSubfield_5 O x1 y1Impl hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, MapOneEqZeroDerivTheory.submoduleSubfieldEqX1, sub_self]
    exact this
  · exact hDenLeH
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (MapOneEqZeroDerivTheory.submoduleSubfield_32 O x1 y1Impl hx hy (d (submoduleSubfield_5 O x1 y1Impl hx hy (m + 3)))) = 1
    obtain ⟨hv2Impl, -⟩ := MapOneEqZeroDerivTheory.valuationIdentity_54 O (m + 3) hU.1
    rw [hDenLeH, show -2 * ((m + 3 : ℕ) : L) * y1Impl = -(2 * ((m + 3 : ℕ) : L) * y1Impl) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end IsogenyEstimates.L
