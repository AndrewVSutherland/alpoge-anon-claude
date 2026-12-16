import Mathlib
import P.EllipticTranscendence.PeriodLattices.MLattice
import P.EllipticTranscendence.PeriodLattices.Subgroup
import P.EllipticTranscendence.PeriodLattices.OneLeRpowLog
import P.EllipticTranscendence.PeriodLattices.Nonsingular
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

open WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

theorem submoduleCondition_24 (τ : ℂ) (hτ : τ ∈ HsInProof) (l : ℂ) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    (hjl : (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ = upperHalfPlaneOfComplex τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), IsogenyEstimates.TranscendenceMethod.lIdentity (periodPair_19 (LtImpl τ hτ) s hs) (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l := by
  obtain ⟨hLNonneg, -, hPeriodPair_2⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 l hAlgebraMapNeZero hl1Impl
  obtain ⟨hJ1, hJ2, idealCondition⟩ := JInvariantUnlikelyIntersections.J.idealCondition_4.2.1
  have hMInProof : JInvariantUnlikelyIntersections.P.germInProof (LtImpl τ hτ) = JInvariantUnlikelyIntersections.P.germInProof hLNonneg := by
    rw [hJ2 hLNonneg l hPeriodPair_2, hjl, hJ1 (LtImpl τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show upperHalfPlaneOfComplex (τ / 1) = upperHalfPlaneOfComplex τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := idealCondition _ _ hMInProof
  refine ⟨s, hs, ?_⟩
  have hLatticeIdentity_2 : (periodPair_19 (LtImpl τ hτ) s hs).lattice = hLNonneg.lattice := by
    ext z
    rw [periodPairIffLattice_2]
    constructor
    · intro h
      have : z ∈ (hLNonneg.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (hLNonneg.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (LtImpl τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, e3Impl⟩ := leAntisymmLogEq _ hLNonneg hLatticeIdentity_2
  unfold IsogenyEstimates.TranscendenceMethod.lIdentity
  rw [e2, e3Impl]
  exact hPeriodPair_2

theorem d1LeFinrank (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B)
    (subfieldInProof_4 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ subfieldInProof_4) (mvPowerSeriesConstantCoeff_5 : ℂ) (b c : ℤ) (inlInProof_57 : mvPowerSeriesConstantCoeff_5 ∈ HsInProof)
    (hq : mvPowerSeriesConstantCoeff_5 ^ 2 + (b : ℂ) * mvPowerSeriesConstantCoeff_5 + (c : ℂ) = 0) (hj0 : upperHalfPlaneOfComplex mvPowerSeriesConstantCoeff_5 ∈ subfieldInProof_4) (r : ℂ) (hRMemSubfield : r ∈ subfieldInProof_4)
    (hr2Impl : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ subfieldInProof_4 ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 ^ IsogenyEstimates.k1Impl ∨
        Real.log ‖upperHalfPlaneOfComplex mvPowerSeriesConstantCoeff_5‖ ≤ (d1 : ℝ) * ((IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl * Real.log (6 * N))) := by
  have hSubfieldEqBy_6 : mvPowerSeriesConstantCoeff_5 ∈ subfieldInProof_4 := by
    have hDimEqSizeDim : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [hr2Impl]; push_cast; ring
    have e : (2 * mvPowerSeriesConstantCoeff_5 + b - r) * (2 * mvPowerSeriesConstantCoeff_5 + b + r) = 0 := by linear_combination 4 * hq - hDimEqSizeDim
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ subfieldInProof_4 := inv_mem (intCast_mem subfieldInProof_4 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : mvPowerSeriesConstantCoeff_5 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem hRMemSubfield (intCast_mem subfieldInProof_4 b)) h2
    · have e' : mvPowerSeriesConstantCoeff_5 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem hRMemSubfield) (intCast_mem subfieldInProof_4 b)) h2
  obtain ⟨l, hAlgebraMapNeZero, hl1Impl, hjl, hcoordEach, hHcoordEachAlgebraMap_2, hLFDistinct, hF1Impl, hMinpolyIdentity_2⟩ := algebraMapInProof_24 subfieldInProof_4 hF0 (upperHalfPlaneOfComplex mvPowerSeriesConstantCoeff_5) hj0
  obtain ⟨s, hs, hPolynomialIdentity_6⟩ := submoduleCondition_24 mvPowerSeriesConstantCoeff_5 inlInProof_57 l hAlgebraMapNeZero hl1Impl hjl
  set L := periodPair_19 (LtImpl mvPowerSeriesConstantCoeff_5 inlInProof_57) s hs with hL
  set κ : ℤ := (3 - b) / 2 with hLogIdentity_6
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have hq1Impl : ((1 : ℤ) : ℂ) * mvPowerSeriesConstantCoeff_5 ^ 2 + (b : ℂ) * mvPowerSeriesConstantCoeff_5 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := JInvariantUnlikelyIntersections.J.hyNPos_3.2.2.2.1 mvPowerSeriesConstantCoeff_5 1 b c κ inlInProof_57 one_ne_zero hq1Impl hp1 hκ
  rw [JInvariantUnlikelyIntersections.J.matrixEqAdd_15] at hlo hhi
  set β : ℂ := mvPowerSeriesConstantCoeff_5 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have hgdet : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have hAddEqLeTrans_8 : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have hGPos : 0 < g.det := by
    rw [hgdet]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hgPImpl : JInvariantUnlikelyIntersections.J.SubgroupCondition g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (mvPowerSeriesConstantCoeff_5 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * mvPowerSeriesConstantCoeff_5)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (mvPowerSeriesConstantCoeff_5 + ((κ + b : ℤ) : ℂ)) * (s * mvPowerSeriesConstantCoeff_5) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * mvPowerSeriesConstantCoeff_5)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := hprimMatrix L β g hgPImpl hGPos hb1 hb2
  have hHcoordEachEqAddMem : β ∈ hcoordEach := add_mem (hHcoordEachAlgebraMap_2 hSubfieldEqBy_6) (intCast_mem hcoordEach _)
  have hHcoordEachIdentity_5 : l ∈ hcoordEach := hLFDistinct
  have filterInProof_54 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < mvPowerSeriesConstantCoeff_5.im from inlInProof_57))
  have hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have hLogBound_62 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := wInProof powBoundInlInr hcoordEach l β hHcoordEachIdentity_5 hHcoordEachEqAddMem filterInProof_54 L hPolynomialIdentity_6 hMulMemLattice_3 w hw
  set L' := periodPair_19 L β⁻¹ (inv_ne_zero filterInProof_54) with hL'
  have hLatticeIff_4 : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [periodPairIffLattice_2, inv_inv]
  have himgImpl : IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2 L L' (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) = AddSubgroup.zmultiples (toAffinePoint_19 L l w) := by
    obtain ⟨haddImpl, hkerImpl, -⟩ := addIffLattice l L hPolynomialIdentity_6
    apply le_antisymm
    · rw [IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((hLatticeIff_4 z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show toAffinePoint_19 L l z ∈ AddSubgroup.zmultiples (toAffinePoint_19 L l w)
      rw [e, haddImpl, mulIdentity_259 l L hPolynomialIdentity_6, (hkerImpl _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (hLatticeIff_4 w).2 hLogBound_62, rfl⟩
  have hOneDistinct_2 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ filterInProof_54]
  have hPowEqMul_2 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ filterInProof_54]
  have hordImpl := IsogenyEstimates.TranscendenceMethod.latticeInProof_3 l L L' g hPolynomialIdentity_6 hOneDistinct_2 hPowEqMul_2
  rw [himgImpl] at hordImpl
  have hao : addOrderOf (toAffinePoint_19 L l w) = g.det.natAbs := by
    rw [← hordImpl]
    unfold IsogenyEstimates.valuationIdentity
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr hGPos.ne'
  have hEvalEqMatrix : (N : ℤ) = g.det := Int.natAbs_of_nonneg hGPos.le
  set lF : hcoordEach := ⟨l, hLFDistinct⟩ with hOutDistinct
  have hst : IsogenyEstimates.AddOrderOfAlgebraicClosureCondition (IsogenyEstimates.weierstrassCurveSubmodule lF) N :=
    JInvariantUnlikelyIntersections.G.nonsingularInProof hcoordEach hF1Impl lF hAlgebraMapNeZero hl1Impl (toAffinePoint_19 L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField hcoordEach := {}
  have hΔ : (IsogenyEstimates.weierstrassCurveSubmodule lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap hcoordEach ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory.analyticAtEqAlgebraMap, (JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory.powIdentity_169 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hAlgebraMapNeZero)) (pow_ne_zero _ this) e
  have : (IsogenyEstimates.weierstrassCurveSubmodule lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := IsogenyEstimates.EffectiveCaseTorsionCondition.maxSynthPendingDepthInProof_12 A B hA hU hcoordEach (IsogenyEstimates.weierstrassCurveSubmodule lF) N hst
  have hDBound_2 : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [hDBound_2] at hlo hhi
  refine ⟨Module.finrank ℚ hcoordEach, N, hMinpolyIdentity_2, hN1, ?_, ?_, ?_⟩
  · rw [hEvalEqMatrix, hgdet]
    exact hhi
  · rw [hEvalEqMatrix, hgdet]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have hCoordEqDualNumber : (IsogenyEstimates.weierstrassCurveSubmodule lF).j = (IsogenyEstimates.weierstrassCurveSubmodule lF).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have hjj : (((IsogenyEstimates.weierstrassCurveSubmodule lF).j : hcoordEach) : ℂ) = upperHalfPlaneOfComplex mvPowerSeriesConstantCoeff_5 := by
        rw [hCoordEqDualNumber, ← hjl]
        exact (JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMapTheory.powIdentity_399 (algebraMap hcoordEach ℂ) lF).symm
      have hli := numberFieldToRingHom hcoordEach hF1Impl (IsogenyEstimates.weierstrassCurveSubmodule lF).j
      rw [hjj] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem xLePow_30 (X y C1 P Z C : ℝ) (hy : 0 < y) (isCoprimeInProof_29 : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (hAddLeZ : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (hcomapImpl : 1 ≤ C)
    (differentiableOnEqExp : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have ht0Impl : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have idealMembershipAddBound : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have ht2Impl : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination idealMembershipAddBound + isCoprimeInProof_29
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have hmainImpl : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [ht2Impl]
    linarith
  have hTMembership_3 : t ≤ Z := by
    by_contra h
    push Not at h
    have ht1Impl : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right hAddLeZ ht0Impl
    have e3Impl : C ≤ C * t := le_mul_of_one_le_right (by linarith) ht1Impl
    have e4 : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← idealMembershipAddBound]
  exact pow_le_pow_left₀ ht0Impl hTMembership_3 4

theorem subfieldFinrank : SubfieldIntermediateFieldCondition_2 := by
  obtain ⟨-, -, -, -, -, ContainsSpecialLinearPtsCondition, C1, hJImpl⟩ := JInvariantUnlikelyIntersections.J.mulIdentityOfReal
  refine ⟨1 + 2 * |ContainsSpecialLinearPtsCondition| + |C1|, by positivity, ?_⟩
  intro A B hA hU subfieldInProof_4 hF0 mvPowerSeriesConstantCoeff_5 b c inlInProof_57 hq hj0 hsq
  obtain ⟨r, hRMemSubfield, hr2Impl⟩ := hsq
  have hd0Impl : 1 ≤ Module.finrank ℚ subfieldInProof_4 := Module.finrank_pos
  have hKc : 1024 ≤ IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) := IsogenyEstimates.unfoldHdLe hA B (by omega)
  have hFinrankIdentity_21 : (1 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) : ℝ) ^ IsogenyEstimates.k1Impl :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) by omega))
  set K' : ℝ := (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) : ℝ) ^ IsogenyEstimates.k1Impl with hK'
  set d0 : ℝ := (Module.finrank ℚ subfieldInProof_4 : ℝ) with hCell
  have hAlgebraMapNeIsFractionRing : (1 : ℝ) ≤ d0 := by rw [hCell]; exact_mod_cast hd0Impl
  set C := 1 + 2 * |ContainsSpecialLinearPtsCondition| + |C1| with hC
  have hcomapImpl : 1 + |C1| ≤ C := by linarith [abs_nonneg ContainsSpecialLinearPtsCondition]
  have hAddEqAbsNonneg : 1 + 2 * |ContainsSpecialLinearPtsCondition| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with hZImpl
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < mvPowerSeriesConstantCoeff_5.im := inlInProof_57
  have isCoprimeInProof_29 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * mvPowerSeriesConstantCoeff_5.im ^ 2 := by
    have hreImpl := congrArg Complex.re hq
    have himImpl := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hreImpl himImpl
    have hb : (b : ℝ) = -2 * mvPowerSeriesConstantCoeff_5.re := by
      have e : ((b : ℝ) + 2 * mvPowerSeriesConstantCoeff_5.re) * mvPowerSeriesConstantCoeff_5.im = 0 := by linear_combination himImpl
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * mvPowerSeriesConstantCoeff_5.im ^ 2 := by
      push_cast
      rw [hb] at hreImpl ⊢
      linear_combination (-4) * hreImpl
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : ContainsSpecialLinearPtsCondition ≤ mvPowerSeriesConstantCoeff_5.im
  · have differentiableOnEqExp := (hJImpl mvPowerSeriesConstantCoeff_5 hY).2
    obtain ⟨d1, N, hd1Impl, hN1, hNX, hXN, hcaseImpl⟩ :=
      d1LeFinrank A B hA hU subfieldInProof_4 hF0 mvPowerSeriesConstantCoeff_5 b c inlInProof_57 hq hj0 r hRMemSubfield hr2Impl
    have hLattice_3 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have hMulIdentity_295 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast hXN
    have hLeTransIdentity_12 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans hLeTransIdentity_12 hLattice_3
    have hKInclusion : (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast unfoldCeilMonoLe (by linarith) B hd1Impl) _
    have hK0 : (0 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl := pow_nonneg (Nat.cast_nonneg _) _
    rcases hcaseImpl with hc1 | hc2Impl
    · have h1 : (N : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl := by exact_mod_cast hc1
      have hZ1 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
    · have hLogBound_38 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := oneLeRpowLog X hX1
      have hPowEqMulNonneg_11 : 0 ≤ (d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl := mul_nonneg (Nat.cast_nonneg _) hK0
      have hdd : (d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [hCell]; exact_mod_cast hd1Impl) hKInclusion hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl * Real.log (6 * N)) ≤
          (d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans hLogBound_38 hq4) hPowEqMulNonneg_11
      have hFinrankIdentity_3 : 2 * Real.pi * mvPowerSeriesConstantCoeff_5.im - C1 ≤
          8 * ((d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans differentiableOnEqExp hc2Impl) h2
        linarith
      have hAddLeZ : 8 * ((d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl) + C ≤ Z := by
        rw [hZImpl]
        linarith
      exact xLePow_30 X mvPowerSeriesConstantCoeff_5.im C1 _ Z C hy isCoprimeInProof_29 hX1 hPowEqMulNonneg_11 hAddLeZ (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) hFinrankIdentity_3
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [isCoprimeInProof_29]
      have : mvPowerSeriesConstantCoeff_5.im ≤ |ContainsSpecialLinearPtsCondition| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * mvPowerSeriesConstantCoeff_5.im ≤ C := by linarith
      have h3 : 4 * mvPowerSeriesConstantCoeff_5.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have hAbsNonnegIdentity : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg ContainsSpecialLinearPtsCondition]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ hAbsNonnegIdentity) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem subfieldFinrank_2 : SubfieldIntermediateFieldCondition_2 := MaxSynthPendingDepthMemZmultiplesTheory.subfieldFinrank

theorem subgroupInProof_38 : subgroupInProof_6 := subgroupInProof_74 mInProof subfieldFinrank_2

end JInvariantUnlikelyIntersections.G

