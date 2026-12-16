import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth7
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.PeriodLattices.ToAffinePoint
import P.EllipticTranscendence.PeriodLattices.PeriodPair
import P.EllipticTranscendence.PeriodLattices.PeriodPair2
import P.EllipticTranscendence.PeriodLattices.BasisLattice
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct
import P.EllipticTranscendence.PeriodLattices.AddGt4
import P.EllipticTranscendence.PeriodLattices.CardTotalDegree
import P.EllipticTranscendence.PeriodLattices.RangeCast
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm
import P.EllipticTranscendence.UnlikelyIntersections.SubmoduleField
import P.EllipticTranscendence.IsogenyEstimates.IsAlgebraicIffIsIntegral

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities.AddOrderOfEqIffIsAlgebraicIntCastTheory

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem heightBound_31 {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (IsogenyEstimates.V.submoduleInProof_283 l C i) ≤ Height.logHeight (IsogenyEstimates.V.submoduleInProof_283 l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![IsogenyEstimates.V.submoduleInProof_283 l C i, 1] = IsogenyEstimates.V.submoduleInProof_283 l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem heightLeFinrank_13 {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem coeffIdentity_359 {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof)
    (C : AddSubgroup (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) :
    (IsogenyEstimates.g l C).coeff 1 = l - 5 * IsogenyEstimates.linearIndependentIff l C ∧
      (IsogenyEstimates.g l C).coeff 0 = -4 * IsogenyEstimates.arrIdentity l * IsogenyEstimates.linearIndependentIff l C - 7 * IsogenyEstimates.spanIff l C := by
  constructor <;> simp [IsogenyEstimates.g, coeff_X, coeff_C, coeff_X_pow]

theorem arrIdentityEq {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (IsogenyEstimates.weierstrassCurveSubmodule l).map φ = IsogenyEstimates.weierstrassCurveSubmodule (φ l) := by
  ext <;> simp [IsogenyEstimates.weierstrassCurveSubmodule, IsogenyEstimates.arrIdentity]

theorem sMemEval (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (analyticAtInProof : F)
    (hAlgebraMapNeZero : algebraMap F ℂ analyticAtInProof ≠ 0) (hl1Impl : algebraMap F ℂ analyticAtInProof ≠ 1) (L : PeriodPair)
    (hc : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity (algebraMap F ℂ analyticAtInProof)) = IsogenyEstimates.f (algebraMap F ℂ analyticAtInProof))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (complexInProof_7 : (N : ℂ) * w ∈ L.lattice)
    (hminImpl : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : JInvariantUnlikelyIntersections.G.LatticeCondition_3 L L' w)
    (powerSeries : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Point)
    (hT0Impl : ∀ m : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Point →+ (IsogenyEstimates.weierstrassCurveSubmodule (algebraMap F ℂ analyticAtInProof)).toAffine.Point,
      (∀ (x y : F) (h : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x y),
        ∃ h' : (IsogenyEstimates.weierstrassCurveSubmodule (algebraMap F ℂ analyticAtInProof)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m powerSeries = JInvariantUnlikelyIntersections.G.toAffinePoint_19 L (algebraMap F ℂ analyticAtInProof) w) :
    IsogenyEstimates.affineHeightImpl (JInvariantUnlikelyIntersections.P.germInProof L') ≤ IsogenyEstimates.affineHeightImpl (1728 : ℂ) + Real.log 2 +
      8 * (5 * IsogenyEstimates.affineHeightImpl (algebraMap F ℂ analyticAtInProof) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with algebraicClosureAlgebraMap_2
  obtain ⟨m, hInjectiveEqPolynomial, hAnalyticAt_9⟩ := IsogenyEstimates.C.submoduleToAffine F ℂ ι analyticAtInProof
  have hMulLeT := hT0Impl m hAnalyticAt_9
  have hao : addOrderOf (JInvariantUnlikelyIntersections.G.toAffinePoint_19 L (ι analyticAtInProof) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.latticeIff_4 (ι analyticAtInProof) L hc w N).1 complexInProof_7, fun k hk hk0Impl h => ?_⟩
    exact absurd (hminImpl k hk0Impl ((JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.latticeIff_4 (ι analyticAtInProof) L hc w k).2 h)) (not_le.2 hk)
  have hAddOrderOfIdentity_5 : addOrderOf powerSeries = N := by
    rw [← addOrderOf_injective m hInjectiveEqPolynomial, hMulLeT, hao]
  have hToAffineEqSubset : IsOfFinAddOrder powerSeries := addOrderOf_pos_iff.1 (hAddOrderOfIdentity_5 ▸ hN)
  have : Finite (AddSubgroup.zmultiples powerSeries) := hToAffineEqSubset.finite_zmultiples
  have hordImpl : IsogenyEstimates.valuationIdentity analyticAtInProof (AddSubgroup.zmultiples powerSeries) = N := by
    unfold IsogenyEstimates.valuationIdentity
    rw [Nat.card_zmultiples, hAddOrderOfIdentity_5]
  have hvImpl := (IsogenyEstimates.F.submoduleAbsurd F ℂ ι analyticAtInProof m hAnalyticAt_9 (AddSubgroup.zmultiples powerSeries)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, hMulLeT] at hvImpl
  have hCardinalIdentity_2 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := IsogenyEstimates.TranscendenceMethod.hlengthArrIdentity (ι analyticAtInProof) L L' hc hCardinalIdentity_2
  rw [JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.arrIdentityEqAddSubgroup (ι analyticAtInProof) L L' hc w hL'] at h1
  have hPolynomialIdentity_6 : IsogenyEstimates.TranscendenceMethod.lIdentity L' (IsogenyEstimates.arrIdentity (ι analyticAtInProof)) = (IsogenyEstimates.g analyticAtInProof (AddSubgroup.zmultiples powerSeries)).map ι := by
    rw [h1]
    convert hvImpl using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) hPolynomialIdentity_6
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) hPolynomialIdentity_6
  simp only [coeff_map, (JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.coeffIdentity_85 L' _).1, (JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.coeffIdentity_85 L' _).2] at c1 c0
  have ha : IsogenyEstimates.arrIdentity (ι analyticAtInProof) = ι (IsogenyEstimates.arrIdentity analyticAtInProof) := by simp [IsogenyEstimates.arrIdentity]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples powerSeries with hC0Impl
  obtain ⟨e1, e0⟩ := coeffIdentity_359 analyticAtInProof C0
  rw [e1] at c1
  rw [e0] at c0
  set A := IsogenyEstimates.arrIdentity analyticAtInProof
  set t1 := IsogenyEstimates.linearIndependentIff analyticAtInProof C0
  set t2 := IsogenyEstimates.spanIff analyticAtInProof C0
  set G2 : F := 4 * (A ^ 2 / 3 - (analyticAtInProof - 5 * t1)) with hG2Impl
  set MvPolynomialIdealCondition : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (analyticAtInProof - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with hG3
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [hG2Impl, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι MvPolynomialIdealCondition := by
    simp only [hG3, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have hAddBound_16 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := IsogenyEstimates.Q analyticAtInProof C0 with hq
  set r := IsogenyEstimates.R analyticAtInProof C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, IsogenyEstimates.Q, hordImpl, hG2Impl]
    field_simp
    ring
  have hr' : MvPolynomialIdealCondition = -8 * (N : F) ^ 3 * r := by
    rw [hr, IsogenyEstimates.R, hordImpl, hG3]
    field_simp
    ring
  have hRangeNeSubtype : JInvariantUnlikelyIntersections.P.germInProof L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * MvPolynomialIdealCondition ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hAddBound_16)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold JInvariantUnlikelyIntersections.P.germInProof
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * MvPolynomialIdealCondition ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι MvPolynomialIdealCondition ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have hAnalyticAtNeMapZero : analyticAtInProof ≠ 0 := fun h => hAlgebraMapNeZero (by rw [h, map_zero])
  have hAnalyticAtNeMapOne : analyticAtInProof ≠ 1 := fun h => hl1Impl (by rw [h, map_one])
  have hV := IsogenyEstimates.V.maxSynthPendingDepthInProof_10 F analyticAtInProof hAnalyticAtNeMapZero hAnalyticAtNeMapOne C0
  rw [hordImpl] at hV
  have hq4 := heightBound_31 analyticAtInProof C0 4
  have hRLePow := heightBound_31 analyticAtInProof C0 5
  have hHeightEqHq4 : Height.logHeight₁ q ≤ Height.logHeight (IsogenyEstimates.V.submoduleInProof_283 analyticAtInProof C0) := hq4
  have hHeightIdentity_10 : Height.logHeight₁ r ≤ Height.logHeight (IsogenyEstimates.V.submoduleInProof_283 analyticAtInProof C0) := hRLePow
  have hz := heightLeFinrank_13 q r
  have hd := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.finrankStrictBound_3 F
  have botInProof_2 : IsogenyEstimates.affineHeightImpl (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * IsogenyEstimates.affineHeightImpl (ι analyticAtInProof) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightEqHeight_2 F, IsogenyEstimates.G.affineHeightIdentity_2 F ℂ ι analyticAtInProof]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [hRangeNeSubtype]
  have hm := UnlikelyIntersections.HeightInequalities.isAlgebraicIffIsIntegral _ _ h1728 halg
  linarith

theorem affineHeightBound_15 (l : ℂ) (hl : IsAlgebraic ℚ l) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (L : PeriodPair)
    (hc : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (complexInProof_7 : (N : ℂ) * w ∈ L.lattice)
    (hminImpl : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : JInvariantUnlikelyIntersections.G.LatticeCondition_3 L L' w) :
    IsogenyEstimates.affineHeightImpl (JInvariantUnlikelyIntersections.P.germInProof L') ≤ IsogenyEstimates.affineHeightImpl (1728 : ℂ) + Real.log 2 +
      8 * (5 * IsogenyEstimates.affineHeightImpl l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.isOfFinAddOrderInProof_2 l L hc w N hN complexInProof_7
  obtain ⟨S, hS, toBlocksInProof_2, hElimIdentity_16⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Nonsingular x y),
        JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : JInvariantUnlikelyIntersections.G.toAffinePoint_19 L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have hordImpl : addOrderOf (Point.some x y h : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := IsogenyEstimates.TranscendenceMethod.memIsAlgebraic l hl x y h hordImpl
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.finiteDimensionalMembership_2 S hS
  obtain ⟨analyticAtInProof, rfl⟩ : ∃ analyticAtInProof : F, algebraMap F ℂ analyticAtInProof = l := ⟨⟨l, hm l toBlocksInProof_2⟩, rfl⟩
  have hT0Impl : ∃ powerSeries : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Point,
      ∀ m : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Point →+ (IsogenyEstimates.weierstrassCurveSubmodule (algebraMap F ℂ analyticAtInProof)).toAffine.Point,
        (∀ (x y : F) (h : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x y),
          ∃ h' : (IsogenyEstimates.weierstrassCurveSubmodule (algebraMap F ℂ analyticAtInProof)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m powerSeries = JInvariantUnlikelyIntersections.G.toAffinePoint_19 L (algebraMap F ℂ analyticAtInProof) w := by
    cases hT : JInvariantUnlikelyIntersections.G.toAffinePoint_19 L (algebraMap F ℂ analyticAtInProof) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := hElimIdentity_16 x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨y0Impl, rfl⟩ : ∃ y0Impl : F, algebraMap F ℂ y0Impl = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x0 y0Impl := by
        refine (WeierstrassCurve.Affine.map_nonsingular (IsogenyEstimates.weierstrassCurveSubmodule analyticAtInProof).toAffine
          (algebraMap F ℂ).injective x0 y0Impl).1 ?_
        convert h using 2
        exact arrIdentityEq (algebraMap F ℂ) analyticAtInProof
      refine ⟨.some x0 y0Impl h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 y0Impl h0
      rw [e]
  obtain ⟨powerSeries, hT0Impl⟩ := hT0Impl
  exact sMemEval F analyticAtInProof hAlgebraMapNeZero hl1Impl L hc w N hN complexInProof_7 hminImpl L' hL' powerSeries hT0Impl

def toAffineInProof_2 : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def toAffineInProof_3 : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem affineHeightBound_19 : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → IsogenyEstimates.affineHeightImpl l ≤ 7 * IsogenyEstimates.affineHeightImpl x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + IsogenyEstimates.affineHeightImpl ((toAffineInProof_2.coeff i : ℤ) : ℂ) +
    IsogenyEstimates.affineHeightImpl (-((toAffineInProof_3.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := toAffineInProof_2.map (Int.castRingHom ℂ) - C x * toAffineInProof_3.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((toAffineInProof_2.coeff i : ℤ) : ℂ) + x * (-((toAffineInProof_3.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have coeffInProof_62 : ∀ i, IsAlgebraic ℚ ((toAffineInProof_2.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((toAffineInProof_3.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have hIsAlgebraicEqBy_24 : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (coeffInProof_62 i).add (hx.mul (hBi i))
  have hMvPolynomialIdentity_10 : f.eval 0 = 256 := by
    simp [hf, toAffineInProof_2, toAffineInProof_3]
  have rEqZero : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at hMvPolynomialIdentity_10
    norm_num at hMvPolynomialIdentity_10
  have hEvalIdentity_49 : f.eval l = 0 := by
    simp only [hf, toAffineInProof_2, toAffineInProof_3, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : toAffineInProof_2.natDegree ≤ 6 := by
    unfold toAffineInProof_2
    compute_degree
  have hB : toAffineInProof_3.natDegree ≤ 6 := by
    unfold toAffineInProof_3
    compute_degree
    norm_num
  have hdegImpl : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have oneLeExpExp := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightLeRange f rEqZero hIsAlgebraicEqBy_24 l hEvalIdentity_49
  have htermImpl : ∀ i, IsogenyEstimates.affineHeightImpl (f.coeff i) ≤ IsogenyEstimates.affineHeightImpl x + (Real.log 2 +
      IsogenyEstimates.affineHeightImpl ((toAffineInProof_2.coeff i : ℤ) : ℂ) + IsogenyEstimates.affineHeightImpl (-((toAffineInProof_3.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := UnlikelyIntersections.HeightInequalities.univFinCases _ _ (coeffInProof_62 i) (hx.mul (hBi i))
    have h2 := UnlikelyIntersections.HeightInequalities.isAlgebraicIffIsIntegral _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), IsogenyEstimates.affineHeightImpl (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, IsogenyEstimates.affineHeightImpl (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ (hIsAlgebraicEqBy_24 i))
  have hsum2 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => htermImpl i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum2
  have differentiableOnEqExp : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hdegImpl)
  push_cast at hsum2
  linarith

end

end UnlikelyIntersections.HeightInequalities.AddOrderOfEqIffIsAlgebraicIntCastTheory

namespace UnlikelyIntersections.HeightInequalities

theorem affineHeightLog : UnlikelyIntersections.HeightInequalities.IsAlgebraicAffineHeightCondition := by
  obtain ⟨c1, hc1⟩ := UnlikelyIntersections.HeightInequalities.AddOrderOfEqIffIsAlgebraicIntCastTheory.affineHeightBound_19
  set c0 := IsogenyEstimates.affineHeightImpl (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNBound_5 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨subfieldInProof_4, hF0, hm0⟩ := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.finiteDimensionalMembership_2 {JInvariantUnlikelyIntersections.discriminantInProof τ} (by simpa using hx)
  obtain ⟨l, hAlgebraMapNeZero, hl1Impl, hlj, F', -, hHFInProof_6, hF', -⟩ :=
    JInvariantUnlikelyIntersections.G.algebraMapInProof_24 subfieldInProof_4 hF0 (JInvariantUnlikelyIntersections.discriminantInProof τ) (hm0 _ (by simp))
  have hIsAlgebraicEqBy_10 : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, hHFInProof_6⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = JInvariantUnlikelyIntersections.discriminantInProof τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.powIdentity_330] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hAlgebraMapNeZero) (pow_ne_zero _ (sub_ne_zero.mpr hl1Impl))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 l hAlgebraMapNeZero hl1Impl
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : JInvariantUnlikelyIntersections.P.germInProof (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ) = JInvariantUnlikelyIntersections.discriminantInProof τ := by
    rw [JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.periodPairIdentity_5, div_one, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
  have hjL : JInvariantUnlikelyIntersections.P.germInProof L = JInvariantUnlikelyIntersections.discriminantInProof τ := (JInvariantUnlikelyIntersections.J.periodPair_13.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hBaseChangeIdentity_2⟩ := JInvariantUnlikelyIntersections.J.periodPair_13.2.2 _ L (hj0.trans hjL.symm)
  have adjoinMembership_4 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ hτ).lattice : Set ℂ) := by
      rw [hBaseChangeIdentity_2]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNBound_5
  have complexInProof_7 : (N : ℂ) * (s / N) ∈ L.lattice := (adjoinMembership_4 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hminImpl : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk complexInProof_8
    obtain ⟨m, n, e⟩ := (adjoinMembership_4 _).1 complexInProof_8
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have e3Impl : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := JInvariantUnlikelyIntersections.J.PeriodPairLatticeTheory_2.aIdentity_31 τ e3Impl
    have hk' : (k : ℤ) = N * m := by linarith
    have reflInProof_9 : (0 : ℤ) < N := by exact_mod_cast hN
    have hLogLeZ_2 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L (s / N) N hN complexInProof_7
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hLogLeJ : (IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (adjoinMembership_4 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (adjoinMembership_4 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hDiscriminantIdentity_2 : JInvariantUnlikelyIntersections.P.germInProof L' = JInvariantUnlikelyIntersections.discriminantInProof τ' := by
    rw [← JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.unfoldEqInProof_11 _ _ hLogLeJ, JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory.periodPairIdentity_5, hq, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
  have hb := UnlikelyIntersections.HeightInequalities.AddOrderOfEqIffIsAlgebraicIntCastTheory.affineHeightBound_15 l hIsAlgebraicEqBy_10 hAlgebraMapNeZero hl1Impl L hc (s / N) N hN complexInProof_7 hminImpl L' hL'
  rw [hDiscriminantIdentity_2] at hb
  have hlh := hc1 _ l hx he
  have hZeroLeLogHeightIdentity := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ hx
  have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hLogLePow_17 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [hLogLePow_17] at hb
  have habs := le_abs_self c0
  have k1Impl : 0 ≤ |c0| * IsogenyEstimates.affineHeightImpl (JInvariantUnlikelyIntersections.discriminantInProof τ) := mul_nonneg (abs_nonneg _) hZeroLeLogHeightIdentity
  have k2Impl : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) hLogBound_38
  have hexpImpl : (280 + |c0|) * (IsogenyEstimates.affineHeightImpl (JInvariantUnlikelyIntersections.discriminantInProof τ) + Real.log (N : ℝ) + 1) =
      280 * IsogenyEstimates.affineHeightImpl (JInvariantUnlikelyIntersections.discriminantInProof τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * IsogenyEstimates.affineHeightImpl (JInvariantUnlikelyIntersections.discriminantInProof τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [hexpImpl]
  linarith

end UnlikelyIntersections.HeightInequalities
