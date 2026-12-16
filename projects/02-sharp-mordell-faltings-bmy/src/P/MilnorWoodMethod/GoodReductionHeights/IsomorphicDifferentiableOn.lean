import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open Metric Set

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (detIdentity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : GenIndexLocRedData k y n) {R : Subalgebra k K}

private lemma subsetAdjoinMem_4 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma genLeDetLog (hR : A.SignIdentityWittVectorCondition R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma valuePos_155 {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma pointEq {s : K} (hs : s ∈ R) (φ : MvPolynomialAevalCondition R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [MvPolynomialAevalCondition.val, hs, dite_true]

private lemma valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  rw [pointEq R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma algebraMapInProof_2 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : MvPolynomialAevalCondition R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [pointEq (R.mul_mem hs ht), pointEq hs, pointEq ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuationEqUnder {s : K} (hs : s ∈ R) (m : ℕ) (φ : MvPolynomialAevalCondition R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [pointEq (R.pow_mem hs m), pointEq hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma valuationNeZero {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : MvPolynomialAevalCondition R) : φ.val s ≠ 0 := by
  intro h
  have := algebraMapInProof_2 hs hs' φ
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

private lemma continuousGt_2 (s : K) : Continuous fun φ : MvPolynomialAevalCondition R => φ.val s := by
  have : Continuous fun φ : MvPolynomialAevalCondition R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section SubalgebraIdealCondition_2
variable {y : Fin d → K} (A : GenIndexLocRedData k y n) {R : Subalgebra k K} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n}

private lemma normLeC_18 {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hT : A.DifferentiableOnBallCondition b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.mvPolynomialEqAdjoin, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, hValues_6⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((continuousGt_2 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (hValues_6 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma detIdentityIdentity_6 (φ : MvPolynomialAevalCondition R) : detIdentity (φ.inlIdentity (A.w ∘ A.o)) = 1 + detIdentity (φ.inlIdentity A.submonoidEndRes) := by
  simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, Function.comp_apply, Fin.sum_univ_succ, A.one, valuationEqOne, norm_one, one_pow, GenIndexLocRedData.submonoidEndRes]

private lemma normLeDetIdentity_8 (hR : A.SignIdentityWittVectorCondition R) (hB : PosMatrixSubData R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [detIdentityIdentity_6 A φ])⟩

private lemma isomorphicInProof_4 (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n}
    (hT : A.DifferentiableOnBallCondition b T) : T.IsomorphicImpl_2 U.α (MvPolynomialAevalCondition.val (A.σ b) ∘ T.ι) := by
  have hMatrixZModEqMapSub : A.σ b ∈ R := hR.1 (A.s b)
  have algebraMapInProof_146 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => normLeC_18 A hT (subsetAdjoinMem_4 A b (A.o i))
  obtain ⟨B, hB⟩ := normLeDetIdentity_8 A hR hU.normLeEval b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have hvImpl : x.val (A.σ b) ≠ 0 := valuationNeZero hMatrixZModEqMapSub (hR.2.2 b).1 algebraMapInProof_146 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + detIdentity (x.inlIdentity A.submonoidEndRes) := by unfold detIdentity; positivity
  have hupImpl : 1 + detIdentity (x.inlIdentity A.submonoidEndRes) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← detIdentityIdentity_6 A x]
    calc ∑ i, ‖x.inlIdentity (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.inlIdentity (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← algebraMapInProof_2 hMatrixZModEqMapSub (genLeDetLog A hR b (subsetAdjoinMem_4 A b (A.o i))), mul_div_cancel₀ _ algebraMapInProof_146]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have hdownImpl : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) := by simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hU.proj]
  refine ⟨hvImpl, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht hupImpl
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs hdownImpl
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma differentiableOnInProof_8 {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : DerivationDimKerIsClopenFormallyData U ξ D)
    {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hon : T.MonoMonotoneFiniteSetoidData U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (MvPolynomialAevalCondition.val s ∘ T.ι) T.mvPolynomialEqAdjoin :=
  (hon.1.2.2.2.1 _ (hU.detIdentityZeroLeOne s hs)).1 T.mvPolynomialEqAdjoin T.ι hon.2.2

private lemma isomorphicGtLog (hR : A.SignIdentityWittVectorCondition R) {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hT : A.DifferentiableOnBallCondition b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (hSMemR : s ∈ R) (hRMembership_4 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.IsomorphicImpl_2 (fun φ => Real.log (detIdentity (φ.inlIdentity w))) (MvPolynomialAevalCondition.val s ∘ T.ι) := by
  choose M hM using fun i => normLeC_18 A hT (hw i)
  obtain ⟨M₀, hOneBound_23⟩ := normLeC_18 A hT hj
  have hValues_2 : ∀ i, w i / s ∈ R := fun i => genLeDetLog A hR b (hw i)
  have hLogLeR : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (hValues_2 i) hSMemR
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have hvImpl : x.val s ≠ 0 := valuationNeZero hSMemR hRMembership_4 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← algebraMapInProof_2 (hValues_2 i) hSMemR, div_mul_cancel₀ _ hs0]
  have hupImpl : detIdentity (x.inlIdentity w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc detIdentity (x.inlIdentity w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have hdownImpl : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * detIdentity (x.inlIdentity w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← algebraMapInProof_2 (genLeDetLog A hR b hj) (hLogLeR j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ detIdentity (x.inlIdentity w) :=
      Finset.single_le_sum (f := fun i => ‖x.inlIdentity w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (hOneBound_23 ζ hζ).trans (le_max_left _ _)
  have hn : 0 < detIdentity (x.inlIdentity w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨hvImpl, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn hupImpl
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs hdownImpl
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end SubalgebraIdealCondition_2

section CharZeroFilterConditionCondition
variable (A : MvPolynomialLenData k K n) {R : Subalgebra k K} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n}

private lemma mulMemPowMem {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D)
    {ω : Fin A.N → K} (hω : ArithmeticConeCondition A c ω) (hMem_38 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.LinearIndependentCondition (fieldEquivMatrixCondition A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (hMem_38 b).1
  refine ⟨A.N, fun b => MvPolynomialAevalCondition.val (A.σ b ^ c * ω b), fun b => hU.detIdentityZeroLeOne _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have hNeInProof : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine valuationNeZero (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (hMem_38 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, valuePos_155 A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (hNeInProof _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fieldEquivMatrixCondition, sub_add_cancel]
    rfl

private lemma isomorphicInProof_6 {c : ℕ} (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) {ω : Fin A.N → K}
    (hω : ArithmeticConeCondition A c ω) (hMem_38 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n}
    (hT : A.DifferentiableOnBallCondition b T) : T.IsomorphicImpl_2 (fieldEquivMatrixCondition A U c ω) (MvPolynomialAevalCondition.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (hMem_38 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => normLeC_18 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := isomorphicInProof_4 A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨algebraMapInProof_146, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at algebraMapInProof_146 hα ⊢
  set x := T.ι ζ
  have hL0Impl : x.val (ω b) ≠ 0 := valuationNeZero (hMem_38 b).1 (hMem_38 b).2 (hω b).1 x
  refine ⟨hL0Impl, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : detIdentity (x.inlIdentity fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have htbImpl : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, algebraMapInProof_2 (R.pow_mem (hσ b) c) (hMem_38 b).1, valuationEqUnder (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have hTranscendentalDistinct_2 : 0 < t b := by rw [htbImpl]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have hvImpl : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, algebraMapInProof_2 (genLeDetLog A hR b (hg b')) (hF b)]
    simp only [ht, hvImpl, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have hSLeMul : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have hSge : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have hM0Impl : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have logInProof_152 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log hTranscendentalDistinct_2 hSge
  have hLogIdentity_3 : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul hM0Impl.ne' hTranscendentalDistinct_2.ne']; exact Real.log_le_log (hTranscendentalDistinct_2.trans_le hSge) hSLeMul
  have hLogIdentity_19 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [htbImpl, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold fieldEquivMatrixCondition
  rw [hS, abs_le]
  constructor <;> nlinarith

end CharZeroFilterConditionCondition

theorem isomorphicDifferentiableOn : SubalgebraConditionCondition_8 := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω hMem_38 => ⟨mulMemPowMem A hc hR hU hω hMem_38,
    fun b T hT _ => isomorphicInProof_6 A hR hU hω hMem_38 hT⟩, fun b T hT hon => ⟨fun s hs =>
    differentiableOnInProof_8 hU hon hs, fun r w s hs0 hSMemR hRMembership_4 hw ⟨j, hj, hj0⟩ =>
    isomorphicGtLog A hR hT w hs0 hSMemR hRMembership_4 hw hj hj0⟩⟩

end Arithmetic.MilnorWood.Cone
