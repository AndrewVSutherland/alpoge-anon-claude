import Mathlib
import P.EllipticTranscendence.PeriodLattices.ToC
import P.EllipticTranscendence.PeriodLattices.MeromorphicAtHball
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.CoeMcastModularForm
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.E.ConvexHalfSpaceGtIsConstantOrIsTheory

open Metric

noncomputable section

theorem isOpenInProof_4 : IsOpen HsInProof := isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnectedInProof_3 : IsPreconnected HsInProof := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem toCMem : Complex.I ∈ HsInProof := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem indepInProof_32 {n : ℕ} (P : cardCharZero n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I toCMem
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def maxLeRange {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem mvPolynomialEqEval_27 {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem mvPolynomialEqPolynomial_28 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (maxLeRange Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold maxLeRange
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, mvPolynomialEqEval_27]

def natDegreeNeEval {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem mvPolynomialIdentity_62 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (natDegreeNeEval ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold natDegreeNeEval
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem mvPolynomialEqAlgebraMap_23 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem rangeMembership_37 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem denseRangeInProof_7 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := rangeMembership_37 K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem infiniteInProof_6 {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem isOpenInProof_26 (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (hJ2 : JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition) : ∀ s ⊆ HsInProof, IsOpen s → IsOpen (upperHalfPlaneOfComplex '' s) := by
  have han : AnalyticOnNhd ℂ upperHalfPlaneOfComplex HsInProof := hJ1.1.1.analyticOnNhd isOpenInProof_4
  rcases han.is_constant_or_isOpen isPreconnectedInProof_3 with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [unfoldUpperHalfPlaneEq, hτ] at this
    simp at this
  · exact h

theorem differentiableInProof_4 : Differentiable ℂ eeImpl := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem isOpenGtInfinite {n : ℕ} (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (hJ2 : JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition) (C : MvPolynomialPolynomialConstBallData n) (P : cardCharZero n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => upperHalfPlaneOfComplex (P.β u k)) '' HsInProof) ∧ ((fun u => upperHalfPlaneOfComplex (P.β u k)) '' HsInProof).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) HsInProof :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (eeImpl u)) HsInProof :=
    (P.diff k).comp differentiableInProof_4.differentiableOn
      (fun _ hu => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembership_2 hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) HsInProof := h1.add h2
  rcases (hd.analyticOnNhd isOpenInProof_4).is_constant_or_isOpen isPreconnectedInProof_3 with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' HsInProof) := ho HsInProof subset_rfl isOpenInProof_4
  have hVs : (fun u => P.β u k) '' HsInProof ⊆ HsInProof := by
    rintro _ ⟨u, hu, rfl⟩
    exact JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k
  have hVn : ((fun u => P.β u k) '' HsInProof).Nonempty := ⟨_, Complex.I, toCMem, rfl⟩
  have heq : (fun u => upperHalfPlaneOfComplex (P.β u k)) '' HsInProof = upperHalfPlaneOfComplex '' ((fun u => P.β u k) '' HsInProof) :=
    (Set.image_image upperHalfPlaneOfComplex (fun u => P.β u k) HsInProof).symm
  rw [heq]
  exact ⟨isOpenInProof_26 hJ1 hJ2 _ hVs hV, JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.infiniteInProof_2 hJ1 hV hVs hVn⟩

theorem sMemEval {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (hASImpl : JInvariantUnlikelyIntersections.I.SequenceOfBlowupsCondition) (matroidInProof_3 : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition) (toCInProof_6 : JInvariantUnlikelyIntersections.J.MatrixDetConditionCondition) (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (hJ2 : JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition)
    (toCInProof_5 : MvPolynomialVarsCondition) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (hNS : IsCMAlgebraMapCondition T p) (C : MvPolynomialPolynomialConstBallData n) (hCV : C.V = mvPolynomialAeval_3 p) (P : cardCharZero n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | hNeInProof
  · rw [h0]
    exact indepInProof_32 P
  rcases hASImpl n C P (C.S ∩ T) hP hNeInProof Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have hiTImpl : i ∈ T := (Finset.mem_inter.1 hi).2
  have hkT : k ∈ T := (Finset.mem_inter.1 hk).2
  have hkS : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ HsInProof, DiscriminantCondition N (upperHalfPlaneOfComplex (P.β u k)) (upperHalfPlaneOfComplex (P.β u i)) :=
    ⟨_, fun u hu => toCInProof_6 g _ _ (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    notImPosUpperHalfPlane _ _ (h0 ▸ hrel Complex.I toCMem))
  obtain ⟨Φ, -, hΦ⟩ := matroidInProof_3 N hN
  obtain ⟨y, hy, hny⟩ := hNS.2 k hkT i hiTImpl N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have hFMemDep : ∀ z : Fin n → K, MvPolynomial.eval z (natDegreeNeEval ℓ (maxLeRange Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [mvPolynomialIdentity_62, mvPolynomialEqPolynomial_28]
    rfl
  have hFNotMemP : natDegreeNeEval ℓ (maxLeRange Φ k i) ∉ p := fun h => hℓ (by rw [← hFMemDep]; exact hy _ h)
  have hfin := (toCInProof_5 K n p hp hdim _ hFNotMemP).1
  obtain ⟨isOpenInProof_31, coeffReverse⟩ := isOpenGtInfinite hJ1 hJ2 C P hP k hkS
  apply infiniteInProof_6 isOpenInProof_31 coeffReverse (denseRangeInProof_7 K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : ballInProof (P.β u) ∈ mvPolynomialAeval_3 p := hCV ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply coeffReverse
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (hCV ▸ hP.1 u' hu' : ballInProof (P.β u') ∈ mvPolynomialAeval_3 p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : ballInProof (P.β u) ∈ mvPolynomialAeval_28 p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (toCInProof_5 K n p hp hdim _ hnp).2 _ hx0
  refine ⟨ballInProof (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = upperHalfPlaneOfComplex (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = upperHalfPlaneOfComplex (P.β u i) := (congrFun hxy i).symm
  rw [hxy, mvPolynomialEqAlgebraMap_23, hFMemDep, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end JInvariantUnlikelyIntersections.E.ConvexHalfSpaceGtIsConstantOrIsTheory

namespace JInvariantUnlikelyIntersections.E

theorem toCInProof_4 : GcdConditionCondition_7 := by
  intro hASImpl matroidInProof_3 ncardInProof_10 _ hJ1 hJ2 toCInProof_5 K _ _ _ n p hp hdim T hNS C hCV P hP
  exact ConvexHalfSpaceGtIsConstantOrIsTheory.sMemEval hASImpl matroidInProof_3 ncardInProof_10.1 hJ1 hJ2 toCInProof_5 p hp hdim T hNS C hCV P hP

theorem hyNPos_9 (hASImpl : JInvariantUnlikelyIntersections.I.SequenceOfBlowupsCondition) (toCInProof_5 : MvPolynomialVarsCondition) : AlgebraicNumbersCondition :=
  toCInProof_4 hASImpl JInvariantUnlikelyIntersections.J.coeMcast JInvariantUnlikelyIntersections.J.hyNPosTheo JInvariantUnlikelyIntersections.J.hyNPos_5 JInvariantUnlikelyIntersections.J.mulIdentityOfReal
    JInvariantUnlikelyIntersections.J.symOfApply toCInProof_5

end JInvariantUnlikelyIntersections.E
