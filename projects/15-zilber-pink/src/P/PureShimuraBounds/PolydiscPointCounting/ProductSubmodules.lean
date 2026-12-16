import P.PureShimuraBounds.PolydiscPointCounting.AnalyticOnNhdTail
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.RefFderivCompTheory
open MvPolynomial Matrix PureShimuraBounds.ValInvImpTheory Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem mvPolynomialInProof_505 : MvPolynomialAevalCondition_8 ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem inrTotalDegreeMul (h : MvPolynomialAevalCondition_8 ζ R P) (i : κ) : MvPolynomialAevalCondition_8 ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem totalDegreeSubCoeffSub (h : MvPolynomialAevalCondition_8 ζ R P) (k : MvPolynomialAevalCondition_8 ζ R' Q) : MvPolynomialAevalCondition_8 ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem castLeMvPolynomial (h : MvPolynomialAevalCondition_8 ζ R P) (l : R ≤ R') : MvPolynomialAevalCondition_8 ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem inlEqPow (i : κ) : MvPolynomialAevalCondition_8 ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ inrTotalDegreeMul mvPolynomialInProof_505 i
end
theorem transLePolySubset (l : ρ ≤ ρ') : RangeIsAlgClosedCondition ρ a ⊆ RangeIsAlgClosedCondition ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem polyInProof_5 : subalgebraInProof a ⊆ RangeIsAlgClosedCondition 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem degreeOfEqMinpoly (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem productSubmodules {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem elimMono {φ : V a → V r} (p : Lst ζ R ρ φ) (i : Fin r) : ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := g l
  exact ⟨Q, q1Impl, q2Impl, fun x hx => by simpa only [e x hx] using q3Impl x hx⟩
theorem equivFinCardSubtypeLe {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, MatrixDimDimData ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ subalgebraInProof (d i), φ i x = p) : MvPolynomialSubmoduleSubgroupData ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : IntermediateFieldGeneralType) (unit : SubringAnalyticOnNhdCondition) (evalBoundInProof : AnalyticOnNhdSubringCondition) (ref : SubringSubalgebraCondition_5) (ord : BasisIntermediateFieldCondition) (L : SubmoduleCompletionMvPolynomialData ζ F) (B : ContainsSpecialLinearImpl R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (powIdentity_2 le_rfl).trans (h.L.grImpl.le y)) l R)
theorem factorialBound (j : ℕ) : ContainsSpecialLinearImpl (F^[j] R) := h.le (j := 0) h.B
theorem mulEqDiagonal {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.grImpl.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : subringInProof_3 k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.factorialBound j)
theorem analyticAtGtPolynomial (p : Lst ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (RangeIsAlgClosedCondition ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem valGt (p : Lst ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : Lst ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem isAlgClosedIsLocalRing (p : MatrixDimDimData ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : MatrixDimDimData ζ (F^[k] R) ρ φ := ⟨h.valGt p.1 l, p.2⟩
theorem comapIdentity (p : MatrixDimDimData ζ (F^[j] R) ρ φ) (q : MatrixDimDimData ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (RangeIsAlgClosedCondition ρ' a') (RangeIsAlgClosedCondition ρ a)) : MatrixDimDimData ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.analyticAtGtPolynomial p.1 _ (m hx)).differentiableAt (h.analyticAtGtPolynomial q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem rtImpl {r' : ℕ} (p : Lst ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (RangeIsAlgClosedCondition ρ a)) (z : ∀ i, MvPolynomialAevalCondition_8 ζ 9 (P i))
    (e : ∀ x ∈ RangeIsAlgClosedCondition ρ a, ∀ i, (ringHomBound (P i) (φ x)).eval (f x i) = 0 ∧ (ringHomBound (P i) (φ x)).derivative.eval (f x i) ≠ 0) : Lst ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨castLeMvPolynomial (z i) (le_trans (by decide) (h.factorialBound j)), fun x hx => e x hx i⟩
theorem comapIffValuation_2 (p : MvPolynomialSubmoduleSubgroupData ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : MvPolynomialSubmoduleSubgroupData ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.isAlgClosedIsLocalRing (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem accCard {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, MatrixDimDimData ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, MvPolynomialSubmoduleSubgroupData ζ (F^[j] R) (subalgebraInProof (d i)) fun a ψ => MapsTo ψ (RangeIsAlgClosedCondition 1000 a) (RangeIsAlgClosedCondition ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ subalgebraInProof (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (RangeIsAlgClosedCondition 1000 a) (RangeIsAlgClosedCondition ρ (d i)) → W i a ψ → ∀ x ∈ subalgebraInProof a, ψ x = z →
      Q a (χ i ∘ ψ)) : MvPolynomialSubmoduleSubgroupData ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine equivFinCardSubtypeLe (ι := Σ i, Fin (n i)) (h.mulEqDiagonal (le_trans ?_ (evalGtIdentity (j := 0) (h.factorialBound j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.comapIdentity (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem aIdentity (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.factorialBound j))
theorem starIdentity (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.aIdentity j))).2 (h.aIdentity j)]
theorem normStrictBound (l : a ≤ F^[j] R) : MvPolynomialSubmoduleSubgroupData ζ (F^[4 + (3 + j)] R) (subalgebraInProof a) fun a' ψ => MapsTo ψ (RangeIsAlgClosedCondition 1000 a') (RangeIsAlgClosedCondition (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ RangeIsAlgClosedCondition 1000 a', ∀ y ∈ RangeIsAlgClosedCondition 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (RangeIsAlgClosedCondition (1 + 1 / F^[j] R) a) →
      (∀ z ∈ RangeIsAlgClosedCondition (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.accCard (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.isAlgClosedIsLocalRing (h1 i).1) (fun i a ψ => MapsTo ψ (RangeIsAlgClosedCondition 1000 a) (RangeIsAlgClosedCondition 2 (d i)) ∧
    ∀ x ∈ RangeIsAlgClosedCondition 1000 a, ∀ y ∈ RangeIsAlgClosedCondition 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.comapIffValuation_2 (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (transLePolySubset ((h.starIdentity _).trans (by norm_num))), m.1.mono_right (transLePolySubset (h.starIdentity _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : RangeIsAlgClosedCondition 3 (d i) ⊆ RangeIsAlgClosedCondition 1000 (d i) := transLePolySubset (by norm_num)
  have e1 := h.evalBoundInProof _ (q ∘ χ i) _ ((n.comp (h.analyticAtGtPolynomial (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.mulEqDiagonal (evalGtIdentity (h.factorialBound (1 + j)) (coeffEqSupport (h.factorialBound _) (by decide))
    (evalGtIdentity (j := 0) (h.factorialBound _) (h1 i).1.1.1 (h.le le_rfl)))
  have e3Impl : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have e4 := h.aIdentity (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end PureShimuraBounds.PolydiscPointCounting.RefFderivCompTheory
