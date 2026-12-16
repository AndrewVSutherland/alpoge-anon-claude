import P.PureShimuraBounds.PolydiscPointCounting.AnalyticOnNhdTail
import P.SiegelModularVarieties.ThetaSeriesAnalysis.AddGt

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem valuationSubringInProof_108 {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : valuationSubringInProof R S f g) : valuationSubringInProof R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem valuationSubringInProof_96 (h : valuationSubringInProof R S f g) (e : ∀ x ∈ S, g' x = g x) : valuationSubringInProof R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem algebraMapMemValuationSubring (c : ℂ) : valuationSubringInProof R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem valuationSubringGtMul_2 (i : Fin m) (c : ℂ) (h : valuationSubringInProof R S f g) : valuationSubringInProof (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem analyticOnNhdAnalyticAt (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, valuationSubringInProof R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : PrimrecPredEncCondition R S f := by
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨analyticAtGtPolynomial, fun i j => valuationSubringInProof_96 ((h i).2 j) fun x hx => by rw [fderiv_apply (analyticAtGtPolynomial x hx).differentiableAt]; rfl⟩
end

theorem analyticAtGtMatrix (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem analyticAtGtExp_2 (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (analyticAtGtMatrix i z)).cexp'
theorem fderivEqExp (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem analyticAtInProof_18 (z : V a) : AnalyticAt ℂ eeImpl z := AnalyticAt.pi fun i => analyticAtGtExp_2 _ i z
theorem fderivEqSingle (z : V a) (j : Fin a) : fderiv ℂ eeImpl z (Pi.single j 1) = (2 * π * I * eeImpl z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (analyticAtInProof_18 z).differentiableAt i) _).symm.trans ((fderivEqExp _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [eeImpl]
  · simp [h]
theorem expIdentity_143 (z : V a) (j : Fin a) : (eeImpl z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, eeImpl]
theorem expIdentity_80 (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem kMembership_7 {z : V a} (h : z ∈ matrixInProof_55 (3 / 4) a) : eeImpl z ∈ RangeIsAlgClosedCondition 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [eeImpl, expIdentity_80]
  have h6Impl : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem zMemMatrix {z : V a} (h : z ∈ submoduleInProof_39 a) : z ∈ matrixInProof_55 (3 / 4) a := fun j => by linarith [(h j).2]

def hcoordEachInl (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (eeImpl z)) (eeImpl z)) (Fin.append (fun j => (eeImpl z j)⁻¹) z)

section
variable {f : V a → V m}
theorem addCasesAppendLeft {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (eeImpl z) i) (h2 : ∀ j, P (eeImpl · j)) (h3 : ∀ j, P fun z => (eeImpl z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (hcoordEachInl f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [hcoordEachInl, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem castAddIdentity_19 (z : V a) (i : Fin m) : hcoordEachInl f z ((i.castAdd a).castAdd _) = f (eeImpl z) i := by simp only [hcoordEachInl, Fin.append_left]
theorem natAddIdentity_19 (z : V a) (j : Fin a) : hcoordEachInl f z ((j.natAdd m).castAdd _) = eeImpl z j := by simp only [hcoordEachInl, Fin.append_left, Fin.append_right]
theorem castAddIdentity_20 (z : V a) (j : Fin a) : hcoordEachInl f z ((j.castAdd a).natAdd _) = (eeImpl z j)⁻¹ := by simp only [hcoordEachInl, Fin.append_left, Fin.append_right]
theorem natAddIdentity_11 (z : V a) (j : Fin a) : hcoordEachInl f z ((j.natAdd a).natAdd _) = z j := by simp only [hcoordEachInl, Fin.append_right]

theorem analyticOnNhdGtFderiv_4 (h : PrimrecPredEncCondition R (RangeIsAlgClosedCondition 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (hcoordEachInl f · i) (matrixInProof_55 (3 / 4) a) ∧
    ∀ j, valuationSubringInProof (R + 1) (matrixInProof_55 (3 / 4) a) (hcoordEachInl f) fun x => fderiv ℂ (hcoordEachInl f · i) x (Pi.single j 1) := by
  refine (addCasesAppendLeft (P := fun g => AnalyticOnNhd ℂ g (matrixInProof_55 (3 / 4) a) ∧
    ∀ j, valuationSubringInProof (R + 1) (matrixInProof_55 (3 / 4) a) (hcoordEachInl f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => analyticAtGtExp_2 _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => analyticAtGtMatrix i z, fun j => ?_⟩)
  · exact (analyticAtGtMatrix i _).comp ((h.1 _ (kMembership_7 hz)).comp (analyticAtInProof_18 z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine valuationSubringInProof_96 (valuationSubringGtMul_2 ((j.natAdd m).castAdd _) (2 * π * I) (valuationSubringInProof_108 (f := fun z => f (eeImpl z)) _ castAddIdentity_19 le_rfl
      ⟨P, h1, fun z hz => h2 _ (kMembership_7 hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (kMembership_7 hz)).differentiableAt
    have e := (analyticAtInProof_18 z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, natAddIdentity_19]
    simp [fderivEqSingle]
  · exact valuationSubringInProof_96 (valuationSubringGtMul_2 ((i.natAdd m).castAdd _) _ (algebraMapMemValuationSubring 1)) fun z _ => by rw [natAddIdentity_19]; exact fderivEqExp _ i z _
  · simp only [expIdentity_143]
    exact ⟨fun z _ => analyticAtGtExp_2 _ i z, fun j => valuationSubringInProof_96 (valuationSubringGtMul_2 ((i.castAdd a).natAdd _) _ (algebraMapMemValuationSubring 1)) fun z _ => by
      rw [castAddIdentity_20, expIdentity_143]; exact fderivEqExp _ i z _⟩
  · exact valuationSubringInProof_96 (algebraMapMemValuationSubring ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem analyticOnNhdGtFderiv_2 (h : PrimrecPredEncCondition R (RangeIsAlgClosedCondition 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (eeImpl z) i) (matrixInProof_55 (3 / 4) a) ∧
    ∀ j, valuationSubringInProof (R + 1) (matrixInProof_55 (3 / 4) a) (hcoordEachInl f) fun x => fderiv ℂ (fun z => f (eeImpl z) i) x (Pi.single j 1) := by
  simpa only [castAddIdentity_19] using analyticOnNhdGtFderiv_4 h ((i.castAdd a).castAdd _)

theorem valuationSubringGt_3 (j : Fin a) : valuationSubringInProof (R + 1) S (hcoordEachInl f) (· j) ∧ valuationSubringInProof (R + 1) S (hcoordEachInl f) (eeImpl · j) ∧ valuationSubringInProof (R + 1) S (hcoordEachInl f) fun z => (eeImpl z j)⁻¹ :=
  ⟨valuationSubringInProof_96 (valuationSubringGtMul_2 ((j.natAdd a).natAdd _) 1 (algebraMapMemValuationSubring 1)) fun z _ => by rw [natAddIdentity_11, one_mul, mul_one],
    valuationSubringInProof_96 (valuationSubringGtMul_2 ((j.natAdd m).castAdd _) 1 (algebraMapMemValuationSubring 1)) fun z _ => by rw [natAddIdentity_19, one_mul, mul_one],
    valuationSubringInProof_96 (valuationSubringGtMul_2 ((j.castAdd a).natAdd _) 1 (algebraMapMemValuationSubring 1)) fun z _ => by rw [castAddIdentity_20, one_mul, mul_one]⟩

theorem impValuationSubring_2 {G : V a → matrixDim n q} (h : EvenAevalIdentityValuationData R (fun z => Fin.append (f (eeImpl z)) (eeImpl z)) G) : EvenAevalIdentityValuationData (R + 1) (hcoordEachInl f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => valuationSubringInProof_108 (Fin.castAdd _) (fun z i => by simp only [hcoordEachInl, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem analyticOnNhdInProof_12 {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : valuationSubringInProof R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (analyticAtGtMatrix i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem isOpenMatrix_2 (η : ℝ) : IsOpen (matrixInProof_55 η a) := by
  rw [matrixInProof_55, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem castLeDim {G : V a → matrixDim n q} {G' : V a → matrixDim q n} {T : Fin a → PrimrecConstCondition n} (h : distLeAdd R G G' T) (hR : R ≤ R') : distLeAdd R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.analyticAtGtPolynomial,
    fun j => ⟨(h.aevalIdentity j).1, (h.aevalIdentity j).2.1, fun i k => ((h.aevalIdentity j).2.2 i k).trans r⟩, h.mapsToIdentity, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.grImpl z hz hr i k).1.trans this, (h.grImpl z hz hr i k).2.trans this⟩

theorem matrixIdentity_63 {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ submoduleInProof_39 a, eval (eeImpl z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [expIdentity_80, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem totalDegreeLeR {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : MvPolynomialAevalCondition_8 ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem detNeNorm {c : PrimrecConstCondition n} (h : ∀ i k, ‖(c - 1 : PrimrecConstCondition n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, hvImpl⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [hvImpl] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : PrimrecConstCondition n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : PrimrecConstCondition n) i l), show ‖(c - 1 : PrimrecConstCondition n) i l‖ = ‖c i l - (1 : PrimrecConstCondition n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem pNeNatDegree_2 {G : matrixDim n q} {B : matrixDim q n} {κ : PrimrecConstCondition n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem a4Impl {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory

namespace PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory
open Complex Matrix Finset
open SiegelOptimalBounds (StdElimCondition SubmoduleCardCondition_3 ContDiffSubmoduleExtCondition submoduleExt_4 submoduleExt)
open SiegelOptimalBounds.DeprecatedContDiffTheory hiding eeImpl matrixIdentity_63
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 W SubringPullCondition_3 MvPolynomialReflMoveIntegerCases)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (submoduleInProof_4 J)} {z : (J → ℝ) → V a}

structure BsImpl (L : List (submoduleInProof_4 J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  mvPolynomialMemP : SubringPullCondition_3 d L
  analyticAtGtPolynomial : ContDiff ℝ ω z
  coeffIffRange : Set.range z = submoduleInProof_39 a
  w : ∀ j, StdElimCondition L d (z · j) ∧ (StdElimCondition L d fun t => eeImpl (z t) j) ∧ (StdElimCondition L d fun t => (eeImpl (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem BsImpl.powBoundCastInjective (h : BsImpl L z b) (t : J → ℝ) : z t ∈ submoduleInProof_39 a := h.coeffIffRange ▸ Set.mem_range_self t
theorem BsImpl.up (h : BsImpl L z b) {L' : List (submoduleInProof_4 J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : SubringPullCondition_3 d L') : BsImpl L' z d :=
  ⟨hn, h.analyticAtGtPolynomial, h.coeffIffRange, fun j => ⟨addMem (addMemNegMem hL (h.w j).1) hd, addMem (addMemNegMem hL (h.w j).2.1) hd, addMem (addMemNegMem hL (h.w j).2.2.1) hd,
    MaxSynthPendingDepthDifferentiableTheory.A.up hd (MaxSynthPendingDepthDifferentiableTheory.A.intermediateFieldGt hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem fderivIdentity_128 (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(differentiableAtEqFderiv hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem e3Impl {w : V a} (h : w ∈ submoduleInProof_39 a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem fderivBound_7 (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ submoduleInProof_39 a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := fderivBound_2 (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := e3Impl hz k
  have subalgebraInProof_4 := Real.exp_pos (-π * (z t k).im)
  rw [fderivIdentity_31 d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos subalgebraInProof_4,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have tendstoGtAtTop := mul_nonneg subalgebraInProof_4.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 subalgebraInProof_4.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg tendstoGtAtTop (sub_nonneg.2 Real.two_le_pi)]

theorem addMemMulOneGt (casesOnInProof_4 : SiegelOptimalBounds.SubmoduleSubmoduleExtCondition) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, StdElimCondition L b fun t => F (z t) i) (hg : valuationSubringInProof R S F g) : StdElimCondition L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (casesOnInProof_4 _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem step1Impl (adj : SiegelOptimalBounds.OneTraceCondition) (casesOnInProof_4 : SiegelOptimalBounds.SubmoduleSubmoduleExtCondition) (h : BsImpl L z b) (hK : SubmoduleCardCondition_3 L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : PrimrecPredEncCondition R (RangeIsAlgClosedCondition 1000 a) f) (hA : ∀ i, ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, StdElimCondition L' b fun t => hcoordEachInl f (z t) i) ∧ SubringPullCondition_3 (3 * (b * b)) L' ∧ SubmoduleCardCondition_3 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, a4Impl⟩ := (casesOnInProof_4 _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (eeImpl (z t)) i
  have tb := fun t => zMemMatrix (h.powBoundCastInjective t)
  have analyticAtGtPolynomial : ∀ i, ContDiff ℝ ω fun t => f (eeImpl (z t)) i := fun i => contDiffGt_2 (fun t => (analyticOnNhdGtFderiv_2 hN i).1 _ (tb t)) h.analyticAtGtPolynomial
  have b1Impl : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → submoduleExt J, (∀ k, StdElimCondition L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (eeImpl (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (eeImpl (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, addBound⟩, zMod_4⟩ := aevalEqZero_4 p0 ((totalDegreeLeR p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine totalDegreeEqAeval_2 (P := fun g => StdElimCondition L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨mulGt_10 c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (eeImpl (z t)) (r k))
      (fun k => ⟨addMem ((casesOnInProof_4 _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        contDiffGt_2 (f := fun w => MvPolynomial.eval (eeImpl w) (r k)) (fun t => analyticOnNhdInProof_12 isOpen_univ (fun w _ => analyticAtInProof_18 w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.analyticAtGtPolynomial⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => addBound (matrixIdentity_63 ?_)⟩
    · rw [zMod_4]
      exact p2 _ (kMembership_7 (tb t))
    · rw [← h.coeffIffRange]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q q1Impl q2Impl q3Impl using Q
  have ValuationSubringValuationMemMvData : ∀ i, StdElimCondition L' b fun t => hcoordEachInl f (z t) i := addCasesAppendLeft (P := fun g => StdElimCondition L' b fun t => g (z t)) (fun i => addMem (a3 i) (by omega))
    (fun j => addMemNegMem a2 (h.w j).2.1) (fun j => addMemNegMem a2 (h.w j).2.2.1) fun j => addMemNegMem a2 (h.w j).1
  refine ⟨L', a2, ValuationSubringValuationMemMvData, a4Impl (casesOnInProof h.mvPolynomialMemP (by omega)) fun i => ⟨fun _ => (analyticAtGtPolynomial i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.mvPolynomialMemP u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (analyticAtGtPolynomial i).of_le le_top) (fun i k => (q1Impl i k).1) q2Impl (fun i => mvPolynomialDistinct_7 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (q1Impl i _).2).mul ((analyticAtGtPolynomial i).pow k)) (q3Impl i)) a1⟩
  rw [show submoduleExt_4 j (fun t => f (eeImpl (z t)) i) = _ from funext fun t => fderivIdentity_128 h.analyticAtGtPolynomial ((analyticOnNhdGtFderiv_2 hN i).1 _ (tb t)).differentiableAt _]
  exact sumGt_6 _ fun k => addMem (addGtMul (addMemNegMem a2 ((submoduleExt_3 casesOnInProof_4 (h.w k).1 h.mvPolynomialMemP).2 j))
    (addMemMulOneGt casesOnInProof_4 tb hR ValuationSubringValuationMemMvData ((analyticOnNhdGtFderiv_2 hN i).2 k))) (by omega)

theorem step2Impl (adj : SiegelOptimalBounds.OneTraceCondition) (lin : SiegelOptimalBounds.CardCondition_2) (casesOnInProof_4 : SiegelOptimalBounds.SubmoduleSubmoduleExtCondition) {L₀ : List (submoduleInProof_4 J)} (h : BsImpl L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → matrixDim n q} {β : V a → matrixDim q n} {κ : PrimrecConstCondition n} {R : ℕ}
    (hR : R ≤ b) (AddSubgroupDiffDifferentiableData : AnalyticOnNhd ℂ F (matrixInProof_55 (3 / 4) a)) (ValuationMvPolynomialCondition : ∀ i k, AnalyticOnNhd ℂ (G · i k) (matrixInProof_55 (3 / 4) a)) (hS : EvenAevalIdentityValuationData R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, valuationSubringInProof R (matrixInProof_55 (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : PrimrecConstCondition q) i k)
    (hβ : ∀ i k, valuationSubringInProof b (matrixInProof_55 (3 / 4) a) F (β · i k)) (valuationLePow : ∀ z ∈ submoduleInProof_39 a, ∀ i k, ‖(G z * β z - 1 : PrimrecConstCondition n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : PrimrecConstCondition n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (l2Impl : ∀ i, StdElimCondition L b fun t => F (z t) i) (expLeNorm : SubringPullCondition_3 (3 * (b * b)) L) (logLeMul : SubmoduleCardCondition_3 L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, StdElimCondition L' B fun t => G (z t) i k) ∧ SubringPullCondition_3 B L' ∧ SubmoduleCardCondition_3 L' (c + 6) B := by
  have tb := fun t => zMemMatrix (h.powBoundCastInjective t)
  have b1Impl : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have b2Impl : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have b3Impl : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => detNeNorm fun i k => (valuationLePow _ (h.powBoundCastInjective t) i k).1
  have bkImpl := fun t => pNeNatDegree_2 hκ (n1 t).1
  have hMulEqLeRfl : ∀ i k, StdElimCondition L (b * b) fun t => β (z t) i k := fun i k => addMemMulOneGt casesOnInProof_4 tb le_rfl l2Impl (hβ i k)
  have w1Impl := addGtMul_3 (P := fun t => (β (z t))ᵀ) (fun i k => hMulEqLeRfl k i) fun i k => addMemMulOneGt casesOnInProof_4 tb hR l2Impl (hΓ i k)
  have w2Impl := addGtMul_3 w1Impl hMulEqLeRfl
  obtain ⟨L₂, s1, s2, s3Impl, s4Impl⟩ := addGt_29 adj casesOnInProof_4 (by omega) (by omega) (addMem (cardGtDet w2Impl) b3Impl) (fun t => (bkImpl t).1)
    (casesOnInProof expLeNorm (by omega)) logLeMul
  obtain ⟨X, hBoxGtQ, hNonsingInvMulIdentity⟩ : ∃ X : (J → ℝ) → matrixDim n q, (∀ i k, StdElimCondition L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => addMem (addGtMul_3 (fun i k => addGtMul s2 (addMemNegMem s1 (addMem (cardGtAdjugate w2Impl i k) b3Impl))) (fun i k => addMemNegMem s1 (w1Impl i k)) i k)
      (by omega), fun t => (bkImpl t).2⟩
  have caImpl : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : PrimrecConstCondition n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (ValuationMvPolynomialCondition i l _ (tb t)).mul (analyticOnNhdInProof_12 (isOpenMatrix_2 _) AddSubgroupDiffDifferentiableData (hβ l k) _ (tb t))
  have analyticAtGtPolynomial : ∀ i k, ContDiffSubmoduleExtCondition fun t => (G (z t) * β (z t) : PrimrecConstCondition n) i k := fun i k _ => (contDiffGt_2 (fun t => caImpl t i k) h.analyticAtGtPolynomial).of_le le_top
  choose Ω oneMemPow powBoundInProof using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → PrimrecConstCondition n, O = fun j t => X t *
    ((∑ k, submoduleExt_4 j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => submoduleExt_4 j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have valuationSubringInProof_14 : ∀ j i k, StdElimCondition L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine addMem (addGtMul_3 hBoxGtQ (D' := b * b + 3 * (b * b)) (fun i k => addMemNegMem s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine addGt_21 (addMem (addGtMul_3 (D := b + b + b * b) (fun i k => ?_) hMulEqLeRfl i k) (by omega)) ((submoduleExt_3 casesOnInProof_4 (hMulEqLeRfl i k) expLeNorm).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sumGt_6 _ fun l => addGtMul (addMemNegMem l1 ((submoduleExt_3 casesOnInProof_4 (h.w l).1 h.mvPolynomialMemP).2 j)) (addMemMulOneGt casesOnInProof_4 tb hR l2Impl (oneMemPow l i k))
  have submoduleMvPowerSeries : ∀ j t i k, submoduleExt_4 j (fun t => (G (z t) * β (z t) : PrimrecConstCondition n) i k) t = (G (z t) * β (z t) * O j t : PrimrecConstCondition n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, submoduleExt_4 j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (fderivIdentity_128 h.analyticAtGtPolynomial (ValuationMvPolynomialCondition i k _ (tb t)).differentiableAt _).trans ?_
      simp only [powBoundInProof _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, submoduleExt_4]
    rw [hO, ← Matrix.mul_assoc, hNonsingInvMulIdentity, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact fderivIdentity_33 (fun i k => (differentiableAtEqFderiv (ValuationMvPolynomialCondition i k _ (tb t)).differentiableAt (h.analyticAtGtPolynomial.differentiable (by simp) t) 0).1)
      (fun i k => ((submoduleExt_3 casesOnInProof_4 (hMulEqLeRfl i k) expLeNorm).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, a4Impl⟩ := (casesOnInProof_4 _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : PrimrecConstCondition n) p.1 p.2
  have n2Impl : SubringPullCondition_3 B L₂ := casesOnInProof s3Impl (by omega)
  have MatrixDetCondition : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have b0Impl : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) n2Impl
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, a4Impl n2Impl fun p => ⟨analyticAtGtPolynomial _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) s4Impl n2Impl
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) analyticAtGtPolynomial (fun j i k => addMem (valuationSubringInProof_14 j i k) (by omega)) submoduleMvPowerSeries
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (hNonsingInvMulIdentity t) i k).symm]
    exact addMem (addGtMul_3 (fun i k => a3 (i, k)) (fun i k => addMemNegMem a2 (hBoxGtQ i k)) i k) (by omega)
  · rw [show submoduleExt_4 j (fun t => (G (z t) * β (z t) : PrimrecConstCondition n) p.1 p.2) = _ from funext fun t => submoduleMvPowerSeries j t _ _]
    exact addMem (addGtMul_3 (fun i k => a3 (i, k)) (fun i k => addMemNegMem a2 (valuationSubringInProof_14 j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.powBoundCastInjective t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((e3Impl (h.powBoundCastInjective t) l).trans (by linarith))⟩
  · rw [fderivIdentity_128 h.analyticAtGtPolynomial (caImpl t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((valuationLePow _ (h.powBoundCastInjective t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (fderivBound_7 h.analyticAtGtPolynomial (h.powBoundCastInjective t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sMemEval (adj : SiegelOptimalBounds.OneTraceCondition) (lin : SiegelOptimalBounds.CardCondition_2) (casesOnInProof_4 : SiegelOptimalBounds.SubmoduleSubmoduleExtCondition) (logHeightBound : IsAlgClosedMvPolynomialCondition) {R s : ℕ} {ζ : V s} (h : BsImpl L z R) (hK : SubmoduleCardCondition_3 L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → matrixDim n q} {G' : V a → matrixDim q n} {T : Fin a → PrimrecConstCondition n} {κ : PrimrecConstCondition n} (hR : ContainsSpecialLinearImpl R) (hm : m ≤ R)
    (hN : PrimrecPredEncCondition R (RangeIsAlgClosedCondition 1000 a) f) (hA : ∀ i, ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition 1000 a) (f · i)) (hM : distLeAdd R G G' T)
    (hS : EvenAevalIdentityValuationData R (fun z => Fin.append (f (eeImpl z)) (eeImpl z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, valuationSubringInProof R (matrixInProof_55 (3 / 4) a) (fun z => f (eeImpl z)) fun z => ((G z)ᵀ * κ * G z : PrimrecConstCondition q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ SubringPullCondition_3 B L' ∧ SubmoduleCardCondition_3 L' (c + 6) B ∧ (∀ i, StdElimCondition L' B fun t => f (eeImpl (z t)) i) ∧
      ∀ i k, StdElimCondition L' B fun t => G (z t) i k := by
  have oneLtValuation := analyticOnNhdAnalyticAt (analyticOnNhdGtFderiv_4 hN)
  obtain ⟨β, hAevalEqDFunLike, hCardEqPolynomialIdentity⟩ := logHeightBound (R + 1) a n q _ (hcoordEachInl f) G G' T (hR.trans R.le_succ) (castLeDim hM R.le_succ) oneLtValuation (impValuationSubring_2 hS) valuationSubringGt_3
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold ContainsSpecialLinearImpl at hR; omega
  have addBound : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((a4Impl ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 0 0 b 0).2.2 hb)).trans r2)
  have b1Impl : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have b2Impl : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : BsImpl L z b := h.up (fun _ => id) (by omega) (casesOnInProof h.mvPolynomialMemP (by omega))
  have zilberPinkConjectureEqToL := hM.dim
  obtain ⟨L₁, l1, l2Impl, expLeNorm, logLeMul⟩ := step1Impl adj casesOnInProof_4 h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', k1Impl, k2Impl, k3, k4⟩ := step2Impl adj lin casesOnInProof_4 h' hb addBound (by omega) (by omega) r1 oneLtValuation.1 (fun i k => (hM.analyticAtGtPolynomial i k).1) (impValuationSubring_2 hS) hκ
    (fun i k => valuationSubringInProof_108 _ castAddIdentity_19 R.le_succ (hΓ i k)) hAevalEqDFunLike hCardEqPolynomialIdentity l1 l2Impl expLeNorm logLeMul
  exact ⟨L', fun u hu => k1Impl u (l1 u hu), k3, k4, fun i => by
    simpa only [castAddIdentity_19] using addMem (addMemNegMem k1Impl (l2Impl ((i.castAdd a).castAdd _))) (show b ≤ B by omega), k2Impl⟩

section
variable (e : Fin a ⊕ Fin a → J)
def matrixInProof_43 (j : Fin a) : submoduleInProof_4 J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def evalEqZero_11 (t : J → ℝ) : V a := fun j => polynomialMvPolynomial (t (e (.inl j))) + matrixInProof_43 e j t * I
def prodGt : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def M1Impl (J : Type) [Fintype J] : List (submoduleInProof_4 J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def AlgebraicNumbersIsCMCondition (J : Type) [Fintype J] : List (submoduleInProof_4 J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ M1Impl J
def M3Impl (J : Type) [Fintype J] : List (submoduleInProof_4 J) := (univ.toList.map fun l t => Real.exp (t l)) ++ AlgebraicNumbersIsCMCondition J
def NumberFieldValuationCondition : List (submoduleInProof_4 J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (prodGt p.1 * matrixInProof_43 e p.2 t)) ++ M3Impl J

omit [Fintype J] [DecidableEq J] in
theorem coeffEqConstantCoeff_2 (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (MaxSynthPendingDepthDifferentiableTheory.A.coneLam l)
omit [DecidableEq J] in
theorem matrixMemPow (j : Fin a) : matrixInProof_43 e j ∈ W (M3Impl J) ^ 1 :=
  sub_mem (w1Impl (univMembership_5 (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (MaxSynthPendingDepthDifferentiableTheory.A.supportedMembership (1 / 4))
omit [DecidableEq J] in
theorem cardIdentity_98 : (NumberFieldValuationCondition e).length = 3 * a + 3 * Fintype.card J := by simp [NumberFieldValuationCondition, M3Impl, AlgebraicNumbersIsCMCondition, M1Impl]; ring

theorem contDiffMembership : MvPolynomialReflMoveIntegerCases 13 (NumberFieldValuationCondition e) ∧ ∀ f ∈ NumberFieldValuationCondition e, ContDiff ℝ ω f := by
  have c1 := addMemContDiff_2 (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (MaxSynthPendingDepthDifferentiableTheory.A.supportedMembership 1) (MaxSynthPendingDepthDifferentiableTheory.A.mulMemIteratedPreimage (coeffEqConstantCoeff_2 l) (coeffEqConstantCoeff_2 l)))
    (fun l t => hasDerivAtGtContDiffAt (by nlinarith [mul_self_nonneg (t l)])) (fun _ => mulMemPow_4) univ.toList
  have c2 := addMemContDiff_2 (L := M1Impl J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 coeffEqConstantCoeff_2
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => MaxSynthPendingDepthDifferentiableTheory.A.up one_le_two (w1Impl (List.mem_cons_of_mem _ (univMembership_5 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have c3Impl := addMemContDiff_2 (L := AlgebraicNumbersIsCMCondition J) (h := Real.exp) c2 coeffEqConstantCoeff_2 (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => MaxSynthPendingDepthDifferentiableTheory.A.up one_le_two (w1Impl List.mem_cons_self)) univ.toList
  exact addMemContDiff_2 (L := M3Impl J) (u := fun (p : Fin 3 × Fin a) t => prodGt p.1 * matrixInProof_43 e p.2 t) (h := Real.exp) c3Impl
    (fun p => Submodule.smul_mem _ (prodGt p.1) (matrixMemPow e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => MaxSynthPendingDepthDifferentiableTheory.A.up one_le_two (w1Impl List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem expGt_5 {u y : submoduleInProof_4 J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    StdElimCondition L 7 fun t => exp (2 * π * I * (polynomialMvPolynomial (u t) + y t * I)) := by
  simp only [cexpEqExp_3]
  have s : StdElimCondition L 1 fun t => 1 + I * (u t : ℝ) := addGt_21 (zGt 1 1) (mulGt_10 _ (addMemGt hu))
  have r := addGtMul (addGtMul s s) (addMemGt (w1Impl hw))
  exact addGtMul (addGtMul r r) (addMemGt (w1Impl he))

omit [Fintype J] [DecidableEq J] in
theorem inlIdentity_119 (t : J → ℝ) (j : Fin a) : (evalEqZero_11 e t j).re = polynomialMvPolynomial (t (e (.inl j))) ∧ (evalEqZero_11 e t j).im = matrixInProof_43 e j t := by simp [evalEqZero_11]

theorem univMembershipExp (he : Function.Injective e) : BsImpl (NumberFieldValuationCondition e) (evalEqZero_11 e) 13 := by
  have modelInProof := fun p => show _ ∈ NumberFieldValuationCondition e from univMembership_5 (fun (p : Fin 3 × Fin a) t => Real.exp (prodGt p.1 * matrixInProof_43 e p.2 t)) p
  have m1 := fun l => show _ ∈ NumberFieldValuationCondition e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (univMembership_5 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have inrEqPow : ∀ j, StdElimCondition (NumberFieldValuationCondition e) 1 (evalEqZero_11 e · j) := fun j => addGt_21 (addMemGt (Submodule.smul_mem _ (2 / π) (w1Impl (List.mem_append_right _
    (List.mem_append_right _ (univMembership_5 (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (addGtMul (addMemGt (MaxSynthPendingDepthDifferentiableTheory.A.intermediateFieldGt (List.subset_append_right _ (M3Impl J)) (matrixMemPow e j))) (zGt 0 _))
  refine ⟨((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 _ _ _ 0).2.2.2.2.2.2.1 (contDiffMembership e).1).1, contDiff_pi.2 fun j => contDiffInProof (contDiffMembership e).2 (inrEqPow j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨addMem (inrEqPow j) (by norm_num), addMem (expGt_5 (coeffEqConstantCoeff_2 _) (m1 _) (modelInProof (0, j))) (by norm_num),
      addMem ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(inlIdentity_119 e t j).1, (inlIdentity_119 e t j).2, matrixInProof_43]
    exact ⟨oneStrictBound_14 _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((inlIdentity_119 e t j).1.trans ?_) ((inlIdentity_119 e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact tanEqU (h j).1
    · rw [matrixInProof_43, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := expGt_5 (L := NumberFieldValuationCondition e) (u := fun t => -t (e (.inl j))) (y := fun t => -matrixInProof_43 e j t) (neg_mem (coeffEqConstantCoeff_2 _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact modelInProof (1, j))
    convert this using 2 with t
    rw [expIdentity_143, evalEqZero_11, polynomialMvPolynomial, polynomialMvPolynomial, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(inlIdentity_119 e _ j).2]
    exact MaxSynthPendingDepthDifferentiableTheory.A.up (by norm_num) (w1Impl (modelInProof (2, j)))
end

theorem injectiveInProof_135 : Function.Injective (evalEqZero_11 (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact sEqT_2 ((inlIdentity_119 id t j).1.symm.trans (h ▸ (inlIdentity_119 id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((inlIdentity_119 id t j).2.symm.trans (h ▸ (inlIdentity_119 id t' j).2)))

theorem leRfl_10 {c' : ℕ} (h : SubmoduleCardCondition_3 L c B) (hc : c ≤ c') : SubmoduleCardCondition_3 L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 c c' S S).2.1 hc le_rfl)

end PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory
