import P.PureShimuraBounds.PolydiscPointCounting.ProductSubmodules

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.RefFderivCompTheory
open MvPolynomial Matrix PureShimuraBounds.ValInvImpTheory Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

theorem logDetEqMax {ι : Type} {x : ℝ} (h : x ≠ 0) (t : Finset ι) (f : ι → ℤ) : ∏ i ∈ t, x ^ f i = x ^ ∑ i ∈ t, f i := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t n ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem dNotMemAdjoin (γ : Fin a → ℤ) (M : Matrix (Fin a) (Fin a) ℕ) {z : V a} (h : z ∈ RangeIsAlgClosedCondition ρ a) :
    ∏ j, ‖mono M z j‖ ^ γ j = ∏ i, ‖z i‖ ^ (γ ᵥ* M.map (Nat.cast : ℕ → ℤ)) i := by
  simp only [mono, norm_prod, norm_pow, ← Finset.prod_zpow]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_congr rfl fun j _ => by rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]; rfl).trans
    (logDetEqMax (norm_ne_zero_iff.2 (h i).1) _ fun j => γ j * M.map (Nat.cast : ℕ → ℤ) j i)
theorem isPullbackSpec {δ : Fin a → ℤ} {N : ℕ} (p : 0 ≤ δ) (l : ∀ i, |δ i| ≤ N) {z : V a} (h : z ∈ RangeIsAlgClosedCondition 2 a) : ∏ i, ‖z i‖ ^ δ i ≤ ((2 ^ N) ^ a : ℕ) :=
  (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ) ^ N) (fun _ _ => by positivity) fun i _ => (zpow_le_zpow_left₀ (p i) (norm_nonneg _) (h i).2.le).trans
    ((zpow_le_zpow_right₀ one_le_two ((le_abs_self _).trans (l i))).trans_eq (_root_.zpow_natCast _ _))).trans_eq (by simp)
theorem aevalEquivEqMinpoly {M : Matrix (Fin a) (Fin a) ℕ} {b : ℕ} (l : ∀ i j, M i j ≤ b) (e : b * a ≤ R) (p : (1 : ℝ) ≤ R) :
    MapsTo (mono M) (RangeIsAlgClosedCondition (1 + 1 / R) a) (RangeIsAlgClosedCondition 800 a) := fun z h j => ⟨Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h i).1, by
  have o : (1 : ℝ) ≤ 1 + 1 / R := le_add_of_nonneg_right (by positivity)
  calc ‖mono M z j‖ ≤ ∏ _i : Fin a, (1 + 1 / R : ℝ) ^ b := (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (h i).2.le _).trans (pow_le_pow_right₀ o (l j i))))
    _ ≤ (1 + 1 / R : ℝ) ^ R := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]; exact pow_le_pow_right₀ o e
    _ ≤ Real.exp (1 / R) ^ R := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / R : ℝ)]) _
    _ < 800 := by rw [← Real.exp_nat_mul, mul_one_div_cancel (by linarith)]; linarith [Real.exp_one_lt_three]⟩
theorem centerInvariant {T D : V a → ℂ} {U : Set (V a)} {B : ℝ} {u z : V a} (t : AnalyticOnNhd ℂ T U) (d : AnalyticOnNhd ℂ D U) (t0 : ∀ x ∈ U, T x ≠ 0)
    (d0 : ∀ x ∈ U, D x ≠ 0) (b : (∀ x ∈ U, ‖D x / T x‖ ≤ B) ∨ ∀ x ∈ U, ‖T x / D x‖ ≤ B) (hu : u ∈ U) (hz : z ∈ U)
    (o : ∀ q : V a → ℂ, AnalyticOnNhd ℂ q U → (∀ x ∈ U, ‖q x‖ ≤ B) → ‖q u - q z‖ < 1 / 2) (n : ‖T z‖ ≤ ‖T z - D z‖) : T u ≠ D u := fun e => by
  rcases b with b | b
  · have := o _ (fun x hx => (d x hx).fun_div (t x hx) (t0 x hx)) b
    have p := norm_pos_iff.2 (t0 z hz)
    rw [e, div_self (d0 u hu), one_sub_div (t0 z hz), norm_div, div_lt_iff₀ p] at this
    linarith
  · have := o _ (fun x hx => (t x hx).fun_div (d x hx) (d0 x hx)) b
    have p := norm_sub_le (T z) (T z - D z)
    rw [e, div_self (d0 u hu), one_sub_div (d0 z hz), norm_div, div_lt_iff₀ (norm_pos_iff.2 (d0 z hz)), norm_sub_rev] at this
    rw [sub_sub_cancel] at p
    linarith
theorem matrixIdentity_10 {γ : Fin a → ℤ} {M : Matrix (Fin a) (Fin a) ℕ} {x y : ℕ} (g : ∀ j, |γ j| ≤ x) (m : ∀ i j, M i j ≤ y) (j : Fin a) :
    |(γ ᵥ* M.map (Nat.cast : ℕ → ℤ)) j| ≤ (a * (x * y) : ℕ) := (Finset.abs_sum_le_sum_abs (fun t => γ t * (M t j : ℤ)) Finset.univ).trans
  ((Finset.sum_le_card_nsmul _ _ ((x : ℤ) * y) fun t _ => (abs_mul _ _).trans_le (mul_le_mul (g t)
    ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (m t j))) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp))
theorem integralBound {κ : Type} {𝒜 : ℤˣ × Fin k → Finset κ} {x : ℕ} (c : ∀ o, (𝒜 o).card ≤ x) : Fintype.card (Σ o, 𝒜 o) ≤ 2 * k * x := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_card_nsmul _ _ _ fun o _ => (Fintype.card_coe _).trans_le (c o)).trans_eq (by simp)
theorem valuationIdentity_15 (e : ℤˣ) {x : ℕ} (h : 65536 ≤ x) : |-(e : ℤ)| ≤ x := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp only [Units.val_neg, Units.val_one, abs_neg, abs_one] <;> omega
theorem tendstoGtCoeff (x : V (a + 1)) : AnalyticAt ℂ (Fin.tail : V (a + 1) → V a) x := productSubmodules.2 fun i => degreeOfEqMinpoly i.succ x
theorem distBound_5 {f : V (a + 1) → ℂ} {x : V (a + 1)} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => (Fin.cons (f y) (Fin.tail y) : V (a + 1))) x := productSubmodules.2 (Fin.cases h fun i => degreeOfEqMinpoly i.succ x)
theorem mvPolynomialEqDet (e : ℤˣ) (w : ℂ) : (w ^ (e : ℤ)) ^ (e : ℤ) = w := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
def polynomialMvPolynomial (f : V a → V k) (i : Fin k) (e : ℤˣ) (y : V (a + 1)) : V (a + 1) := Fin.cons (f (Fin.tail y) i + y 0 ^ (e : ℤ)) (Fin.tail y)
namespace H
variable (h : H ζ F R) {f : V a → V k} (p : Lst ζ (F^[4] R) 1000 f)
include h p
theorem hasDerivAtGtAeval : a + 1 ≤ F^[5] R := h.mulEqDiagonal (ad (j := 0) (h.factorialBound 4) p.1 (coeffEqSupport (h.factorialBound 4) (by decide)))
theorem continuousMatrix (i : Fin k) (e : ℤˣ) : MatrixDimDimData ζ (F^[22] R) 1000 (polynomialMvPolynomial f i e) := by
  have n : ∀ y : V (a + 1), Fin.tail y ∈ RangeIsAlgClosedCondition 1000 a → AnalyticAt ℂ (fun y : V (a + 1) => f (Fin.tail y) i) y := fun y t =>
    (productSubmodules.1 (h.analyticAtGtPolynomial p _ t) i).comp (tendstoGtCoeff y)
  have n1 : AnalyticOnNhd ℂ (polynomialMvPolynomial f i e) (RangeIsAlgClosedCondition 1000 (a + 1)) := fun y t => distBound_5 ((n y fun j => t j.succ).add ((degreeOfEqMinpoly 0 y).zpow (t 0).1))
  have l1 := ((h.on h.ord 5 _ (h.hasDerivAtGtAeval p)).1 1 1000 (fun i j => le_trans (by rw [one_apply]; split_ifs <;> decide) (h.factorialBound 5)) (by simp)).1
  rw [show mono (1 : Matrix (Fin (a + 1)) _ ℕ) = id from funext₂ fun w j => by simp [mono, one_apply]] at l1
  have l2Impl := h.rtImpl l1 (h.le p.1) Fin.tail (fun i => X none - X (some i.succ)) (fun y _ => tendstoGtCoeff y) (fun _ => castLeMvPolynomial (totalDegreeSubCoeffSub (inlEqPow _) (inlEqPow _)) (by decide))
    fun x _ i => by simp [ringHomBound, Fin.tail]
  have expLeNorm := (h.on h.cmp 10 _ _ _ _ (h.valGt p)).2.2.1 _ _ _ l2Impl fun y t j => t j.succ
  have logLeMul := (h.on h.cmp 14 _ _ _ _ (h.valGt l1)).2.2.2.1 _ _ expLeNorm
  refine ⟨h.rtImpl logLeMul (h.le (h.hasDerivAtGtAeval p)) _ (Fin.cons (if e = 1 then X none - X (some (Fin.natAdd _ i)) - X (some (Fin.castAdd _ 0)) else
    (X none - X (some (Fin.natAdd _ i))) * X (some (Fin.castAdd _ 0)) - 1) fun j => X none - X (some (Fin.castAdd _ j.succ))) n1
    (Fin.cases ?a fun _ => castLeMvPolynomial (totalDegreeSubCoeffSub (inlEqPow _) (inlEqPow _)) (by decide)) fun x t => Fin.cases ?b fun j => by simp [ringHomBound, polynomialMvPolynomial, Fin.tail], fun x t => ?c⟩
  case a =>
    rw [Fin.cons_zero]
    split_ifs
    exacts [castLeMvPolynomial (totalDegreeSubCoeffSub (totalDegreeSubCoeffSub (inlEqPow _) (inlEqPow _)) (inlEqPow _)) (by decide), castLeMvPolynomial (totalDegreeSubCoeffSub (inrTotalDegreeMul (totalDegreeSubCoeffSub (inlEqPow _) (inlEqPow _)) _) mvPolynomialInProof_505) (by decide)]
  case b =>
    rcases Int.units_eq_one_or e with rfl | rfl
    · simp only [ringHomBound, polynomialMvPolynomial, Fin.cons_zero, if_true, map_sub, aeval_X, Option.elim, Fin.append_left, Fin.append_right]
      simp
    · simp only [ringHomBound, polynomialMvPolynomial, Fin.cons_zero, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), map_sub, map_mul, map_one, aeval_X, Option.elim,
        Fin.append_left, Fin.append_right]
      simp [(t 0).1]
  case c =>
    have n2Impl := distBound_5 (((degreeOfEqMinpoly 0 (polynomialMvPolynomial f i e x)).sub (n (polynomialMvPolynomial f i e x) fun j => t j.succ)).zpow (n := e) (by simpa [polynomialMvPolynomial] using zpow_ne_zero _ (t 0).1))
    have := fderiv_comp x n2Impl.differentiableAt (n1 x t).differentiableAt
    rw [show (_ ∘ polynomialMvPolynomial f i e) = id from funext fun y => by simp [polynomialMvPolynomial, mvPolynomialEqDet], fderiv_id] at this
    exact fun u v e => (DFunLike.congr_fun this u).trans ((congrArg _ e).trans (DFunLike.congr_fun this v).symm)
theorem gen (q : ∀ x ∈ RangeIsAlgClosedCondition 1000 a, Function.Injective (f x)) (T : Set (Fin k)) : MvPolynomialSubmoduleSubgroupData ζ (F^[30] R)
    {y : V (a + 1) | Fin.tail y ∈ subalgebraInProof a ∧ ∃ i, y 0 ≠ f (Fin.tail y) i ∧ ∀ l ∈ T, ‖y 0 - f (Fin.tail y) i‖ ≤ ‖y 0 - f (Fin.tail y) l‖}
    fun a' ψ => ∀ w ∈ RangeIsAlgClosedCondition 1000 a', Fin.tail (ψ w) ∈ RangeIsAlgClosedCondition 1000 a ∧ ∀ l ∈ T, ψ w 0 ≠ f (Fin.tail (ψ w)) l := by
  have n : ∀ i l, AnalyticOnNhd ℂ (fun x => f x l - f x i) (RangeIsAlgClosedCondition 1000 a) := fun i l x t => (productSubmodules.1 (h.analyticAtGtPolynomial p _ t) l).sub (productSubmodules.1 (h.analyticAtGtPolynomial p _ t) i)
  have z : ∀ i l, l ≠ i → ∀ x ∈ RangeIsAlgClosedCondition 1000 a, f x l - f x i ≠ 0 := fun i l e x t => sub_ne_zero.2 ((q x t).ne e)
  have : ∀ i l, ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ F^[11] R) ∧ (l ≠ i → ∀ x ∈ RangeIsAlgClosedCondition 800 a,
      ‖f x l - f x i‖ ≤ F^[11] R * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ F^[11] R * ‖f x l - f x i‖) := fun i l => by
    by_cases e : l = i
    · exact ⟨0, fun _ => abs_zero.trans_le (Nat.cast_nonneg _), fun t => (t e).elim⟩
    · exact (h.on h.unit 8 a (h.le p.1) _ (n i l) (elimMono (h.rtImpl p p.2.1 (fun x l => f x l - f x i) (fun l => X none - (X (some l) - X (some i)))
        (fun x t => productSubmodules.2 fun l => n i l x t) (fun _ => castLeMvPolynomial (totalDegreeSubCoeffSub (inlEqPow _) (totalDegreeSubCoeffSub (inlEqPow _) (inlEqPow _))) (by decide)) fun x _ l => by simp [ringHomBound]) l)
        (z i l e)).imp fun _ t => ⟨t.1, fun _ => t.2⟩
  choose α hOneBound_38 hOutIdentity_2 using this
  have gcdInProof_2 : ∀ (e : ℤˣ) i l j, |(Fin.cons (-e) (α i l) : Fin (a + 1) → ℤ) j| ≤ F^[11] R := fun e i l => Fin.cases (valuationIdentity_15 e (h.factorialBound 11)) (hOneBound_38 i l)
  choose 𝒜 c1 c2 c3Impl using fun o : ℤˣ × Fin k => (h.on h.ord 11 _ (h.le (h.hasDerivAtGtAeval p))).2
    (Finset.univ.image fun l => (Fin.cons (-o.1) (α o.2 l) : Fin (a + 1) → ℤ)) (Finset.card_image_le.trans ((Finset.card_fin k).trans_le (h.le p.2.1)))
    fun γ t => by obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 t; exact gcdInProof_2 _ _ l
  have b := h.factorialBound 12
  have a2 : a + 1 ≤ F^[12] R := h.le (h.hasDerivAtGtAeval p)
  have a3 : F^[11] R ≤ F^[12] R := h.le le_rfl
  have m : ∀ o, ∀ M ∈ 𝒜 o, MapsTo (mono M) (RangeIsAlgClosedCondition (1 + 1 / F^[13] R) (a + 1)) (RangeIsAlgClosedCondition 800 (a + 1)) := fun o M t =>
    aevalEquivEqMinpoly (c2 o M t).1 (h.mulEqDiagonal (evalGtIdentity (j := 0) b le_rfl a2)) (h.aIdentity 13)
  have countableMvPolynomial : ∀ o, ∀ M ∈ 𝒜 o, MatrixDimDimData ζ (F^[13] R) (1 + 1 / F^[13] R) (mono M) := fun o M t => (h.on h.ord 12 _ a2).1 M _ (c2 o M t).1 (c2 o M t).2.1
  have t8 : ∀ a, RangeIsAlgClosedCondition 800 a ⊆ RangeIsAlgClosedCondition 1000 a := fun _ => transLePolySubset (by norm_num)
  refine h.accCard (j := 26) (ι := Σ o, 𝒜 o) (h.mulEqDiagonal (le_trans (integralBound c1) (evalGtIdentity b (evalGtIdentity (j := 0) b (coeffEqSupport b (a := 2) (by decide)) (h.le p.2.1)) (powIdentity_2 le_rfl))))
    (fun _ => a + 1) (fun o => polynomialMvPolynomial f o.1.2 o.1.1 ∘ mono o.2.1) (fun o => h.comapIdentity (h.continuousMatrix p _ _) (h.isAlgClosedIsLocalRing (countableMvPolynomial _ _ o.2.2)) ((m _ _ o.2.2).mono_right (t8 _)))
    _ (fun _ => h.comapIffValuation_2 (h.normStrictBound (j := 13) (h.le a2)) subset_rfl fun _ _ t => t) fun y ⟨y1Impl, i, y2, hRLeY⟩ => ?b
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, ‖(y 0 - f (Fin.tail y) i) ^ (e : ℤ)‖ ≤ 1 := (le_total ‖y 0 - f (Fin.tail y) i‖ 1).elim
    (fun t => ⟨1, by simpa using t⟩) fun t => ⟨-1, by simpa using inv_le_one_of_one_le₀ t⟩
  obtain ⟨M, hM, w, hw, e1⟩ := c3Impl (e, i) (Fin.cons ((y 0 - f (Fin.tail y) i) ^ (e : ℤ)) (Fin.tail y))
    (Fin.cases ⟨zpow_ne_zero _ (sub_ne_zero.2 y2), he⟩ y1Impl)
  have m1 := m _ _ hM
  have prodEqMul : ∀ u ∈ RangeIsAlgClosedCondition (1 + 1 / F^[13] R) (a + 1), Fin.tail (mono M u) ∈ RangeIsAlgClosedCondition 800 a := fun u t j => m1 t j.succ
  refine ⟨⟨(e, i), M, hM⟩, w, hw, by simp [polynomialMvPolynomial, e1, mvPolynomialEqDet], fun c ψ s o x hx e2 u hu => ⟨t8 _ (prodEqMul _ (s hu)), fun l hl e3Impl => ?_⟩⟩
  replace e3Impl : mono M (ψ u) 0 ^ (e : ℤ) = f (Fin.tail (mono M (ψ u))) l - f (Fin.tail (mono M (ψ u))) i := eq_sub_of_add_eq' e3Impl
  have t0 : ∀ u ∈ RangeIsAlgClosedCondition (1 + 1 / F^[13] R) (a + 1), mono M u 0 ^ (e : ℤ) ≠ 0 := fun u t => zpow_ne_zero _ (m1 t 0).1
  have li : l ≠ i := fun t => t0 _ (s hu) (by rw [e3Impl, t, sub_self])
  have elimInProof_8 := h.analyticAtGtPolynomial (countableMvPolynomial _ _ hM).1
  refine centerInvariant (T := fun u => mono M u 0 ^ (e : ℤ)) (D := fun u => f (Fin.tail (mono M u)) l - f (Fin.tail (mono M u)) i)
    (fun v t => (productSubmodules.1 (elimInProof_8 v t) 0).zpow (m1 t 0).1) ((n i l).comp (fun v t => (tendstoGtCoeff _).comp (elimInProof_8 v t)) fun v t => t8 _ (prodEqMul v t)) t0
    (fun v t => z i l li _ (t8 _ (prodEqMul v t))) ?_ (s hu) (s (polyInProof_5 hx)) (o u hu x (polyInProof_5 hx)) (by simpa [e2, e1, mvPolynomialEqDet] using hRLeY l hl) e3Impl
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (Fin.cons (-e) (α i l) : Fin (a + 1) → ℤ) ᵥ* M.map (Nat.cast : ℕ → ℤ) := ⟨_, rfl⟩
  obtain ⟨N, d1, d2⟩ : ∃ N : ℕ, (∀ j, |δ j| ≤ N) ∧ F^[11] R * (2 ^ N) ^ (a + 1) ≤ F^[13] R := ⟨_, hδ ▸ matrixIdentity_10 (gcdInProof_2 e i l) (c2 _ _ hM).1,
    h.mulEqDiagonal (evalGtIdentity b (powIdentity_2 a3) (finrankEqSubmodule b (finrankEqSubmodule b (coeffEqSupport b (by decide)) (evalGtIdentity b (powIdentity_2 a2) (evalGtIdentity (j := 0) b a3 le_rfl))) (powIdentity_2 a2)))⟩
  replace d2 := (Nat.cast_le (α := ℝ)).2 d2
  rw [Nat.cast_mul] at d2
  have d3 : ∀ v ∈ RangeIsAlgClosedCondition (1 + 1 / F^[13] R) (a + 1), ‖mono M v 0 ^ (e : ℤ)‖⁻¹ * ∏ j, ‖Fin.tail (mono M v) j‖ ^ α i l j = ∏ j, ‖v j‖ ^ δ j :=
    fun v t => by rw [hδ, ← dNotMemAdjoin _ M t, Fin.prod_univ_succ, Fin.cons_zero, norm_zpow, ← _root_.zpow_neg]; rfl
  refine ((c2 _ _ hM).2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).imp (fun g v t => le_trans ?c d2) fun g v t => le_trans ?d d2
  case c =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (isPullbackSpec (hδ ▸ g) d1 (transLePolySubset (h.starIdentity 13) t)) (Nat.cast_nonneg _))
    rw [← d3 v t, norm_div, div_eq_inv_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hOutIdentity_2 i l li _ (prodEqMul v t)).1 (by positivity)
  case d =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (isPullbackSpec (δ := -δ) (neg_nonneg.2 (hδ ▸ g)) (fun j => (abs_neg _).trans_le (d1 j))
      (transLePolySubset (h.starIdentity 13) t)) (Nat.cast_nonneg _))
    have p1 : 0 < ∏ j, ‖Fin.tail (mono M v) j‖ ^ α i l j := Finset.prod_pos fun j _ => zpow_pos (norm_pos_iff.2 (prodEqMul v t j).1) _
    simp only [Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib]
    rw [← d3 v t, norm_div, mul_inv, inv_inv, mul_left_comm, div_eq_mul_inv, ← div_eq_mul_inv (_ : ℝ) (∏ _, _), inv_eq_one_div]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (norm_pos_iff.2 (z i l li _ (t8 _ (prodEqMul v t)))) p1).2
      ((one_mul _).trans_le (hOutIdentity_2 i l li _ (prodEqMul v t)).2)) (norm_nonneg _)
end H

theorem cmpUnit (cmp : IntermediateFieldGeneralType) (unit : SubringAnalyticOnNhdCondition) (evalBoundInProof : AnalyticOnNhdSubringCondition) (ref : SubringSubalgebraCondition_5) (ord : BasisIntermediateFieldCondition) : IdealMvPolynomialCondition_3 := fun s ζ F R L B a k f p q => by
  have h : H ζ F R := ⟨cmp, unit, evalBoundInProof, ref, ord, L, B⟩
  cases k with
  | zero =>
    refine h.comapIffValuation_2 (h.gen (f := fun _ => ![0, 1]) (h.rtImpl (j := 0) p (le_trans (by decide) B) _ ![X none, X none - 1] analyticOnNhd_const
      (Fin.forall_fin_two.2 ⟨castLeMvPolynomial (inlEqPow _) (by decide), castLeMvPolynomial (totalDegreeSubCoeffSub (inlEqPow _) mvPolynomialInProof_505) (by decide)⟩) fun x _ => Fin.forall_fin_two.2 ⟨by simp [ringHomBound], by simp [ringHomBound]⟩)
      (fun _ _ i j => by fin_cases i <;> fin_cases j <;> simp) ∅) (fun y t => ⟨t.1, ?_⟩) fun _ _ t w hw => ⟨(t w hw).1, fun ⟨i, _⟩ => i.elim0⟩
    by_cases e : y 0 = 0
    · exact ⟨1, by simp [e], fun _ t => t.elim⟩
    · exact ⟨0, e, fun _ t => t.elim⟩
  | succ k =>
    refine h.comapIffValuation_2 (h.gen (h.valGt (j := 0) p) q univ) (fun y t => ⟨t.1, ?_⟩) fun _ _ t w hw => ⟨(t w hw).1, fun ⟨i, e⟩ => (t w hw).2 i trivial e.symm⟩
    obtain ⟨i, e⟩ := Finite.exists_min fun i => ‖y 0 - f (Fin.tail y) i‖
    exact ⟨i, fun z => t.2 ⟨i, z.symm⟩, fun l _ => e l⟩

end PureShimuraBounds.PolydiscPointCounting.RefFderivCompTheory
