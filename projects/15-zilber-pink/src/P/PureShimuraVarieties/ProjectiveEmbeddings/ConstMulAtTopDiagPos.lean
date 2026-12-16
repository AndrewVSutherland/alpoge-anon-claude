import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.DifferentiableMulVecLin
import P.SiegelSubdomainBounds.SubdomainZilberPink.MvPolynomialIffHyperfilter
import P.SiegelSubdomainBounds.SubdomainZilberPink.EigenvectorUnitaryPosSemidef
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.mvPolynomialInProof_2
open Matrix Complex Set Filter Topology SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open PureShimura.AutomorphicForms (adjoinEqA Bd)
open SubdomainZilberPink.submoduleInProof_10
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial)
open PureShimura.AutomorphicForms (cardEqT)
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {Γ : Subgroup (memPts D.n)} {k : ℕ}

def subringInProof_22 {n : ℕ} (S : Set (MatrixMvPolynomialCondition n ℝ)) (K : Type) [NormedField K] : Subring (MatrixMvPolynomialCondition n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (MatrixMvPolynomialCondition n ℝ)} {K a b a' : Type} [NormedField K]
theorem subringMembership_48 (z : K) : (fun _ => z) ∈ subringInProof_22 S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem sumIdentity_5 {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem prodDistinct {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def IdealInrInlCondition (S : Set (MatrixMvPolynomialCondition n ℝ)) (A : MatrixMvPolynomialCondition n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ subringInProof_22 S K
theorem IdealInrInlCondition.c (A : Matrix a b K) : IdealInrInlCondition S fun _ => A := fun _ _ => subringMembership_48 _
theorem IdealInrInlCondition.mul [Fintype b] {A : MatrixMvPolynomialCondition n ℝ → Matrix a b K} {B : MatrixMvPolynomialCondition n ℝ → Matrix b a' K} (h : IdealInrInlCondition S A) (h' : IdealInrInlCondition S B) :
    IdealInrInlCondition S fun y => A y * B y := fun i j => sumIdentity_5 fun l _ => mul_mem (h i l) (h' l j)
theorem IdealInrInlCondition.natDegreeNeEval {A B : MatrixMvPolynomialCondition n ℝ → Matrix a b K} (h : IdealInrInlCondition S A) (z : K) (h' : IdealInrInlCondition S B) : IdealInrInlCondition S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (subringMembership_48 z) (h' i j))
theorem IdealInrInlCondition.ad (L : LieLattice n) {v : MatrixMvPolynomialCondition n ℝ → MatrixMvPolynomialCondition n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : IdealInrInlCondition S fun y => ad L K (v y) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply]
  exact sumIdentity_5 fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (subringMembership_48 _)
end
theorem arithmeticGt_2 (h : D.OpensDifferentiableAtToMulData f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.OpensDifferentiableAtToMulData f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def differentiableAtGtTop (D : Dt) : Subring (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := {f | D.OpensDifferentiableAtToMulData f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def minpolyIdentity (D : Dt) : Subring (MatrixMvPolynomialCondition D.n ℝ → ℂ) := differentiableAtGtTop D ⊓ subringInProof_22 D.X ℂ
theorem minpolyIdentityMembership (z : ℂ) : (fun _ => z) ∈ minpolyIdentity D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, subringMembership_48 z⟩
theorem mvPolynomialMemMinpolyIdentity {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ minpolyIdentity D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ minpolyIdentity D := by
  simp only [MvPolynomial.eval_eq]
  exact sumIdentity_5 fun _ _ => mul_mem (minpolyIdentityMembership _) (prodDistinct fun i _ => pow_mem (h i) _)
theorem arithmeticActionIdentity {n : ℕ} (γ δ : memPts n) (y) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (idealIdentityIdentity_2 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticActionEqEval {n : ℕ} (y) : arithmeticAction (1 : memPts n) y = y := (congrArg (· *ᵥ y) idealIdentityEqOne).trans (one_mulVec y)
theorem arithmeticActionIdentity_2 {n : ℕ} (γ : memPts n) (y) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]
theorem subgroupEquiv_2 (lv : F.CanonicalHeightsImpl) {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem arithmeticActionMembership (lv : F.CanonicalHeightsImpl) {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) (u : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  (subgroupEquiv_2 lv h).2.le ⟨y, u, rfl⟩
theorem subMembershipMembership (lv : F.CanonicalHeightsImpl) {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : γ ∈ D.subMembership 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem inrBoundIdentity {n : ℕ} {Γ : Subgroup (memPts n)} {W : Set (MatrixMvPolynomialCondition n ℝ)} : fixedFieldMemIcc Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, arithmeticAction γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (arithmeticActionEqEval x).symm⟩⟩
theorem arithmeticActionMemMinpolyIdentity (ho : CastGtContinuousOnCondition) {γ : memPts D.n} (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (h : f ∈ minpolyIdentity D) : (fun y => f (arithmeticAction γ y)) ∈ minpolyIdentity D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, constantZeroImpl, hB⟩ := (idealIdentity ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖arithmeticAction γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem castGtDistinct (fr : SubringAddSubgroupCondition) {γ : memPts D.n} (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.castGt (adjoinEqA D γ) y‖ ^ 2 * cardEqT D (arithmeticAction γ y) = cardEqT D y ∧ ∀ g, D.castGt (g * adjoinEqA D γ) y = D.castGt g (arithmeticAction γ y) * D.castGt (adjoinEqA D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, j1Impl, -⟩ := h y u
  obtain ⟨-, -, -, g2, j2Impl, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, w1Impl, w2Impl⟩ := (k _ (ofRealIdentity_11 a f)).2
  replace w1Impl : idealIdentity ℂ γ * starIdentity_3 D B y = starIdentity_3 D B (arithmeticAction γ y) * w := w1Impl
  replace e : ∀ F : Matrix (Fin D.n) (Fin (complexDimension D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(j1Impl (adjoinEqA D γ)).symm.trans w2Impl]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← idealIdentityEqMul a, w1Impl, SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory.cardEqT, g2, mul_left_comm]), fun g => ?_⟩
  rw [← j1Impl, ← j2Impl, e, e, ← det_mul]
  exact congrArg det (show E * (g * idealIdentity ℂ γ * starIdentity_3 D B y) = E * (g * starIdentity_3 D B (arithmeticAction γ y)) * w by
    simp only [Matrix.mul_assoc, w1Impl])
theorem ackBound : CanonicalHeightsSubringCondition_2 := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => arithmeticActionMembership lv (le γ.2) u, fun y _ => arithmeticActionEqEval y, fun γ δ y u => ⟨arithmeticActionIdentity _ _ y,
    (congrArg (D.castGt · y) (idealIdentityIdentity_2 γ.1 δ.1)).trans ((castGtDistinct fr (subgroupEquiv_2 lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (castGtDistinct fr (subgroupEquiv_2 lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : IdealInrInlCondition D.X (ad D.L ℝ) := IdealInrInlCondition.ad D.L fun _ _ => le_rfl
  have t := (IdealInrInlCondition.c 1).natDegreeNeEval 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := sumIdentity_5 (s := Finset.univ) fun i _ => add_mem ((IdealInrInlCondition.c (-isKillingDistinct D.L ℝ)).mul t i i)
    (t.mul (IdealInrInlCondition.c (-(isKillingDistinct D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.summableGtExp y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.summableGtExp y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.summableGtExp y).PosDef := (mvPolynomialEqAeval u).2
    have e : (D.summableGtExp y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(isKillingDistinct D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (mvPolynomialEqAeval u).1
      rw [Dt.summableGtExp, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (detNeZero D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := summableGtPow (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have auImpl := subgroupEquiv_2 lv (le γ.2)
  have u' := arithmeticActionMembership lv (le γ.2) u
  have e : (idealIdentity ℝ γ.1)ᵀ * (D.summableGtExp (arithmeticAction γ.1 y) * idealIdentity ℝ γ.1) = D.summableGtExp y := by
    have := idealIdentityIdentity_3 (R := ℝ) auImpl y
    conv_rhs => rw [Dt.summableGtExp, ← idealIdentityIdentity_4 auImpl]
    simp only [Dt.summableGtExp, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (idealIdentity ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (arithmeticAction γ.1 y)))
  have p3Impl := r γ
  have primrecGtPair := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖arithmeticAction γ.1 y‖) ^ k)) fun p _ => by
      have c := sumBound_7 (Q := D.summableGtExp (arithmeticAction γ.1 y)) (mvPolynomialEqAeval u').2 (idealIdentity ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (idealIdentity ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at primrecGtPair
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem fMemMinpolyIdentity (nu : PrimrecPrimrecRelCondition_2) (h : D.OpensDifferentiableAtToMulData f) (b : Bd D k f) : f ∈ minpolyIdentity D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have b3Impl := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have b4Impl : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have pointSubmoduleLePow := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem valuationLePow_6 : Bd D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(cardEqT D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * cardEqT D y ^ k = (‖f y‖ * √(cardEqT D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ cardEqT D y from norm_nonneg _)]
  simp only [Bd, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem mulMembershipMulMemMem (z : ℂ) : (fun _ => z) ∈ coeffEqSign D Γ := ⟨0, (minpolyIdentityMembership z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem mulMembership_18 (h : f ∈ coeffEqSign D Γ) (h' : f' ∈ coeffEqSign D Γ) : f * f' ∈ coeffEqSign D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (differentiableAtGtTop D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ cardEqT D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem aevalElim (ch : BasisDifferentiableCondition) (hx : x ∈ D.X) {T : Set (MatrixMvPolynomialCondition D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ minpolyIdentity D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ minpolyIdentity D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (minpolyIdentity D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (minpolyIdentityMembership (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 continuousLinearMapInProof using this
  exact ⟨_, prodDistinct (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (continuousLinearMapInProof y u n)⟩
theorem algebIdentity (lv : F.CanonicalHeightsImpl) (ho : CastGtContinuousOnCondition) (nu : PrimrecPrimrecRelCondition_2) (le : Γ ≤ D.subMembership 1) (h : f ∈ minpolyIdentity D) : ∀ᶠ k in atTop, powerSeriesEqTeichmuller D Γ k f ∈ D.castGtDet ∧
    matrixInProof_18 D Γ k (powerSeriesEqTeichmuller D Γ k f) ∧ Bd D k (powerSeriesEqTeichmuller D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (arithmeticAction γ.1 y) / D.castGt (adjoinEqA D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.isBoundedAtImInftyGtModularForm h.2, K.summableGtExp h.2] with k k2Impl k3
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (arithmeticAction γ.1 y) / D.castGt (adjoinEqA D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, w1Impl, w2Impl⟩ := k3 R
    refine ⟨_, w1Impl.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have ofNatCond : 1 ≤ √(cardEqT D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ cardEqT D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (cardEqT D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) ofNatCond)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w2Impl γ y t r) (by positivity)
  exact ⟨fMemMinpolyIdentity nu ((ho D).2.2 Γ _ (fun γ => (differentiableAtGtTop D).mul_mem (arithmeticActionMemMinpolyIdentity ho (subgroupEquiv_2 lv (le γ.2)) h).1
    (arithmeticGt_2 ((differentiableAtGtTop D).pow_mem ((ho D).1 (adjoinEqA D γ.1)) k) fun y t => pow_ne_zero _ (K.valueNeZero_11 γ t))) m) (valuationLePow_6.2 k2Impl),
    fun γ v y t => K.castGtNeSec k ⟨γ, v⟩ t, valuationLePow_6.2 k2Impl, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem algebIdentityAevalElim : CanonicalHeightsSubMembership_5 := fun lv ch ho nu D Γ le => ⟨fun _ h => algebIdentity lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := aevalElim ch hp ((K.fin hp).image fun γ : Γ => arithmeticAction γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.mvPolynomialIffHyperfilter hp
  exact ⟨Q, q1Impl, e, e0, fun h u => ⟨(minpolyIdentity D).mul_mem u q1Impl, fun h0 => (l _ ((minpolyIdentity D).mul_mem u q1Impl).2 fun γ a b =>
    mul_eq_zero_of_right _ (q3Impl _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 q2Impl))⟩⟩⟩
theorem iffClosedForms : CanonicalHeightsSubMembership_2 := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : coeffEqSign D Γ ⊆ D.castGtDet := fun f ⟨_, a, _, b⟩ => fMemMinpolyIdentity nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, inrBoundIdentity.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      closedIffMvPolynomial.2 ⟨(closedIffMvPolynomial.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (algebIdentityAevalElim lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, prodEqMul⟩ := (((q f b1Impl).2 b2Impl).and ((tendsto_id.const_mul_atTop' d0).eventually
      (algebIdentity lv ho nu le (q f b1Impl).1))).exists
    exact ⟨_, ⟨_, prodEqMul.1.1, prodEqMul.2.1, prodEqMul.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (b3Impl _ (inrBoundIdentity.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ coeffEqSign D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => arithmeticAction γ.1 y).union ((K.fin ht).image fun γ : Γ => arithmeticAction γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(cardEqT D y) ≤ √(cardEqT D (arithmeticAction γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(cardEqT D t) ≤ √(cardEqT D (arithmeticAction γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, p3Impl⟩ := aevalElim ch hy F F'
    obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := aevalElim ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.mvPolynomialIffHyperfilter hy
    obtain ⟨e, c', e0, hValueNonneg_32, l'⟩ := K.mvPolynomialIffHyperfilter ht
    have n1 : ∀ γ : Γ, arithmeticAction γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q q1Impl.2 fun γ a => q3Impl _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => p3Impl _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => p3Impl _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q q1Impl.2 fun γ a _ => q3Impl _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ arithmeticActionIdentity_2 γ.1 y)).comp i'))
    rw [p3Impl t (.inr ⟨1, (congrArg (fun z => √(cardEqT D z)) (arithmeticActionEqEval t)).ge, arithmeticActionEqEval t⟩) (arithmeticActionEqEval t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, b1Impl, b2Impl, b3Impl, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero hValueNonneg_32 q2Impl)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((algebIdentity lv ho nu le p1).and (algebIdentity lv ho nu le q1Impl)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 b1Impl b2Impl b3Impl
    obtain ⟨A, a3⟩ := valuationLePow_6.1 a3
    obtain ⟨B, b3Impl⟩ := valuationLePow_6.1 b3Impl
    generalize d * (e * m) = k at *
    refine ⟨fun z => powerSeriesEqTeichmuller D Γ k Q t * powerSeriesEqTeichmuller D Γ k P z - powerSeriesEqTeichmuller D Γ k P t * powerSeriesEqTeichmuller D Γ k Q z, ⟨k, (differentiableAtGtTop D).sub_mem
      ((differentiableAtGtTop D).mul_mem (minpolyIdentityMembership _).1 a1.1) ((differentiableAtGtTop D).mul_mem (minpolyIdentityMembership _).1 b1Impl.1), fun γ v z w => by
        simp only [a2 γ v z w, b2Impl γ v z w]; ring, valuationLePow_6.2 ⟨‖powerSeriesEqTeichmuller D Γ k Q t‖ * A + ‖powerSeriesEqTeichmuller D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (b3Impl z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, mulMembershipMulMemMem 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, mulMembership_18 a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem matrixInProof_263 (h : matrixInProof_18 D Γ k f) (n : ℕ) : matrixInProof_18 D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem evalGt : CanonicalHeightsSubringCondition := fun lv psImpl D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := psImpl D (D.subMembership M) fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, inrBoundIdentity.2 fun γ u x v => e.ge ⟨arithmeticActionMembership lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => closedIffMvPolynomial.2 ⟨(closedIffMvPolynomial.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((primeInProof j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((primeInProof j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, f3Impl⟩ := (closedIffMvPolynomial.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (primeInProof j (f ^ k)).1 ⟨(minpolyIdentity D).pow_mem (s f1) k, matrixInProof_263 l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((closedIffMvPolynomial.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff mvPolynomialInProof.ne').2 (f3Impl y v))⟩

theorem vEqZero : CanonicalHeightsCondition_4 := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, analyticAtGtPolynomial, ⟨E, e⟩, h⟩ := fr D
  have zilberPinkConjectureEqToL : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura.complexDimension D.L D.y₀)) ℂ) (u : FlipCondition (PureShimura.complexDimension D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, IsForm D.L D.y₀ Γ k f → (fun y => f (starIdentity_3 D B y)) ∈ coeffEqSign D Γ ∧ ∀ y ∈ D.X, f (starIdentity_3 D B y) = 0 ↔
      ∀ F, IsFrame D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analyticAtGt_2 ξ).mul (SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.subringInProof_2.const _)).productSubmodules.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := arithmeticActionMembership lv (le v) u
      obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ((h _ u').2.2.2.2.2 _ (ofRealIdentity_11 (subgroupEquiv_2 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w finsuppStrictBound).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w2Impl.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w1Impl.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, finsuppStrictBound, w1Impl, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f w1Impl).trans ((mul_eq_zero_iff_right (pow_ne_zero k finsuppStrictBound)).1 ((a.wt _ _ (h y u).1 w finsuppStrictBound).trans z))
  have totalDegreeIffEval : ∀ f ∈ coeffEqSign D Γ, ∃ f' k, IsForm D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (starIdentity_3 D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IsFrame D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((analyticAtGtPolynomial F).2 (v y F b).2)).div ((analyticAtGtPolynomial F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (consSpace b u0)).1, (v y F b).1, zilberPinkConjectureEqToL, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, w1Impl, w2Impl⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (ofRealIdentity_11 (subgroupEquiv_2 lv (le t)) b)
      have a3 : d (idealIdentity ℂ γ * of F :) = D.castGt (adjoinEqA D γ) y * d F :=
        (congrArg d ((congrArg (idealIdentity ℂ γ * ·) w1Impl).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((zilberPinkConjectureEqToL _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w2Impl.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 finsuppStrictBound
      have g : ‖((of F)ᴴ * isKillingDistinct D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * AutomorphicForms.cardEqT D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (PureShimura.complexDimension D.L D.y₀)) ℂ => ‖(Gᴴ * isKillingDistinct D.L ℂ * G).det‖) w1Impl).trans
          ((SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory.cardEqT (starIdentity_3 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * isKillingDistinct D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, w2Impl, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (starIdentity_3 D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using totalDegreeIffEval
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end PureShimura.mvPolynomialInProof_2
