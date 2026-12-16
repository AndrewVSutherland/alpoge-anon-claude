import P.PureShimuraVarieties.GaloisActionOnPoints.AnalyticOnNhdAnalyticAt
import P.PureShimuraVarieties.GaloisActionOnPoints.Chart
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.Y
open Matrix Complex Filter Topology Metric
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 mulAssocMulNonsingInvCancelLeft mulEqLie)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulIdentity_232 mulEqArithmeticAction)
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℂ}

theorem coeffEqZero : D.co x x = 0 := by
  rw [Dt.co, show D.pm x *ᵥ comapIdentity x = 0 from N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero (N.AddEqOfEqSubTransposePowTheory.valueEqZero_5 _), mulVec_zero, smul_zero]
theorem oneIdentity_12 : D.e2 0 = 1 := by rw [Dt.e2, L.valueEqZero]; simp
theorem castGtEqDet (g : FlipCondition D.n ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : D.castGt g x = D.castGt (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [Dt.castGt, Dt.castGt, coeffEqZero, oneIdentity_12, mul_one, mul_assoc _ g]
theorem castGtMembership_2 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → FlipCondition D.n ℂ} (h : submonoidInProof_3 𝓡 A) (x : MatrixMvPolynomialCondition D.n ℝ) :
    (fun p => D.castGt (A p) x) ∈ 𝓡 := by
  have k := ((((submonoidInProof_3.const (D.natDegreeNeEval_2 D.y₀)).mul h).mul (submonoidInProof_3.const (D.e2 (D.co D.y₀ x)))).mul (submonoidInProof_3.const (D.natDegreeNeEval_2 D.y₀))).add
    (submonoidInProof_3.const (1 - D.natDegreeNeEval_2 D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [Dt.castGt, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def epsilonEpsilonSpec (x : MatrixMvPolynomialCondition D.n ℝ) (g : FlipCondition D.n ℂ) : MatrixMvPolynomialCondition D.n ℝ := Classical.epsilon (ComapIdentitySubmoduleCondition D g x)
theorem epsilonSpecOfReal (h : ∃ y, ComapIdentitySubmoduleCondition D g x y) : ComapIdentitySubmoduleCondition D g x (epsilonEpsilonSpec x g) := Classical.epsilon_spec h
theorem ofRealEqComapIdentity_3 (g : FlipCondition D.n ℝ) (w : MatrixMvPolynomialCondition D.n ℝ) : g.map ofReal *ᵥ comapIdentity w = comapIdentity (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem yIdentity_3 {g : FlipCondition D.n ℝ} (t : ComapIdentitySubmoduleCondition D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [ofRealEqComapIdentity_3, show comapIdentity y - comapIdentity (g *ᵥ x) = comapIdentity (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.ofRealIdentity_2 y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, mulIdentity_232 t.1, smul_mulVec, e, N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, ofRealEqComapIdentity_3] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [comapIdentity] using congrArg im (congrFun this i))
theorem castRingHomIdentity_2 (R : Type) [CommRing R] (v : MatrixMvPolynomialCondition D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem starRingEndEqPadicAlgCl (a : D.IsCompactIndLinearIndependentYData) (g : FlipCondition D.n ℂ) (c : Fin a.m → ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.castGt (g * D.e2 (a.subringExt (ζ • c))) x := by
  have k : ElimSubmonoidCondition (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (castGtMembership_2 ((submonoidInProof_3.const g).mul (ElimSubmonoidCondition.e2 (D := D) (k.prodIdentity_3 fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem analyticAtGt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (h : D.OpensDifferentiableAtToMulData f) {c : E → MatrixMvPolynomialCondition D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (differentiableAtGtFderiv h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (auImpl : SubfieldCountableCondition)
include auImpl
theorem trdegIdentity (hx : x ∈ D.X) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g x y) : epsilonEpsilonSpec x g = y :=
  (((auImpl D).2.2 x hx).2.2.2 g y a t).1 _ (epsilonSpecOfReal ⟨y, t⟩)
theorem mulIdentity_6 (hx : x ∈ D.X) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g x y) {g' y'} (a' : IsUnitCondition D g') :
    ComapIdentitySubmoduleCondition D g' y y' ↔ ComapIdentitySubmoduleCondition D (g' * g) x y' := (((auImpl D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem matrixEqExp (rangeLeStar : N.NumberFieldSubmoduleCondition) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → FlipCondition D.n ℂ} {p : E} (hx : x ∈ D.X)
    (analyticAtGtPolynomial : submonoidInProof_3 (subalgebraInProof_14 p) G) (ga : ∀ q, IsUnitCondition D (G q)) (t : ComapIdentitySubmoduleCondition D (G p) x y) : (∀ᶠ q in 𝓝 p, ComapIdentitySubmoduleCondition D (G q) x (epsilonEpsilonSpec x (G q))) ∧
      Tendsto (fun q => epsilonEpsilonSpec x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (epsilonEpsilonSpec x (G q))) p := by
  obtain ⟨Φ, analyticAtInProof_2, -, h⟩ := rangeLeStar D _ mvPolynomialEqSum y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := submonoidInProof_3.analyticAtGtPolynomial (A := fun q => (G q * (G p)⁻¹ : FlipCondition D.n ℂ)) (analyticAtGtPolynomial.mul (submonoidInProof_3.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, epsilonEpsilonSpec x (G q) ∈ O ∧ ComapIdentitySubmoduleCondition D (G q) x (epsilonEpsilonSpec x (G q)) ∧
      Φ (G q * (G p)⁻¹ : FlipCondition D.n ℂ) = D.co D.y₀ (epsilonEpsilonSpec x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := mulAssocMulNonsingInvCancelLeft (ga q) (mulEqLie (ga p) u)
    obtain ⟨y', b1Impl, b2Impl, b3Impl⟩ := hq a2
    rw [mulIdentity_6 auImpl hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at b2Impl
    rw [trdegIdentity auImpl hx (ga q) b2Impl]; exact ⟨b1Impl, b2Impl, b3Impl.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (analyticAtInProof_2.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.IsCompactIndLinearIndependentYData)
theorem subringExt_2 (z : Fin a.m → ℂ) : IsUnitCondition D (D.e2 (a.subringExt z)) := (auImpl D).1 _ (by
  simp only [Dt.IsCompactIndLinearIndependentYData.subringExt, L.sumIdentity_2, L.matrixMapSmulEq, castRingHomIdentity_2, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.mvPolynomialNeAeval _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem mulEqOne_11 {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.subringExt z) * D.e2 (a.subringExt z') = 1 := by
  rw [← (auImpl D).2.1, h, show a.subringExt 0 = 0 by simp [Dt.IsCompactIndLinearIndependentYData.subringExt], oneIdentity_12]
theorem gam (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.subMembership M, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ adjoinEqA D γ = D.e2 (a.subringExt fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → FlipCondition D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.subringExt fun j => 2 * M * n j) := fun n => by
    rw [show (a.subringExt fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.mul_sum, mul_assoc], Dt.e2, L.matrixMapSmulEq, castRingHomIdentity_2, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : FlipCondition D.n ℤ →+* FlipCondition D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact mulEqOne_11 auImpl a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : ComapIdentitySubmoduleCondition D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact yIdentity_3 t' ▸ t.1
  have ia : ArithmeticActionCondition_2 D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← castRingHomIdentity_2, ← castRingHomIdentity_2, e, (subringExt_2 auImpl a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.idealIdentityIdentity (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : BasisAevalIdentityCondition)
include cn
theorem castGtIdentity_2 {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.subringInProof_7 (a.subringExt z) x y) :
    cardEqT D y * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ 2 = ‖D.castGt (kroneckerMapEqTrace D x * D.e2 (a.subringExt (-star z + z))) x‖ := by
  have e : (D.e2 (a.subringExt z)).map star = D.e2 (a.subringExt (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.subringExt z)) = ad D.L ℂ (a.subringExt (star z)) := by
      ext i j; simp [ad, Dt.IsCompactIndLinearIndependentYData.subringExt, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [Dt.e2, Dt.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (subringExt_2 auImpl a z) x hx y t).2.2, e, inv_eq_right_inv (mulEqOne_11 auImpl a (add_neg_cancel _)), (auImpl D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.subringInProof_7 (a.subringExt z) x y) :
    cardEqT D x ≤ cardEqT D y * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := starRingEndEqPadicAlgCl a (kroneckerMapEqTrace D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, c3Impl, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨b1Impl, b2Impl, -⟩ := c1 _ (subringExt_2 auImpl a _) x hx y t
    rw [hp, b2Impl]
    refine mul_ne_zero (fun c => ?_) b1Impl
    by_cases e : x = y
    · subst e; exact (c3Impl x hx).1.ne' (by rw [cardEqT, c, norm_zero])
    · exact (mul_pos (c3Impl x hx).1 (c3Impl y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.subringExt 0 = 0 by simp [Dt.IsCompactIndLinearIndependentYData.subringExt], oneIdentity_12, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← castGtIdentity_2 auImpl a cn hx t] at this
omit auImpl in
theorem castGtNonneg : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.castGt (D.e2 (a.subringExt z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, c3Impl, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c3Impl _ mvPolynomialEqSum).2.2.2.2
  have k : ElimSubmonoidCondition (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, constantZeroImpl, hB⟩ := castGtMembership_2 ((ElimSubmonoidCondition.e2 (D := D) (k.prodIdentity_3 fun j i => (a.N j i : ℂ))).mul
    (ElimSubmonoidCondition.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (c3Impl _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, constantZeroImpl, fun z x hx => by rw [castGtEqDet]; exact hB (z, ⟨x, hx⟩)⟩
theorem matrixEqFinitePlace {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : f ∈ D.castGtDet) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x y → ‖f y / D.castGt (D.e2 (a.subringExt z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, c3Impl, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c3Impl _ mvPolynomialEqSum).2.2.2.2
  obtain ⟨B, b, constantZeroImpl, hB⟩ := castGtNonneg a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have powerSeries : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low auImpl a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, x2Impl, -, powBoundInProof_2, -⟩ := c3Impl x hx
  obtain ⟨y1Impl, y2, hRLeY, -⟩ := c3Impl y t.1
  have h3 : 1 ≤ T * cardEqT D x := powBoundInProof_2.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have j0Impl := norm_nonneg (D.castGt (D.e2 (a.subringExt z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.castGt (D.e2 (a.subringExt z)) x‖ = j at h1 h2 j0Impl
  have h4 : 1 ≤ T * (cardEqT D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 powerSeries)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right powerSeries x2Impl)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) powerSeries
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg powerSeries (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have h6Impl : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left hRLeY (mul_nonneg powerSeries (sq_nonneg j))
    have s3Impl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j0Impl h2 2) (mul_nonneg powerSeries C0)
    rw [mul_pow, ← pow_mul] at s3Impl
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) h6Impl e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end PureShimura.AutomorphicForms.Y
