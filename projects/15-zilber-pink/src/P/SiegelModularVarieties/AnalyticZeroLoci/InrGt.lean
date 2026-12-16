import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.SummableSubMembershipCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap
import P.SiegelModularVarieties.AnalyticZeroLoci.FreeAlgebraLePow

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.valuationSubringInProof
open PureShimura PureShimura.Z PureShimura.Z.valuationSubringInProof Matrix Complex MvPolynomial Filter Topology Metric PureShimura.Dt PureShimura.H PureShimura.Z.subringInProof
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition)
variable {s : ℕ} {w : CsImpl s} {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → FlipCondition D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : ColDetAbsoluteValueColData s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : MatrixMvPolynomialCondition D.n ℝ} {W : Set (MatrixMvPolynomialCondition D.n ℝ)}
lemma cardFactorial (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : BasisAevalIdentityCondition) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : CsImpl s → Fin s → CsImpl s) (h : CsImpl s → ℂ) (f : ColDetAbsoluteValueColData s i → CsImpl s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → pderivDivisibility A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (ColDetAbsoluteValueColData s i) * pderivDivisibility (hasFDerivAtIdentity s) f p)
    (tb : ∀ y ∈ W, ∃ t, StarCastGtCondition D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, FrameValuationCondition A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖pderivDivisibility A (mvPolynomialIffEval c g P σ z) w‖ ^ 2 ≤ C * cardEqT D y * x ^ e)
    (hj : ∀ t, StarCastGtCondition D t → ∃ (α : FlipCondition D.n ℚ) (i₀ : κ), SubalgebraEndFilterRelData D q α ∧ (∀ j, ‖totalDegreeEqAeval θ i₀ (valuationStrictBound D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : CsImpl s → Fin s → CsImpl s) (v : CsImpl s → CsImpl c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, FrameValuationCondition A i (fun w' => totalDegreeEqAeval θ i₀ (valuationStrictBound D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, FrameValuationCondition A i (fun w' => v w' j - c.cd p j) w x') ∧
          castSubsemiringDep D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    existsSingle_2 θ i c₁ W (hcoordEachInl θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * polynomialMvPolynomial_6 θ 𝒯 k (1 + 2 * T.card) y * cardEqT D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, grImpl, -⟩ := (cn D).2.2.2.2
  have mulCommLinearMap := submonoidCondition.mulCommLinearMap
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x monotoneIterateOfIdLeAckLe x1 finValuation j => ?_⟩
  obtain ⟨x', analyticAtToAffine, hAnalyticAt_8, valuationLePow⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x monotoneIterateOfIdLeAckLe ((mulCommLinearMap D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (finValuation j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (bijSubMembershipMem h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w monotoneIterateOfIdLeAckLe analyticAt_const (analyticAtInProof_20 (g := g) (P := P) (σ := σ) minpolyIdentity cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (bijSubMembershipMem h))) T.card
  have := instConjActToConjAct (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * totalDegreeEqAeval θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [totalDegreeEqAeval, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq idealMvPolynomial_2.mvPolynomialEqEval_5.symm))
    (grImpl _ (bijSubMembershipMem h)).1.le (grImpl _ (bijSubMembershipMem h)).2.1 idealMvPolynomial_2.mvPolynomialNonneg (zero_le_one.trans x1) (zero_le_one.trans analyticAtToAffine)
    (tb z w A x' a monotoneIterateOfIdLeAckLe (c.bij.1 _ h).2.symm v analyticAtToAffine hAnalyticAt_8) valuationLePow
  refine (Eq.trans_le ?_ this).trans_eq (by unfold polynomialMvPolynomial_6; change _ * (castSubsemiringDep D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show pderivDivisibility A (mvPolynomialIffEval c g P σ z) w = _ from e1, hcoordEachInl, mul_pow, ← pow_mul]
  congr 1; ring

lemma existsSingleGtPow {F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : MatrixMvPolynomialCondition D.n ℝ → ℝ} (K : existsSingle_2 θ i c₁ W F q m e Ψ) {ν : MatrixMvPolynomialCondition D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    existsSingle_2 θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, valuationLePow⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x monotoneIterateOfIdLeAckLe x1 finValuation l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (bijSubMembershipMem o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [totalDegreeEqAeval, n, div_zero, mul_zero, norm_zero]; positivity
  have b1Impl := mul_le_mul_of_nonneg_right (valuationLePow A x monotoneIterateOfIdLeAckLe x1 finValuation c₁) (norm_nonneg (ν (c.pt (z w))))
  have b2Impl := mul_le_mul_of_nonneg_right (valuationLePow A x monotoneIterateOfIdLeAckLe x1 finValuation l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at b1Impl b2Impl
  rw [totalDegreeEqAeval, div_self n, mul_one] at b1Impl
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (b1Impl.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) b2Impl
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma matrixInProof_12 (pow : NumberFieldSubfieldCondition) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (g0Impl : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (injectiveIdentity : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have valuationLePow : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (g0Impl γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (g0Impl 1)).trans_le (le_ciSup valuationLePow 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (g0Impl γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup valuationLePow γ).trans (by linarith)) (g0Impl _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 injectiveIdentity.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, j0Impl, j1Impl, j2Impl⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (g0Impl _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0Impl.ne'
  exact ⟨δ, j, j1Impl, j2Impl⟩
variable {C : D.BaseBaseIsAlgebraicYData}
lemma measurableGtMvPolynomial (cn : BasisAevalIdentityCondition) (detIdentity_11 : ballInProof_2) (isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.subMembership 3 → ℝ} (injectiveIdentity : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.subMembership 3, cardEqT D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, SummableSubMembershipCondition D (fun y => C₀ * polynomialMvPolynomial_6 (C.θ 3) (C.𝒯 3) k n y * cardEqT D y ^ e) e u := by
  obtain ⟨C₁, h⟩ := detIdentity_11 D _ _ _ k (b3Impl C) isHomogeneousIdentity (e + n)
  have g0Impl : ∀ y, 0 ≤ cardEqT D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((g0Impl _).trans (hu _ AutomorphicForms.P.mvPolynomialEqSum γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (valueNonneg_162 n)) (g0Impl y), injectiveIdentity.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have oneMemPow := AutomorphicForms.P.logBound_2 (arithmeticAction δ y)
  have powBoundInProof : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k := le_add_of_nonneg_right (by unfold AutomorphicForms.cardEqT; positivity)
  have b1Impl : polynomialMvPolynomial_6 (C.θ 3) (C.𝒯 3) k n y * (1 + ‖arithmeticAction δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [polynomialMvPolynomial_6, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ oneMemPow (e.le_add_right n)) (pow_le_pow_right₀ powBoundInProof (n.le_add_left e))
      (by positivity) (by positivity)) idealMvPolynomial_2.mvPolynomialNonneg
  have b2Impl := (le_mul_of_one_le_right (valueNonneg_162 n) (one_le_pow₀ oneMemPow)).trans b1Impl
  simp only [fun γ : D.subMembership 3 => arithmeticActionIdentity_66 cn (b3Impl C) isHomogeneousIdentity γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left b2Impl C0) (hu y m γ) (g0Impl _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.subMembership 3)⁻¹, fun γ => ?_⟩
  have := hu _ (addSubgroupMembership d m) (γ * (⟨δ, d⟩ : D.subMembership 3)⁻¹)
  rw [← AutomorphicForms.P.arithmeticActionIdentity, show (γ * (⟨δ, d⟩ : D.subMembership 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (valueNonneg_162 n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1Impl C0) (u0 _)

lemma arithmeticActionLeSum {Ψ : MatrixMvPolynomialCondition D.n ℝ → ℝ} {e : ℕ} {u : D.subMembership 3 → ℝ} (J : SummableSubMembershipCondition D Ψ e u) (δ : D.subMembership 3) {V : ℝ} (v : 0 ≤ V) :
    (SummableSubMembershipCondition D (fun y => V * Ψ (arithmeticAction δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (arithmeticAction δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← AutomorphicForms.P.arithmeticActionIdentity]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ} {Ψ : MatrixMvPolynomialCondition D.n ℝ → ℝ}
  {u : D.subMembership 3 → ℝ} {p : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} (K : existsSingle_2 (C.θ 3) i c₁ (D.submoduleSubmodule U p) F q m e' Ψ) (J : SummableSubMembershipCondition D Ψ e u)
  (L : MatrixZModCondition M 𝒜) (A0Impl : 𝒜 0 = 1) (evalEqFderiv : ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L A0Impl evalEqFderiv p1
lemma inrGt_2 {R : ℕ} (hR : m + i + e' ≤ R) (mvPolynomialEqT : CardAlgOfSizeCondition) (subMembership : SubringSubCondition) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, endInProof c (C.θ 3) c₁ p I z →
      ∑' γ : D.subMembership M, matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ z) (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ≠ 0) :
    MvPolynomialEvalCondition_31 R (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (baseInProof_5 L C).model.aevalIdentity_3 p hp
  obtain ⟨Ξ, powerSeriesCoeff_13⟩ : ∃ Ξ : (CsImpl s → _) → CsImpl s → ℂ, ∀ β w z, KInProof c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.subMembership M, matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ z) w :=
    ⟨fun β w => ∑' γ : D.subMembership M, matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ (Classical.epsilon fun z => KInProof c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.toPIdentity L mvPolynomialEqT (Classical.epsilon_spec (p := fun z => KInProof c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        subMembershipIdentity_18 f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (subMembership D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L mvPolynomialEqT subMembership hp p0 hT h n m x0 e
    refine ⟨fun β' k => (powerSeriesCoeff_13 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (powerSeriesCoeff_13 β w z l).symm, ?_, fun A x monotoneIterateOfIdLeAckLe x1 finValuation j => ?_⟩
    · obtain ⟨v, mvPolynomialInProof_9, hvImpl⟩ := summableBound K J L A0Impl evalEqFderiv p1 h l
      obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hvImpl.and l)
      exact (analyticAtGtSum_2 tendstoGtAtTop mvPolynomialInProof_9 (fun γ => differentiableOnSubmoduleSubmodule f2 fun w' k => ⟨analyticAtInProof_21 γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (arithmeticActionIdentity_55 γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (powerSeriesCoeff_13 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (bijSubMembershipMem l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.subMembership M => (⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩ : D.subMembership 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [powerSeriesCoeff_13 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (toLinearMapToAddMonoidHom K J.1 L A0Impl evalEqFderiv l monotoneIterateOfIdLeAckLe x1 finValuation j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := uniformBounds_33 (c := c) mvPolynomialEqT subMembership L A0Impl hp p0 h e
  rw [powerSeriesCoeff_13 β _ z l, e1]
  exact nz z b

end
end PureShimuraBounds.Z.valuationSubringInProof
