import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MultisetCoeffZeroEqEvalZero
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AevalMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.NcardLeNcardElimNoneTheory
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
variable {D : Dt} {M w r Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
  {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem aevalMembershipDistinct (a : ∀ j i, A j i ∈ AlgebraicNumbersImpl) (h₁ : d₁ ∈ AlgebraicNumbersImpl) (h₂ : d₂ ∈ AlgebraicNumbersImpl)
    (h : mvPolynomialAeval_5 D.X (fun x (o : Option _) => o.elim (lam * pderivDivisibility D β (sAImpl z A) x ^ w) (z x)) y) (h0 : sAImpl z A y 0 ≠ 0) :
    mvPolynomialAeval_5 {x ∈ D.X | sAImpl z A x 0 ≠ 0} (aevalMembership w z β A lam d₁ d₂ i) y := by
  let l : Fin (existsFderivContDiff D + 1) → MvPolynomial (Option (Fin r)) AlgebraicNumbersImpl := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = sAImpl z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.evalLePow (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (existsFderivContDiff D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem rNeEval {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : AdjoinRangeCondition B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ AlgebraicNumbersImpl), R ≠ 0 ∧ R.eval₂ (eval₂Hom AlgebraicNumbersImpl.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : subringInProof_16 →+* AlgebraicNumbersImpl := subringInProof_16.subtype.codRestrict AlgebraicNumbersImpl algebraicNumbersMembership_2
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem prodLeNorm (bs : SubringBaseCondition) (totalDegreeIffEval : IdealMvPolynomialCondition_14) (pr : InvariantKernel.ClosureRangeCondition) (analyticAtGtPolynomial : SummableAnalyticAtCondition) (c : subalgebraInProof_5 D β cd) (E : RankMatrixCondition D M w z Δ) (singleMembership : AddSubgroupEncardCondition z A)
    {𝒰 : Set (Fin (existsFderivContDiff D + 1) → ℂ)} (evalEqFderiv : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • sAImpl z A p.1) 𝒰)
    (finsuppStrictBound : ∀ y ∈ D.X, ∀ l : ℂ, l • sAImpl z A y ∈ 𝒰 → pderivDivisibility D β (sAImpl z A) y ≠ 0) {q : Fin (existsFderivContDiff D) → MvPolynomial (Fin (existsFderivContDiff D)) subringInProof_16} {C : ℝ}
    (mapDomainEqDegree : ∀ x, (∀ j, ez x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (existsFderivContDiff D) → ℂ) → Fin (existsFderivContDiff D) → ℂ, SingleSubmoduleCondition q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : mvPolynomialAeval_5 {x ∈ D.X | sAImpl z A x 0 ≠ 0} (aevalMembership w z β A lam d₁ d₂ i) y) (g0Impl : aevalMembership w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, AdjoinRangeCondition B Q (aevalMembership w z β A lam d₁ d₂ i y o) (afImpl (sAImpl z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ IsOpenIsConnectedCondition (aevalMembership w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, ez (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, SingleSubmoduleCondition q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (existsFderivContDiff D + 1) + 1, existsFderivContDiff D + 1, fun N => ⟨N * (existsFderivContDiff D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := analyticAtGtPolynomial D M w β (sAImpl z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (subringInProof_104 E A) (E.isHomogeneousIdentity i) evalEqFderiv finsuppStrictBound
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (existsFderivContDiff D + 1)) * |C| ^ (w * (N + 1) * (existsFderivContDiff D + 1) + 1) * K / ‖d₂ * lam‖ ^ (existsFderivContDiff D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.adjoinEqTop (fun j => (subringInProof_104 E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 g0Impl).1)))
  obtain ⟨x, a, s0, rfl⟩ := aevalMembershipDistinct_2 (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs totalDegreeIffEval pr c E singleMembership (fun P k => valuationBound_4.1 (h.valuationLtOne_5 (some ∘ some)
    (fun F k => evalNeZero_8 id F fun x a b => k x ⟨a, b⟩) (fun o => rNeEval (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, addBound, zMod_4, hboundaryEq⟩ := mapDomainEqDegree _ q0
  have b := k x a ψ s0 r2 addBound zMod_4
  replace v0 : d₂ * lam * pderivDivisibility D β (sAImpl z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := ackBound (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (hboundaryEq.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [aevalMembership, subringIdentity, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end PureShimura.AlgebraicCoordinates.H.NcardLeNcardElimNoneTheory
