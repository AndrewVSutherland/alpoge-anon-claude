import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.PureShimuraBounds.CanonicalModels.Count
import P.PureShimuraBounds.CanonicalModels.EvalRenameContinuousOnPi
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura Matrix MvPolynomial Filter Topology AlgebraicCoordinates.K
open W (existsFderivContDiff aevalIff_2 pderivEqTotalDegree)
open GaloisActionOnPoints (AnalyticAtCondition_2)
variable {D : Dt} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
  {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}
variable (c : subalgebraInProof_5 D β cd)
include c
omit c in
structure DenEqvCondition (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (α : FlipCondition D.n ℚ) (q : ℕ) (δ : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  ne : (∀ y ∈ D.X, δ y ≠ 0 ∧ aevalIff_2 α y ∈ D.X) ∧ D.OpensDifferentiableAtToMulData δ ∧ ∀ f, D.OpensDifferentiableAtToMulData f → D.OpensDifferentiableAtToMulData fun x => f (aevalIff_2 α x)
  wr : ∀ s, (∀ j, D.OpensDifferentiableAtToMulData (s · j)) → ∀ y ∈ D.X, W.pderivDivisibility D β (fun x => s (aevalIff_2 α x)) y = δ y * W.pderivDivisibility D β s (aevalIff_2 α y)
  isHomogeneousIdentity : ∀ M k f, D.subringInProof_4 M k f → D.subringInProof_4 (M * q) k fun y => δ y ^ k * f (aevalIff_2 α y)
variable {α : FlipCondition D.n ℚ} {q : ℕ} {δ : MatrixMvPolynomialCondition D.n ℝ → ℂ}
theorem existsDetNatAbs (ja : AlgebraicCoordinates.CharZeroMvPolynomialCondition_3) (a : D.subsemiringDep D α) {N : ℕ} (n : ∀ i k, (α i k).den ∣ N) (p : 0 < N) :
    ∃ δ, DenEqvCondition β α (N ^ 2 * (isKillingDistinct D.L ℤ).det.natAbs) δ := by
  obtain ⟨-, h, J, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := ja D D α N β β a n p c.bs c.bs
  exact ⟨_, ⟨fun y m => ⟨j1Impl y m, a.2.2.2 y m⟩, j2Impl, fun f h => (hValuationSubringGtPowerSeries f h).1⟩, fun s h y m => Eq.trans (congrArg (derivMemW _)
    (funext fun j => funext ((hValuationSubringGtPowerSeries _ (h j)).2 y m))) (consDet (J y) (s (aevalIff_2 α y)) fun j k => pderivEqTotalDegree D (β k) (s · j) (aevalIff_2 α y)),
      fun M k f h => mul_assoc M _ _ ▸ hPowerSeriesGt M k f h⟩
omit c in
theorem detPos_2 : 0 < (isKillingDistinct D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun e => L.detNeZero (R := ℝ) D.mem
  ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [e, Int.cast_zero]))
theorem aevalIffGt_3 (ja : AlgebraicCoordinates.CharZeroMvPolynomialCondition_3) (a : D.subsemiringDep D α) (h : DenEqvCondition β α q δ) (p : 0 < w) (ho : ∀ i, D.OpensDifferentiableAtToMulData (η · i))
    (im : ∀ y ∈ D.X, ∃ I, W.pderivDivisibility D β (fun x => η x ∘ I) y ≠ 0)
    (b : ∀ M j f, 0 < M → D.subringInProof_4 M (w * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖η y‖ ^ j) :
    TrdegOverCondition D w fun y i => δ y ^ w * η (aevalIff_2 α y) i := ⟨p, fun j f m => by
  obtain ⟨δ', h'⟩ := existsDetNatAbs c ja (FixedLocusForms.Bc.subsemiringDep_3 a) (N := ∏ x : _ × _, (α⁻¹ x.1 x.2).den)
    (fun i k => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, k))) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have e : ∀ x, aevalIff_2 α⁻¹ (aevalIff_2 α x) = x := fun x => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x)
    ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ((congrArg (Matrix.map · (Rat.castHom ℝ)) (mul_eq_one_comm.1 (FixedLocusForms.Bc.projectiveVarieties a))).trans
      (Matrix.map_one _ (map_zero _) (map_one _)))))).trans (one_mulVec x)
  refine (b _ j _ (mul_pos three_pos (mul_pos (Nat.pow_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)) detPos_2))
    (h'.isHomogeneousIdentity 3 _ f m)).imp fun C t y n => ?_
  obtain ⟨I, i⟩ := im y n
  have s := h.wr (fun x => η (aevalIff_2 α⁻¹ x) ∘ I) (fun j => h'.ne.2.2 _ (ho _)) y n
  rw [h'.wr (fun x => η x ∘ I) (fun j => ho _) _ (h.ne.1 y n).2] at s
  simp only [e] at s
  rw [← mul_assoc, right_eq_mul₀ i] at s
  have := mul_le_mul_of_nonneg_left (t _ (h.ne.1 y n).2) (norm_nonneg (δ y ^ (w * j)))
  rw [← norm_mul, ← mul_assoc, ← mul_pow, s, one_pow, one_mul, e, mul_left_comm, pow_mul, norm_pow, ← mul_pow, ← norm_smul] at this
  exact this⟩
theorem distIdentity_6 (it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (h : DenEqvCondition β α q δ) (m : y ∈ D.X) (fx : aevalIff_2 α y = y) (li : ∀ u a, AnalyticAtCondition_2 D u y → u y ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y, u (aevalIff_2 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y, u x = u y) (a : D.OpensDifferentiableAtToMulData f) (b : D.OpensDifferentiableAtToMulData g) (pairIdentity : f y ≠ 0) (g0Impl : g y ≠ 0)
    {ρ : ℂ} (e : ∀ x ∈ D.X, f (aevalIff_2 α x) * g x = ρ * (g (aevalIff_2 α x) * f x)) : ∀ x ∈ D.X, f x = f y / g y * g x := by
  have ho := fun f h => (it D f).1.1 h
  have n := (c.mvPolynomialEqSubtype b y m).eventually_ne g0Impl
  refine (it D f).2.2 (fun x => f y / g y * g x) D.X (fun x p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun x p => ⟨ho f a x p, ho _ ((submoduleInProof_44 D).smul_mem b _) x p⟩) y m ((n.and (li (fun x => f x / g x) ρ ?_ (div_ne_zero pairIdentity g0Impl)
      ((n.and (((c.mvPolynomialEqSubtype (h.ne.2.2 g b) y m).eventually_ne ((congrArg g fx).trans_ne g0Impl)).and self_mem_nhdsWithin)).mono fun x t => ?_))).mono
        fun x t => (div_eq_iff t.1).1 t.2)
  · obtain ⟨φ, p1, p2⟩ := ho f a y m
    obtain ⟨ψ, q1Impl, q2Impl⟩ := ho g b y m
    exact ⟨_, p1.div q1Impl ((q2Impl.self_of_nhdsWithin m).symm.trans_ne g0Impl), (p2.and q2Impl).mono fun x t => congrArg₂ (· / ·) t.1 t.2⟩
  · rw [← mul_div_assoc, div_eq_div_iff t.2.1 t.1, e x t.2.2]; ring
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
