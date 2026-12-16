import P.PureShimuraBounds.CanonicalModels.ValuationLtOne
import P.PureShimuraBounds.CanonicalModels.DenEqvCondition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology AlgebraicCoordinates.K
open W (existsFderivContDiff aevalIff_2)
open MaxSizeSynthInstanceTheory (hom)
variable {D : Dt} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {y₀ : MatrixMvPolynomialCondition D.n ℝ}
  {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {𝒞 : MatrixMvPolynomialCondition D.n ℝ → Prop}
theorem sMemEval (c : subalgebraInProof_5 D β cd) (it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition) (pr : InvariantKernel.ClosureRangeCondition) (z : ContainsSpecialLinearImpl Z) (M0 : 0 < M) (M3Impl : 3 ∣ M) (submoduleInProof_3 : mvPolynomialInProof_2.submoduleInProof_3 D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : DenEqvCondition β α q δ) (q0 : 0 < q) (mvPolynomialInProof : k ≠ 0) (c₀ : 𝒞 y₀) (fx : aevalIff_2 α y₀ = y₀) (li : ∀ u a, GaloisActionOnPoints.AnalyticAtCondition_2 D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (aevalIff_2 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (existsFderivContDiff D + 1) → Fin r)
    (n₀ : W.pderivDivisibility D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (existsFderivContDiff D + 1) * (Δ * (w * (existsFderivContDiff D + 1) + 1) ^ existsFderivContDiff D + 1)) (hj : j = w * (existsFderivContDiff D + 1) + 1)
    (l : existsFderivContDiff D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (existsFderivContDiff D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.subringInProof_4 (M * q) k (f · i)) → StarIdentityConstantCoeffCondition D f → n ≤ Δ * (k + 1) ^ existsFderivContDiff D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.subringInProof_4 (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, IsAlgebraicSubringCondition Z (t * η y i)) ∧ ∀ i, IsAlgebraicSubringCondition Z (t * (k * (δ y ^ w * η (aevalIff_2 α y) i)))) :
    TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (A 11 Z)) j η fun y I => W.pderivDivisibility D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (aevalIff_2 α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (existsFderivContDiff D + 1) → Fin r) → MatrixMvPolynomialCondition D.n ℝ → ℂ, ∀ I y, N I y = W.pderivDivisibility D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : MatrixMvPolynomialCondition D.n ℝ → ℂ, ∀ y, N' y = W.pderivDivisibility D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have pairIdentity := subringGt_2 submoduleInProof_3
  have f1 : ∀ i, D.subringInProof_4 (M * q) w (η · i) := fun i => subringInProof_38 (pairIdentity i) (dvd_mul_right M q)
  have f2 : ∀ i, D.subringInProof_4 (M * q) w (η' · i) := fun i => subringInProof_61 (subringGtMul_2 k (h.isHomogeneousIdentity M w _ (pairIdentity i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have f3Impl : ∀ I, D.subringInProof_4 M (w * j) (N I) := fun I => subringInProof_61 (hj ▸ subringGtPow (pr D M w r η β I M0 M3Impl pairIdentity c.bs).1 w) fun y _ => hN I y
  have f4 : D.subringInProof_4 (M * q) (w * j) N' :=
    subringInProof_61 (hj ▸ subringGtPow (pr D _ w r η' β I₀ (mul_pos M0 q0) (M3Impl.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have f5 := fun I => subringInProof_38 (f3Impl I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (aevalIff_2 α y) := fun y m => by
    have := c.matrixEqCard_2 (g := fun x => k * δ x ^ w) (s := fun x => η (aevalIff_2 α x) ∘ I₀) (fun i => h.ne.2.2 _ (pairIdentity _).1.1)
      ((submoduleInProof_44 D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (pairIdentity _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (aevalIff_2 α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (aevalIff_2 α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, IsAlgebraicSubringCondition Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, g0Impl, G, g1, ⟨x₁, x1, x2Impl⟩, g2⟩ := totalDegreeEqAeval c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at g0Impl
  have kl : ∀ H, D.subringInProof_4 (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.vanishingIdealEqIdeal_2 g1.1.1 a.1.1 (s _ (Nat.add_le_add_right g0Impl _) _ (subringGtMul g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => x2Impl (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, a4Impl⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (existsFderivContDiff D + 1) → Fin r) → ℂ, (∀ y o, IsAlgebraicSubringCondition (A 7 Z) (a y o) ∧ IsAlgebraicSubringCondition (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (existsFderivContDiff D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (submoduleInProof_3.2 j _).1 (f3Impl I)
  have powerSeriesCardLe := CanonicalModels.rBound_3 7 Z
  obtain ⟨Q, ρ, q1Impl, q2Impl, q3Impl, q4Impl⟩ := existsIsHomogeneousMatrix (Z := A 7 Z) ((sAImpl z).factorialBoundIdentity 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans powerSeriesCardLe), l'.2.1.trans powerSeriesCardLe,
    by simpa using l'.2.2.trans powerSeriesCardLe⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨impOfNatLe (t1 y y.2 i) powerSeriesCardLe, impOfNatLe (t2 y y.2 i) powerSeriesCardLe⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (q1Impl _).1] at q2Impl q3Impl q4Impl
  have pairIdentity_2 := fun I => subringGtMvPolynomial f1 (q1Impl I).1
  have i1Impl := fun I => kl _ (subringGtSub (subringGtMul (pairIdentity_2 I) (f5 I₀)) (subringGtMul (f5 I) (pairIdentity_2 I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (a4Impl ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * q2Impl ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have i2Impl := kl _ (subringGtSub (subringGtMul (subringGtMvPolynomial f2 (q1Impl I₀).1) (f5 I₀)) (subringGtMul_2 ρ (subringGtMul f4 (pairIdentity_2 I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (a4Impl ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * q3Impl ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have n2Impl := right_ne_zero_of_mul q4Impl
  have i3Impl := distIdentity_6 c it h m₀ fx li (pairIdentity_2 I₀).1.1 (f3Impl I₀).1.1 n2Impl n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero mvPolynomialInProof (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := i2Impl y m
      simp only [e1 (q1Impl _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ mvPolynomialInProof)
  have toNNRealSubmodule := div_ne_zero n2Impl n1
  refine ⟨_, Q, inv_ne_zero toNNRealSubmodule, fun I => ⟨(q1Impl I).1, addIdentity_20 4 7 Z ▸ (q1Impl I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ toNNRealSubmodule).2
    (sub_eq_zero.1 ((c.vanishingIdealEqIdeal_2 (f3Impl I₀).1.1 (subringGtSub (subringGtMul_2 _ (f5 I)) (pairIdentity_2 I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -i1Impl I x m - N I x * i3Impl x m
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
