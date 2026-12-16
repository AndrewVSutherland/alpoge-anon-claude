import P.PureShimuraBounds.CanonicalModels.Row

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura Matrix MvPolynomial Filter Topology AlgebraicCoordinates.K
open W (existsFderivContDiff aevalIff_2 pderivEqTotalDegree)
open GaloisActionOnPoints (AnalyticAtCondition_2)
variable {D : Dt} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
  {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}
theorem valuationBound_31 (h : AutomorphicForms.Bd D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : AutomorphicForms.Bd D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ AutomorphicForms.cardEqT D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem univFilter_65 (normLeC : SubringBaseCondition_3) (M0 : 0 < M) (M3Impl : 3 ∣ M) (h : BaseBaseInjAckData D M w η) {p : Fin r → Prop} (b : ∀ i, p i → AutomorphicForms.Bd D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : GaloisActionOnPoints.BsImpl M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, normLeC D M w r η T M0 M3Impl h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, subringGt_2 h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem evalDistinct_14 [Fintype κ] (normLeC : SubringBaseCondition_3) (M0 : 0 < M) (M3Impl : 3 ∣ M) (W : mvPolynomialInProof_2.submoduleInProof_3 D M η w) (j0Impl : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, AutomorphicForms.Bd D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (GaloisActionOnPoints.BsImpl M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := linearIndependentEqInl j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) mvPolynomialIsHomogeneous_16
  have isHomogeneousIdentity : ∀ i, D.subringInProof_4 M (w * j) (θ · i) := fun i => subringInProof_61 (subringGtMul_2 t (subringGtMvPolynomial (subringGt_2 W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨univFilter_65 normLeC M0 M3Impl ⟨h1, mul_pos W.1 j0Impl, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => subringInProof_61 (subringGtMvPolynomial isHomogeneousIdentity a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', p3Impl, primrecGtPair⟩ := h4 i P p1
    exact ⟨P', p3Impl, fun y x => (p2 y x).trans (primrecGtPair ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
