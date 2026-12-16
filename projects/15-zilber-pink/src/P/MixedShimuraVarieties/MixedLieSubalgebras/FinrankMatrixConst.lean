import P.MixedShimuraVarieties.MixedLieSubalgebras.Restrict

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hFMembershipIdentity
open Matrix Complex SiegelModularVarieties Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def addSubmonoidInProof (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem addSubmonoidInProof.const (c : ℂ) : addSubmonoidInProof a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem addSubmonoidInProof.existsArithmeticAbelianHeights (i : σ) : addSubmonoidInProof 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem addSubmonoidInProof.mono (h : addSubmonoidInProof a F) (e : a ≤ b) : addSubmonoidInProof b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem addSubmonoidInProof.mul (h : addSubmonoidInProof a F) (h' : addSubmonoidInProof b F') : addSubmonoidInProof (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem addSubmonoidInProof.mprInProof {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, addSubmonoidInProof a (H i)) : addSubmonoidInProof a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem addSubmonoidInProof.inlMemInr {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, addSubmonoidInProof a (H i)) : addSubmonoidInProof (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem addSubmonoidInProof.evalIdentity_3 {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, addSubmonoidInProof a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : addSubmonoidInProof a fun x => φ (A x) := by
  classical
  have := addSubmonoidInProof.mprInProof fun i => addSubmonoidInProof.mprInProof fun j => (h i j).mul (addSubmonoidInProof.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem totalDegreeIffFinrank {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), addSubmonoidInProof a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      addSubmonoidInProof ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact addSubmonoidInProof.mprInProof fun s => ((addSubmonoidInProof.const (a := 0) _).mul (addSubmonoidInProof.inlMemInr fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, hvImpl⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hvImpl.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
    have := z (fun k => ⟨A k, a1 k⟩, L)
    rw [show (Matrix.of fun i => L (f x (A i))) = 1 from Matrix.ext fun i j => by
      have : L (v i) = Pi.single i 1 := by simpa using LinearMap.congr_fun hL (Pi.single i 1)
      rw [of_apply, show f x (A i) = v i from a2 i, this, one_apply, Pi.single_apply]
      simp only [eq_comm], det_one] at this
    exact one_ne_zero this
  · have := (LinearIndependent.of_comp (v := fun k => (⟨f x (p.1 k), Submodule.subset_span ⟨_, (p.1 k).2, rfl⟩⟩ :
      Submodule.span ℂ (f x '' U))) (p.2 ∘ₗ Submodule.subtype _)
      (linearIndependent_rows_of_det_ne_zero n)).fintype_card_le_finrank.trans c
    simp at this
end

def MvPolynomialTotalDegreeCondition_2 (ι : Type) (δ : ℕ) (U : Submodule ℂ (matrixSymplecticGroup (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ AlgebraicNumbersCondition (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ detEqUniv g r, (∀ P ∈ 𝒬, eval (Sum.elim d (padicIntIffValuation T)) P = 0) ↔ grImpl T ∈ U

theorem integralBound_16 (l : submoduleFrame) (ι : Type) {𝔥 : Lie (g + r)} {y : Pt (g + r)} (a : IntegralIdentityLogCondition 𝔥 y) :
    MvPolynomialTotalDegreeCondition_2 ι ((4 * ((g + r) * (g + r)) + 1) * 2) (integralBound 𝔥) := by
  let p : (ι ⊕ AlgebraicNumbersCondition (g + r) → ℂ) → Pt (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have hPrimrecSuccEqZero_10 : ∀ i j, addSubmonoidInProof 1 fun x => matrixInProof_36 (p x) i j := by
    rintro i (j | j)
    · exact addSubmonoidInProof.const ((1 : Pt (g + r)) i j)
    · simpa [matrixInProof_36, p] using (addSubmonoidInProof.const (a := 0) (-1)).mul (addSubmonoidInProof.existsArithmeticAbelianHeights (Sum.inr (i, j) : ι ⊕ AlgebraicNumbersCondition (g + r)))
  have hNonunits : ∀ i j, addSubmonoidInProof 1 fun x => matrixInProof_37 (p x) i j := by
    rintro (i | i) j
    · exact addSubmonoidInProof.existsArithmeticAbelianHeights (Sum.inr (i, j) : ι ⊕ AlgebraicNumbersCondition (g + r))
    · exact addSubmonoidInProof.const ((1 : Pt (g + r)) i j)
  have m1 : ∀ (A : matrixSymplecticGroup (g + r) ℂ) i j, addSubmonoidInProof 1 fun x => (matrixInProof_36 (p x) * A) i j := fun A i j =>
    addSubmonoidInProof.mprInProof fun k => (hPrimrecSuccEqZero_10 i k).mul (addSubmonoidInProof.const (a := 0) _)
  have prodEqMul : ∀ (A : matrixSymplecticGroup (g + r) ℂ) i j, addSubmonoidInProof 1 fun x => (A * matrixInProof_37 (p x)) i j := fun A i j =>
    addSubmonoidInProof.mprInProof fun k => (addSubmonoidInProof.const (a := 0) _).mul (hNonunits k j)
  obtain ⟨𝒬, q1Impl, q2Impl⟩ := totalDegreeIffFinrank (a := 2) (fun x (A : matrixSymplecticGroup (g + r) ℂ) => matrixInProof_36 (p x) * A * matrixInProof_37 (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => addSubmonoidInProof.evalIdentity_3 fun i j => addSubmonoidInProof.mprInProof fun k => (m1 A i k).mul (hNonunits k j)) (integralBound 𝔥) (bMemV (integralBound 𝔥) y)
  obtain ⟨cardSup, q3Impl, q4Impl⟩ := totalDegreeIffFinrank (a := 1) (fun x (A : matrixSymplecticGroup (g + r) ℂ) => (matrixInProof_36 (p x) * A, A * matrixInProof_37 (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, b1Impl, b2Impl⟩ := addSubmonoidInProof.evalIdentity_3 (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, b3Impl, b4Impl⟩ := addSubmonoidInProof.evalIdentity_3 (prodEqMul A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le b1Impl b3Impl), fun x => by
        rw [map_add, b2Impl, b4Impl]; simp [← map_add]⟩) (integralBound 𝔥) (rNeDistBound (integralBound 𝔥) y)
  have tendstoGtAtTop : bMemV (integralBound 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : rNeDistBound (integralBound 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ cardSup, fun P h => h.elim (fun h => (q1Impl P h).trans (by omega)) fun h => (q3Impl P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, q2Impl, q4Impl]
  exact (((l.conjInProof_24 g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem ballInProof_9 {n : ℕ} {T : ℂ → Pt n} (h : OpensDifferentiableAtToMulData (existsNeZeroInjective T)) {𝒞 : Set (Pt n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.analyticOnNhdBall_2 h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end OptimalSubvarieties.hFMembershipIdentity
