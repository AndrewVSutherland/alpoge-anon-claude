import P.PureShimuraVarieties.HermitianSymmetricDomains.LieSkewSt

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule Filter Topology

theorem lead {A : Type} {𝓕 : Filter A} {r : ℕ} {τ γ : A → Fin r → ℝ} {γ₀ : Fin r → ℝ} {k : Fin r}
    (h1 : Tendsto (τ · k) 𝓕 atTop) (h2 : ∀ i, k < i → Tendsto (fun p => τ p k - τ p i) 𝓕 atTop)
    (h3 : ∀ i, Tendsto (γ · i) 𝓕 (𝓝 (γ₀ i))) (h4 : ∀ i < k, ∀ᶠ p in 𝓕, γ p i = 0) (h5 : 0 < γ₀ k) :
    Tendsto (fun p => ∑ i, (Real.exp (τ p i) - 1) * γ p i) 𝓕 atTop := by
  have e := Real.tendsto_exp_neg_atTop_nhds_zero
  have := tendsto_finset_sum (x := 𝓕) (f := fun i p => (Real.exp (-(τ p k - τ p i)) - Real.exp (-τ p k)) * γ p i)
    (a := fun i => if i = k then γ₀ k else 0) Finset.univ fun i _ => by
      rcases lt_trichotomy i k with h | rfl | h
      · rw [if_neg h.ne]
        exact tendsto_const_nhds.congr' ((h4 i h).mono fun p q => by simp [q])
      · simpa using ((e.comp h1).const_sub 1).mul (h3 i)
      · simpa [h.ne'] using ((e.comp (h2 i h)).sub (e.comp h1)).mul (h3 i)
  refine ((Real.tendsto_exp_atTop.comp h1).atTop_mul_pos (by simpa using h5) this).congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
  simp

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
namespace SubmoduleMvPolynomialCondition
variable (M : SubmoduleMvPolynomialCondition κ θ ex X p T)
include M

theorem shift (F : dualNumber W) (D : Dual κ W) {s : Finset ℤ} (s0 : 0 ∈ s) {ψ : ℤ → ℝ} (p0 : ψ 0 = 0)
    (add : ∀ b ∈ s, ∀ c ∈ s, b + c ∈ s → ψ (b + c) = ψ b + ψ c) (hy : y ∈ X)
    (hs : ∀ b, ∀ x ∈ grImpl W (θ y) b, x ≠ 0 → b ∈ s) : ∃ x ∈ X, (∃ v : ℤ → G, x = ∑ b ∈ s, Real.exp (-ψ b) • v b ∧
      ∀ b, v b ∈ grImpl W (θ y) b ∧ matrixInProof_56 κ (θ y) (v b) (v b) ≤ matrixInProof_56 κ (θ y) y y) ∧
    (∀ q : G →ₗ[ℝ] G, (∀ x, q (θ y x) = θ y (q x)) → (∀ b, ∀ x ∈ W b, q x ∈ W b) → q y ∈ W 0 → q x = q y) ∧
    ∃ g : G →ₗ[ℝ] G, y = g x ∧ ∀ b, ∀ v ∈ grImpl W (θ x) b, g v = Real.exp (ψ b) • v := by
  have P := M.existsFiniteDimensionalFinrank y hy
  obtain ⟨H, -, h⟩ := aevalEqPolynomial P.toAddSubgroupIsOpenDifferentiableOn F D (R := s) hs ψ add fun b m n => by
    have := add b m _ n (by simpa using s0)
    rw [add_neg_cancel, p0] at this
    linarith
  obtain ⟨π, h1, h2, h3, h4⟩ := isReducedCompleteOrthogonal P.toAddSubgroupIsOpenDifferentiableOn F D hs
  have e : ∀ b, ∀ x ∈ grImpl W (θ y) b, ex (-H) x = Real.exp (-ψ b) • x := fun b x m =>
    M.mulEqDiagonal_2 _ _ _ (by rw [neg_lie, h b x m, neg_smul])
  have e1 : ex (-H) y = ∑ b ∈ s, Real.exp (-ψ b) • π b y :=
    (congrArg _ (h2 y).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => e b _ (h3 b y).1))
  refine ⟨_, M.mem (-H) y hy, ⟨_, e1, fun b => h3 b y⟩, fun q a1 a2 a3 => ?_, ex H, (M.inv _ _).symm, fun b v m => ?_⟩
  · have k := h4 q fun b x m => ⟨a2 _ _ m.1, mem_comap.2 (a1 x ▸ a2 _ _ m.2)⟩
    have mvPolynomialInProof : q y ∈ grImpl W (θ y) 0 := ⟨a3, mem_comap.2 (by rwa [← a1, P.fix])⟩
    simp [e1, k, h1 _ 0 _ mvPolynomialInProof, s0, p0]
  · have k := M.subgroupMemComapMem (comapSubgroupInProof P.toAddSubgroupIsOpenDifferentiableOn F D h) m
    have k1Impl := M.inv (-H) v
    rw [M.inv] at k
    rw [neg_neg, e b _ k] at k1Impl
    nth_rw 2 [← k1Impl]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem fieldIdentity {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : SubmoduleMatrixCondition ρ φ₁) (F : dualNumber W) (D : Dual κ W) (h : ∀ b, recInl ρ (W b))
    (hy : y ∈ X) : ∃ (r : ℕ) (e : Fin r → G) (b : Fin r → ℤ), p y r e ∧ Or (θ y) y e ∧ frameInProof e (θ y ∘ e) ∧ StrictAnti b ∧
      (∀ i, 0 < b i ∧ e i ≠ 0 ∧ e i ∈ grImpl W (θ y) (b i)) ∧ y - ∑ i, (e i + θ y (e i)) ∈ grImpl W (θ y) 0 ∧
      ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j ∉ t, i < j) →
        (∀ z ∈ W 0, SubalgebraInsertCondition z (ev (frameInProof.submoduleSubmodule e (θ y ∘ e) t) 2)) ∧ recInl ρ (ev (frameInProof.submoduleSubmodule e (θ y ∘ e) t) 2) := by
  have P := M.existsFiniteDimensionalFinrank y hy
  obtain ⟨H, a1, a2, -⟩ := existsLieRingLieAlgebra P.toAddSubgroupIsOpenDifferentiableOn F D
  obtain ⟨r, e, l, analyticAtGtPolynomial, analyticAtInProof, valuationLtOne_3, O, rfl⟩ := P.spec H a1
  have E := O.finrankIdentity P.toAddSubgroupIsOpenDifferentiableOn (M.wt y hy r e valuationLtOne_3)
  choose b hb _ using fun i => F.asIdealEqP a2 (analyticAtInProof i).2 (O.constantZeroNumberField l i)
  refine ⟨r, e, b, valuationLtOne_3, O, E, fun i j k => ?_, fun i => ⟨?_, (analyticAtInProof i).2, mulIdentity_219 P.toAddSubgroupIsOpenDifferentiableOn F a2 a1 (hb i ▸ O.constantZeroNumberField l i)⟩,
    mulIdentity_219 P.toAddSubgroupIsOpenDifferentiableOn F a2 a1 ?_, fun t => R.idealIdentity_3 F h E (fun i => (analyticAtInProof i).1) analyticAtGtPolynomial a2⟩
  · exact Int.cast_lt (R := ℝ).1 (by linarith [analyticAtGtPolynomial k, hb i, hb j])
  · exact Int.cast_pos (R := ℝ).1 (by linarith [(analyticAtInProof i).1, hb i])
  · rw [frameInProof.sumIdentity_211 (m := 0) (by simpa [-lie_sub] using O.canonicalHeights_2 P)]
    simp

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, SubalgebraInsertCondition u S) (inlEqMvPolynomial : SubalgebraInsertCondition z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * matrixInProof_56 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ matrixInProof_56 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → matrixInProof_56 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → matrixInProof_56 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub inlEqMvPolynomial red

theorem existsSubmoduleDual : ∃ (a : Option ι → ℤ) (ψ : G → ℤ → ℝ) (x : G → G), ∃ x₀ ∈ X, dualNumber (submoduleInProof_29 bs a) ∧ Dual κ (submoduleInProof_29 bs a) ∧
    Tendsto x 𝒰 (𝓝[X] x₀) ∧ a none = 0 ∧
    (∀ y, ψ y 0 = 0 ∧ ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, b + c ∈ Set.range a → ψ y (b + c) = ψ y b + ψ y c) ∧
    (∀ b ∈ Set.range a, ∀ c ∈ Set.range a, c < b → Tendsto (fun y => ψ y b - ψ y c) (𝒰 : Filter G) atTop) ∧
    (∀ᶠ y in (𝒰 : Filter G), x y - z ∈ S ∧ ∃ g : G →ₗ[ℝ] G, y = g (x y) ∧
      ∀ b, ∀ v ∈ grImpl (submoduleInProof_29 bs a) (θ (x y)) b, g v = Real.exp (ψ y b) • v) ∧
    ∀ y ∈ X, y - z ∈ S → ∀ (r : ℕ) (b : Fin r → ℤ) (v : Fin r → G), StrictAnti b →
      (∀ i, 0 < b i ∧ v i ∈ grImpl (submoduleInProof_29 bs a) (θ y) (b i)) → y - ∑ i, (v i + θ y (v i)) ∈ grImpl (submoduleInProof_29 bs a) (θ y) 0 → ∀ i, v i ∈ S := by
  classical
  obtain ⟨a, ψ, C, C0, a0, lo, val, add, signIdentity⟩ := tendstoGtFilter_6 𝒰 χ h0 (red.mono fun y h => h.2.2.1.1)
  obtain ⟨F, D, f1, f2⟩ := zMembership (bs := bs) c0 h0 a0 val (red.mono fun y h => ⟨(M.existsFiniteDimensionalFinrank y h.1).toAddSubgroupIsOpenDifferentiableOn, h.2.2.1⟩)
  have hLieSub : ∀ y, y - z ∈ S → ∀ x ∈ S, θ y x ∈ S := fun y h x m => by
    have : SubalgebraInsertCondition y S := fun x m => by simpa using add_mem (sub _ h x m) (inlEqMvPolynomial x m)
    exact M.polynomialMvPolynomial y x ▸ add_mem m (smul_mem _ _ (this _ (this x m)))
  obtain ⟨y₁, m1, prodEqMul, -⟩ := red.exists
  obtain ⟨q, q0, q1Impl⟩ := rel (M.existsFiniteDimensionalFinrank y₁ m1).toAddSubgroupIsOpenDifferentiableOn (hLieSub y₁ prodEqMul)
  replace q1Impl := fun y (h : y ∈ X) k => q1Impl _ (M.existsFiniteDimensionalFinrank y h).toAddSubgroupIsOpenDifferentiableOn (hLieSub y k)
  have castIdentity : ∀ y, y - z ∈ S ↔ q y = q z := fun y => by rw [← q0, map_sub, sub_eq_zero]
  have q2Impl := f1 q (red.mono fun y h x => (q1Impl y h.1 h.2.1 x).2)
  have q3Impl := f2 (q z) (red.mono fun y h => by rw [← (castIdentity y).1 h.2.1, ← (q1Impl y h.1 h.2.1 y).1, (M.existsFiniteDimensionalFinrank y h.1).fix])
  have nu : ∀ y ∈ X, matrixInProof_56 κ (θ y) y y = matrixInProof_56 κ (θ y₁) y₁ y₁ := fun y h => (M.lt ⊤ fun y _ v => ⟨v, trivial, by simp⟩).2
    (fun y => matrixInProof_56 κ (θ y) y y = matrixInProof_56 κ (θ y₁) y₁ y₁) (fun x _ Z _ k => (M.xMembership_11 Z x x x).trans k) y₁ m1 y h rfl
  have ms : ∀ {b}, b ∈ Finset.univ.image a ↔ b ∈ Set.range a := by simp
  choose! x x1 x2Impl powBoundInProof_2 powBoundInProof_8 using fun y (h : y ∈ X) => M.shift F D (ms.2 ⟨none, a0⟩) (add y).1
    (fun b m c n k => (add y).2 b (ms.1 m) c (ms.1 n) (ms.1 k)) h fun b v m n => ms.2 (bMemRange (M.existsFiniteDimensionalFinrank y h).toAddSubgroupIsOpenDifferentiableOn F D b v m n)
  have finsuppAntidiagIffDegree : ∀ᶠ y in (𝒰 : Filter G), ∀ i j, a i ≤ a j → ψ y (a i) ≤ ψ y (a j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h => h.eq_or_lt.elim
      (fun e => .of_forall fun y => e ▸ le_rfl) fun e =>
        ((signIdentity _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ e).eventually_ge_atTop 0).mono fun _ => sub_nonneg.1
  have valuationLePow : ∀ i, ∃ l, Tendsto (fun y => bs.repr (x y) i) (𝒰 : Filter G) (𝓝 l) := fun i => by
    refine ((isCompact_closedBall (0 : ℝ) (∑ b ∈ Finset.univ.image a, √(C' * matrixInProof_56 κ (θ y₁) y₁ y₁ * C))).ultrafilter_le_nhds'
      (𝒰.map fun y => bs.repr (x y) i) (Ultrafilter.mem_map.2 ?_)).imp fun _ => And.right
    refine (red.and (lo.and finsuppAntidiagIffDegree)).mono fun y ⟨h, l1, l2Impl⟩ => mem_closedBall_zero_iff.2 ?_
    obtain ⟨v, e, hvImpl⟩ := x2Impl y h.1
    simp only []
    rw [e, map_sum, Finsupp.finset_sum_apply]
    refine norm_sum_le_of_le _ fun b m => Real.abs_le_sqrt ?_
    obtain ⟨j, rfl⟩ := ms.1 m
    have := h.2.2.2 _ (C * Real.exp (ψ y (a j)) ^ 2) _ (by positivity) ((hvImpl (a j)).2.trans_eq (nu y h.1)) (fun k n =>
      matrixEqZero_47 F D (hvImpl _).1 (lt_of_not_ge fun u => n.not_ge ((l1 (some k)).trans (by
        have := (h.2.2.1.1 (some k)).le
        have := l2Impl _ _ u
        gcongr))) (submoduleMembership_8 k)) i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Real.exp_neg, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  choose l hl using valuationLePow
  have lim : Tendsto x 𝒰 (𝓝 (∑ i, l i • bs i)) := by
    simpa only [bs.sum_repr] using tendsto_finset_sum Finset.univ fun i _ => (hl i).smul_const (bs i)
  have inlInProof := red.mono fun y h => x1 y h.1
  refine ⟨a, ψ, x, _, M.cl.mem_of_tendsto lim inlInProof, F, D, tendsto_nhdsWithin_iff.2 ⟨lim, inlInProof⟩, a0, add, signIdentity,
    red.mono fun y h => ⟨(castIdentity _).2 ((powBoundInProof_2 y h.1 q (fun v => (q1Impl y h.1 h.2.1 v).1) q2Impl ((castIdentity y).1 h.2.1 ▸ q3Impl)).trans
      ((castIdentity y).1 h.2.1)), powBoundInProof_8 y h.1⟩, fun y h k r b v analyticAtGtPolynomial hvImpl h0 i => (q0 _).1 ?_⟩
  have P := M.existsFiniteDimensionalFinrank y h
  refine relNonneg_2 P.toAddSubgroupIsOpenDifferentiableOn F D P.fix (fun v => (q1Impl y h k v).1) q2Impl ((castIdentity y).1 k ▸ q3Impl) (s := Finset.univ)
    (b := fun o : Option (Fin r ⊕ Fin r) => o.elim 0 (Sum.elim b fun i => -b i))
    (v := fun o => o.elim (y - ∑ i, (v i + θ y (v i))) (Sum.elim v fun i => θ y (v i))) ?_
    (by simp [Fintype.sum_option, Finset.sum_add_distrib]) (Finset.mem_univ (some (Sum.inl i))) (hvImpl i).1.ne' ?_
  · rintro (_ | j | j)
    exacts [h0, (hvImpl j).2, matrixNegEqZeroMem P.toAddSubgroupIsOpenDifferentiableOn (hvImpl j).2]
  · rintro (_ | j | j) - n
    exacts [(hvImpl i).1.ne, fun e => n (analyticAtGtPolynomial.injective e ▸ rfl), ((neg_lt_zero.2 (hvImpl j).1).trans (hvImpl i).1).ne]

variable [T2Space G]
theorem rangeEqIdeal {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : SubmoduleMatrixCondition ρ φ₁) (zMod_4 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      ConstVarSaturationData (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∀ k, recInl ρ (U k)) ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ addSubgroupToAffine κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ addSubgroupToAffine κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ matrixInProof_56 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, signIdentity, existsNumberFieldFinrank, subalgebraInProof_46⟩ := M.existsSubmoduleDual bs 𝒰 c0 h0 sub inlEqMvPolynomial red
  have P := M.existsFiniteDimensionalFinrank x₀ m0
  obtain ⟨r, e, b, valuationLtOne_3, O, E, analyticAtGtPolynomial, hb, e0, id⟩ := M.fieldIdentity R F D (fun b φ v m => bBound.2 fun i n =>
    bBound.1 m i fun k => n (zMod_4 φ v i k)) m0
  obtain ⟨l1, l2Impl⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (existsNumberFieldFinrank.mono fun _ => And.left)
  have eSImpl := subalgebraInProof_46 x₀ m0 z0 r b e analyticAtGtPolynomial (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have triImpl := fun k => O.triImpl P E (σ k)
  have finsuppAntidiagIffDegree : Monotone fun k => ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have toFunFinsupp : ∀ k i, e i ∈ ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [jMemSubmoduleMatrix, O.frameIdentity_4, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨jMemSubmoduleMatrix.2 (triImpl k).top, sum_mem fun i _ => eSImpl i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  obtain ⟨B, hB⟩ := M.algebIdentity m0 (triImpl r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, triImpl r, fun P => E.maximalIdealIdentity_2 _, finsuppAntidiagIffDegree, ?_, rfl, fun k => (id k).2, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      continuousMatrixMem P two_pos ((triImpl (k + 1)).mvPolynomialIdentity P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [jMemSubmoduleMatrix, frameInProof.submoduleSubmodule, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, toFunFinsupp] at n
    exact n.false
  · simpa [t0.ne'] using sumMembership_19 (N := fun _ : Unit => t • N) (fun _ => (triImpl (k + 1)).up P (triImpl r) (finsuppAntidiagIffDegree h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, t3Impl⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ submoduleInProof_29 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ submoduleInProof_29 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, a4Impl⟩ := ((lim.eventually ((M.lt _ fun y h => matrixEqSubmodule (M.existsFiniteDimensionalFinrank y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨a4Impl, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have aevalMemSubmodule : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨bMemRange P.toAddSubgroupIsOpenDifferentiableOn F D _ _ (hb i).2.2 (hb i).2.1,
    bMemRange P.toAddSubgroupIsOpenDifferentiableOn F D _ _ (matrixNegEqZeroMem P.toAddSubgroupIsOpenDifferentiableOn (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have univPiFinset : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [t3Impl, t1.eventually existsNumberFieldFinrank] with q h1 h2 k i n
    refine ⟨M.subgroupInProof_5 _ _ ((id k).1 _ h1.1) _ ((toFunFinsupp k i).2 n), subalgebraInProof_46 _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) analyticAtGtPolynomial
      (fun i => ⟨(hb i).1, M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.mapAddMapSmulEq] using M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) e0
  have ltOfLeOfNeSubAddCancel := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (signIdentity _ (aevalMemSubmodule _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (signIdentity _ (aevalMemSubmodule _).1 _ (aevalMemSubmodule i).1 (analyticAtGtPolynomial h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => univPiFinset.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.valueNeZero_15, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, t1.eventually existsNumberFieldFinrank, t1.eventually (l1.eventually hO), t1.eventually l2Impl]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 h6Impl
  have k := M.matrixEqExp q.2 _ _ _ (M.mulIdentityCard x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) valuationLtOne_3 fun i => Real.exp_pos _)
  refine ⟨_, h5, h6Impl, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) e0)
  have u1 := fun i => g2 _ _ (M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) (hb i).2.2)
  have primrecGtUnpair := fun i => g2 _ _ (M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) (matrixNegEqZeroMem P.toAddSubgroupIsOpenDifferentiableOn (hb i).2.2))
  have primrecSucc : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (aevalMemSubmodule i).1 _ (aevalMemSubmodule i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, primrecGtUnpair, primrecSucc, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end SubmoduleMvPolynomialCondition

theorem ConstVarSaturationData.evalIffAeval {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} {E w h : G} (P : SubfieldIntermediateFieldCondition κ θ y p) (T : ConstVarSaturationData θ y E w)
    (e : h = (2 : ℝ)⁻¹ • w)
    (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) :
    θ h = -h ∧ ⁅h, ⁅h, ⁅h, y⁆⁆⁆ = ⁅h, y⁆ ∧ (∀ v, ⁅h, v⁆ = v ↔ v ∈ ev w 2) ∧
      ∀ v : G, ⁅h, ⁅h, ⁅h, (4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v⁆⁆ - ((4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v)⁆ = 0 := by
  subst e
  refine ⟨by rw [map_smul, T.existsCharZeroIsAlgClosed P, smul_neg], ?_, fun v => by rw [jMemSubmoduleMatrix, smul_lie, inv_smul_eq_iff₀ two_ne_zero],
    fun v => f (LinearMap.ker (ad ((2 : ℝ)⁻¹ • w) * (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w) - 1) *
      ((4 : ℝ) • (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w)) - 1))) (fun c x a b => ?_) trivial⟩
  · have := T.mid
    rw [lie_sub, sub_eq_zero] at this
    simp only [smul_lie, lie_smul, this, lie_add, T.top, P.lieNegLieEq (T.existsCharZeroIsAlgClosed P) T.top]
    module
  · simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, smul_lie, lie_smul, lie_sub, b]
    linear_combination (norm := module) a • (8 : ℝ)⁻¹ • x

end PureShimura.N.A
