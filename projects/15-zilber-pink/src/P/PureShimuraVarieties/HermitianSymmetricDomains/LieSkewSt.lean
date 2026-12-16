import P.PureShimuraVarieties.HermitianSymmetricDomains.LieSumLieAdd

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure SubmoduleMatrixCondition {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  addBound : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def recInl {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem pMembership_22 {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace SubmoduleMatrixCondition
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : SubmoduleMatrixCondition ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem idealInclusion : MvPolynomialSubringCondition (recInl ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => pMembership_22 _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => cenIff.2 fun s m => ?_,
    fun S a φ => pMembership_22 _ fun s => pMembership_22 _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, cenIff.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ submoduleInProof_324 S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem oneLtLog (h : ∀ b, recInl ρ (W b)) (s : InjInjectivePadicValNatData W H) : InjInjectivePadicValNatData W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.addBound,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem mulEqDiagonal_2 (F : dualNumber W) (s : InjInjectivePadicValNatData W (ρ φ₁ H)) (c : ℝ) : recInl ρ (ev (ρ φ₁ H) c) := fun φ x m => jMemSubmoduleMatrix.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.asIdealEqP s n (jMemSubmoduleMatrix.1 m)
  rw [← R.r2, jMemSubmoduleMatrix.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem idealIdentity_3 [FiniteDimensional ℝ G] (F : dualNumber W) (h : ∀ b, recInl ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : frameInProof e f) {l : Fin r → ℝ}
    (analyticAtInProof : ∀ i, 0 < l i) (analyticAtGtPolynomial : StrictAnti l) (s : InjInjectivePadicValNatData W (frameInProof.mvPowerSeriesDvdDiagonal e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, SubalgebraInsertCondition z (ev (frameInProof.submoduleSubmodule e f t) 2)) ∧ recInl ρ (ev (frameInProof.submoduleSubmodule e f t) 2) := by
  have st : ∀ z ∈ W 0, SubalgebraInsertCondition z (ev (frameInProof.submoduleSubmodule e f t) 2) := fun z => E.adjoinLeSubmodule analyticAtInProof (fun i a j b => analyticAtGtPolynomial (up i a j b))
    (fun i => F.subgroupInProof_5 (F.finsuppStrictBound s (E.valueEqZero_487 l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.asIdealEqP s n k
      exact_mod_cast (q 0).1 m
  have s' := R.oneLtLog h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.totalDegreeEqAeval analyticAtInProof analyticAtGtPolynomial (R.idealInclusion.map u h1) (fun c => by
    convert R.mulEqDiagonal_2 F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, jMemSubmoduleMatrix, jMemSubmoduleMatrix, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.finsuppStrictBound s (lie_self _))) (st _ (F.finsuppStrictBound s' (lie_self _))) ▸ this⟩
end SubmoduleMatrixCondition

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def MulNeZeroMapMulCondition (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => matrixInProof_56 κ θ ⁅pImpl y N, u⁆ u, fun a b => by
  simp only [pImpl, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [pImpl, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem addMembership_30 (h : N ∈ addSubgroupToAffine κ θ y w a) (h' : N' ∈ addSubgroupToAffine κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ addSubgroupToAffine κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ MulNeZeroMapMulCondition κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem sumMembership_19 {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ addSubgroupToAffine κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ addSubgroupToAffine κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ MulNeZeroMapMulCondition κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((MulNeZeroMapMulCondition κ θ y u).map_smul _ _).symm⟩
theorem nMembership_7 (C : AddSubgroupIsOpenDifferentiableOn κ θ) (a0 : 0 ≤ a) (h : N ∈ addSubgroupToAffine κ θ y w a) : N ∈ addSubgroupToAffine κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.valueNonneg_12 u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure SubmoduleMvPolynomialCondition (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  existsFiniteDimensionalFinrank : ∀ y ∈ X, SubfieldIntermediateFieldCondition κ (θ y) y (p y)
  polynomialMvPolynomial : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅prodMemF e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  mulIdentityCard : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  mulEqDiagonal_2 : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  subgroupInProof_5 : ∀ Z S, SubalgebraInsertCondition Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  matrixEqExp : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace SubmoduleMvPolynomialCondition
variable (M : SubmoduleMvPolynomialCondition κ θ ex X p T)
include M
theorem mapAddMapSmulEq (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.polynomialMvPolynomial, map_add, map_smul, M.lie]
theorem xMembership_11 (Z y u v : G) : matrixInProof_56 κ (θ (ex Z y)) (ex Z u) (ex Z v) = matrixInProof_56 κ (θ y) u v := by
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, M.mapAddMapSmulEq, M.iso]
theorem valueNeZero_15 (v : G) : ex 0 v = v := by simpa using M.mulEqDiagonal_2 0 0 v (by simp)
theorem subgroupMemComapMem (st : ∀ b, SubalgebraInsertCondition Z (W b)) {b : ℤ} {x : G} (h : x ∈ grImpl W (θ y) b) : ex Z x ∈ grImpl W (θ (ex Z y)) b :=
  ⟨M.subgroupInProof_5 _ _ (st _) _ h.1, mem_comap.2 (M.mapAddMapSmulEq Z y x ▸ M.subgroupInProof_5 _ _ (st _) _ h.2)⟩
end SubmoduleMvPolynomialCondition

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem continuousGt_24 (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem isClosedInProof_16 {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (addSubgroupToAffine κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * matrixInProof_56 κ θ u u ≤ MulNeZeroMapMulCondition κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem continuousMatrixMem {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : SubfieldIntermediateFieldCondition κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ addSubgroupToAffine κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ addSubgroupToAffine κ θ y w 0 := by
  have : Continuous fun N' => 16 * (matrixInProof_56 κ θ (N' - N) (N' - N) * matrixInProof_56 κ θ y y) :=
    continuous_const.mul (((continuousGt_24 _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact nMembership_7 P.toAddSubgroupIsOpenDifferentiableOn (half_pos c0).le (matrixSmulLieMem P c0 h m d)

namespace SubmoduleMvPolynomialCondition
variable (M : SubmoduleMvPolynomialCondition κ θ ex X p T) (hy : y ∈ X) (subringInProof_7 : ConstVarSaturationData (θ y) y E w)
include M hy subringInProof_7
theorem coneImpl (st : SubalgebraInsertCondition Z (ev w 2)) (h : N ∈ addSubgroupToAffine κ (θ y) y w 0) : ex Z N ∈ addSubgroupToAffine κ (θ y) y w 0 := by
  have P := M.existsFiniteDimensionalFinrank y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.subgroupInProof_5 _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ addSubgroupToAffine κ (θ y) y w c → ex Z N ∈ addSubgroupToAffine κ (θ y) y w 0 := fun N c c0 h => by
    have addBound_2 : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ addSubgroupToAffine κ (θ y) y w 0} := ⟨isClosedInProof_16.preimage addBound_2, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := subringInProof_7.valuationBound_6 P ht fun u m => by
        obtain ⟨v, q⟩ := subringInProof_7.jjImpl P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((addBound_2.tendsto t).eventually (continuousMatrixMem P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.valueNeZero_15] using nMembership_7 P.toAddSubgroupIsOpenDifferentiableOn c0.le h⟩).ge (Set.mem_univ 1)
  have addBound_2 : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact isClosedInProof_16.mem_of_tendsto (b := 𝓝[>] 0) ((addBound_2.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (addMembership_30 h (subringInProof_7.mvPolynomialIdentity P) q.le))

theorem algebIdentity (F : dualNumber W) (D : Dual κ W) (st : ∀ z ∈ W 0, SubalgebraInsertCondition z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ addSubgroupToAffine κ (θ y) y w 0,
    ∃ y', T N x y' ∧ matrixInProof_56 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.existsFiniteDimensionalFinrank y hy
  refine ⟨2 * matrixInProof_56 κ (θ y) (y - θ y E) (y - θ y E) + 2 * matrixInProof_56 κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => matrixEqSubmodule (M.existsFiniteDimensionalFinrank y h) F D).2 (fun x => ∀ N ∈ addSubgroupToAffine κ (θ y) y w 0, ∃ y', T N x y' ∧
      matrixInProof_56 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.coneImpl hy subringInProof_7 (st _ (neg_mem m)) k)
    have := M.matrixEqExp Z _ _ _ a
    rw [← M.xMembership_11 Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, valuationLtOne_3, -, a1, a2, a3, -, -, a4Impl⟩ := subringInProof_7.split P le_rfl k
    refine ⟨_, a3 ▸ M.mulIdentityCard y hy r e t valuationLtOne_3 fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.matrixIdentity_166] at a4Impl
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at a4Impl ⊢
    generalize y - θ y E = u
    have := P.valueNonneg_12 (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end SubmoduleMvPolynomialCondition

end PureShimura.N.A
