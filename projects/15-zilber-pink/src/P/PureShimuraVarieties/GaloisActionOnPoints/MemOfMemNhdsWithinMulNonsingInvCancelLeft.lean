import P.PureShimuraVarieties.GaloisActionOnPoints.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.EqLocusMemConsSelfTheory
open Matrix Filter Topology PureShimura.L Polynomial
variable {D : Dt} {K : Type} [CommRing K] {g h p r r' η : FlipCondition D.n K}

theorem prodMembership_22 {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, oneMemPow, powBoundInProof⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 oneMemPow, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (powBoundInProof w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem tendstoGtCoeff (a : FlipCondition D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem isUnitInProof_9 (a : N.IsUnitCondition D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem endMulApply (a : N.IsUnitCondition D g) (b : N.IsUnitCondition D h) : N.IsUnitCondition D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, MvPolynomialIsHomogeneousCondition.mul a.2 b.2⟩
theorem isUnitNonsingInvDetIsUnit (a : N.IsUnitCondition D g) : N.IsUnitCondition D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (isUnitInProof_9 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem mulIdentity_296 (a : N.IsUnitCondition D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (isUnitInProof_9 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem mapMatrixInProof_5 {S : Type} [CommRing S] (f : K →+* S) (a : N.IsUnitCondition D g) : N.IsUnitCondition D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((isUnitInProof_9 a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ matrixInProof_14 D.L S)
    (LinearMap.mulRight S _ ∘ₗ matrixInProof_14 D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [mapMatrixIdentity, ← algebraMapIdentity_2, ← algebraMapIdentity_2, ← map_mul, a.2, map_mul]⟩
theorem isUnitNeZero (el : IsAlgebraicSubDepCondition) {g : FlipCondition D.n ℚ} (a : SubsemiringDepSubringCondition D g) : N.IsUnitCondition D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : FlipCondition D.n ℚ} {x : MatrixMvPolynomialCondition D.n ℚ} {x' : MatrixMvPolynomialCondition D.n K}
theorem aevalIdentity_349 (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := mNePolynomial (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : FlipCondition D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def submoduleResidueField (p : FlipCondition D.n K) (α : FlipCondition D.n ℚ) (x : MatrixMvPolynomialCondition D.n ℚ) (r : FlipCondition D.n K) (x' : MatrixMvPolynomialCondition D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem submoduleResidueField.conj (ce : subalgebraMatrix p) (a : N.IsUnitCondition D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : submoduleResidueField p α x r x') : submoduleResidueField p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (isUnitInProof_9 a).mul_right_cancel (by
    rw [e, (h P).1 q, aevalIdentity_349 h0 ce.id (ce.mvPolynomialNeAeval (sMembership_5 _)) (ce.mvPolynomialNeAeval (sMembership_5 _)) k]), fun q => (isUnitInProof_9 a).mul_right_cancel (by
    rw [← k, (h P).2 q, aevalIdentity_349 h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem submoduleResidueField.self (ce : subalgebraMatrix p) (c : p * mvPolynomialInProof_5 K α = mvPolynomialInProof_5 K α * p) : submoduleResidueField p α x (p * mvPolynomialInProof_5 K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← mvPolynomialEqAlgebraMap_5, aeval_algHom_apply, ← q], fun q => by
    have := aevalIdentity_349 (η := 1) (r' := p * mvPolynomialInProof_5 K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, mvPolynomialEqAlgebraMap_5] at this⟩

theorem isPrimitiveRootIdentity (el : IsAlgebraicSubDepCondition) (mapDomainEqDegree : InjectiveSubringMonomialCondition) (fx : CharZeroIsAlgClosedCondition) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : FlipCondition D.n F} {V c U}
    (t : D.valuationPrimes V D.y₀) (s : D.submoduleSubmodule V D.y₀ = D.X) (ce : subalgebraMatrix π)
    (coeffIffRange : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (MatrixMvPolynomialCondition D.n ℚ)))) (cm : D.FiniteDimensionalStarCondition c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, SubsemiringDepSubringCondition D g → mvPolynomialInProof_5 K g * p = p * mvPolynomialInProof_5 K g) (ℰ : Set (FlipCondition D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : FlipCondition D.n ℚ → FlipCondition D.n K)
    (h : ∀ g, SubsemiringDepSubringCondition D g → matrixInProof_4 g *ᵥ c ∈ U → N.IsUnitCondition D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', SubsemiringDepSubringCondition D g' → matrixInProof_4 g' *ᵥ c ∈ U → matrixInProof_4 (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, matrixInProof_4 g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * mvPolynomialInProof_5 F g).trace) ∧
        ∀ x, AnalyticOnNhdBallMapsToKroneckerData D g q x → ∃ x', submoduleResidueField p g x (p * ρ g) x') :
    ∃ u, N.IsUnitCondition D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, SubsemiringDepSubringCondition D g → U ∈ 𝓝[D.X] (matrixInProof_4 g *ᵥ c) → ρ g * u * p = u * mvPolynomialInProof_5 K g * p := by
  subst hp
  have T := mapDomainEqDegree D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, coeffIffRange x⟩) c cm.1
  have toXInProof := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := toXInProof.id
  have aevalMemSubmodule : ∀ g, SubsemiringDepSubringCondition D g → AutomorphicForms.StarCastGtCondition D (matrixInProof_4 g) := fun g a => ((el D).2.1 g a).2.1
  have idealIdentity : ∀ {g g'}, SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D g' → SubsemiringDepSubringCondition D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : SubsemiringDepSubringCondition D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show algebraMapIffMul (1 : memPts D.n) = 1 from idealIdentityEqOne] at this
  have nb : ∀ a : FlipCondition D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, mulLePow⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := prodMembership_22 (3 * D.n ^ 2 + 1) _ (((tendstoGtCoeff (matrixInProof_4 δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have cUImpl : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (FlipCondition D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, AnalyticOnNhdBallMapsToKroneckerData D α y x) ∧ matrixInProof_4 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → SubsemiringDepSubringCondition D w.prod ∧
      matrixInProof_4 w.prod *ᵥ c ∈ U ∧ matrixInProof_4 (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, matrixInProof_4 (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : SubsemiringDepSubringCondition D w.prod := List.prod_induction (SubsemiringDepSubringCondition D) (fun _ _ => idealIdentity) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := powBoundInProof (w.map matrixInProof_4) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map matrixInProof_4).prod = matrixInProof_4 w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← mulIdentity_4] at this
    exact ⟨b, this.2 ((aevalMemSubmodule _ b).2 c cm.1), this.1.2 ((aevalMemSubmodule _ (idealIdentity d2 b)).2 c cm.1),
      (this.1.1 (aevalMemSubmodule _ (idealIdentity d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have uniformPointsIffValuationSubring : ∀ α, (∃ y ∈ U, ∃ x, AnalyticOnNhdBallMapsToKroneckerData D α y x) ∧ matrixInProof_4 α ∈ O → SubsemiringDepSubringCondition D α ∧ matrixInProof_4 α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have IsOpenConvexCondition : ∀ w : List (FlipCondition D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, AnalyticOnNhdBallMapsToKroneckerData D α y x) ∧ matrixInProof_4 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : FlipCondition D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((isUnitInProof_9 (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := uniformPointsIffValuationSubring α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4⟩ := (T U hU O oneMemPow).2 ℰ δ (ρ δ) (fun α => p * ρ α) (isUnitInProof_9 (isUnitNeZero el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) mulLePow) nd
    (fun α a y hy x e => ((h α (uniformPointsIffValuationSubring α a).1 (uniformPointsIffValuationSubring α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨b1Impl, b2Impl, b3Impl, q, b4Impl, pointSubmoduleLePow⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, IsOpenConvexCondition w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ cUImpl)).2.2.1 _ b1Impl b2Impl b3Impl]
      exact ((h _ (idealIdentity d2 b1Impl) b3Impl).2.2.2 q b4Impl pointSubmoduleLePow).1 ε m
  refine ⟨u, u1, primrecGtUnpair, wittVector, fun g a m => ?_⟩
  have hMemOfMemNhdsWithinIdentity := mem_of_mem_nhdsWithin ((aevalMemSubmodule g a).2 c cm.1) m
  obtain ⟨r1, r2, addBound, -⟩ := h g a hMemOfMemNhdsWithinIdentity
  have elimMono := isUnitNeZero el a
  have v := endMulApply u1 (mapMatrixInProof_5 (algebraMap ℚ K) elimMono)
  change N.IsUnitCondition D (u * mvPolynomialInProof_5 K g) at v
  have vp : u * mvPolynomialInProof_5 K g * p = p * (u * mvPolynomialInProof_5 K g) := by rw [mul_assoc, gp g a, ← mul_assoc, primrecGtUnpair, mul_assoc]
  have := (T (U ∩ (matrixInProof_4 g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (aevalMemSubmodule g a).2) m)) _ (inter_mem oneMemPow ((((tendstoGtCoeff (matrixInProof_4 g)).mul_const (matrixInProof_4 g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← mulIdentity_4, mul_nonsing_inv _ elimMono.1, matrixEqOne])).and ((tendstoGtCoeff (matrixInProof_4 g)).eventually (nb _ m))))).1 ((u * mvPolynomialInProof_5 K g)⁻¹ * (ρ g * u))
    (endMulApply (isUnitNonsingInvDetIsUnit v) (endMulApply r1 u1)) (fun α ⟨⟨y, ⟨y1Impl, y2⟩, x, e⟩, k1Impl, k2Impl, k3⟩ => (isUnitInProof_9 v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, AnalyticOnNhdBallMapsToKroneckerData D α y x) ∧ matrixInProof_4 α ∈ O := ⟨⟨y, y1Impl, x, e⟩, k1Impl⟩
      have prodEqMul : (∃ y ∈ U, ∃ x, AnalyticOnNhdBallMapsToKroneckerData D (g * α * g⁻¹) y x) ∧ matrixInProof_4 (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [mulIdentity_4, mulIdentity_4]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) elimMono.1
      rw [← mulIdentity_4] at k3
      replace k3 := k3 ((aevalMemSubmodule _ (idealIdentity a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * mvPolynomialInProof_5 K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * mvPolynomialInProof_5 K (g * α * g⁻¹) := u4 _ prodEqMul
      obtain ⟨-, s2, s3Impl, -⟩ := h _ (uniformPointsIffValuationSubring _ prodEqMul).1 (uniformPointsIffValuationSubring _ prodEqMul).2
      have e3Impl := s3Impl g a hMemOfMemNhdsWithinIdentity (e0.symm ▸ k3)
      rw [e0, addBound α e.1 (uniformPointsIffValuationSubring α m1).2 k3] at e3Impl
      have e4 : u * mvPolynomialInProof_5 K g * (p * mvPolynomialInProof_5 K α) = p * ρ (g * α * g⁻¹) * (u * mvPolynomialInProof_5 K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * mvPolynomialInProof_5 K α)) = _ * (p * mvPolynomialInProof_5 K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * mvPolynomialInProof_5 K g), e4, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (uniformPointsIffValuationSubring α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, e3Impl, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, primrecGtUnpair, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, mulIdentity_296 v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * mvPolynomialInProof_5 K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end PureShimura.GaloisActionOnPoints.EqLocusMemConsSelfTheory
