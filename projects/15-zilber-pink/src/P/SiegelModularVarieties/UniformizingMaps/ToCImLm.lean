import P.SiegelModularVarieties.UniformizingMaps.TriIntegralBound
import P.SiegelModularVarieties.UniformizingMaps.AddBoundSubmodule
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem subGt_5 {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R)
    (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (S c d : subalgebraInProof_3 r R) :
    (detEqFromCols a v v' S c d).map f = detEqFromCols (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  simp only [detEqFromCols, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem toCEqOne : OptimalSubvarieties.toC (1 : matrixSymplecticGroup g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem toCEqMulMembership (v : subringInProof_9 g r ℚ) (s : subalgebraInProof_3 r ℚ) : OptimalSubvarieties.toC (mulMembership 1 v s) = mulMembership 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    mulIdentity_788 (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : subalgebraInProof_3 r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (subGt_5 (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [mulMembership, o, ← h, ← castIdentity_3, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact toCEqOne
  · ext i j; simp
  · ext i j; simp
theorem toCEqCastMatrix {G : ℕ} (γ : submoduleAddSubmonoid G) : OptimalSubvarieties.toC (derivationInProof γ.1) = castMatrix ℂ γ := by ext i j; simp [OptimalSubvarieties.toC, derivationInProof, castMatrix]

structure frameInProof (α α' : matrixSymplecticGroup (g + r) ℚ) : Prop where
  natDegreeEqEval : mapMatrixIdentity_2 α
  mul : α * α' = 1
  conj : ∀ t a x (S : subalgebraInProof_3 r ℂ), SubringIsHomogeneousOneData a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    OptimalSubvarieties.toC α * analyticAtIdentity t a x S * OptimalSubvarieties.toC α' = analyticAtIdentity t a x' S'
theorem finrankIdentity (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (v : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm) : frameInProof (mulMembership 1 v s) (mulMembership 1 (-v) (-s)) := by
  obtain ⟨k1Impl, k2Impl, k3⟩ := (prodEqMul g r).1 ℚ
  have h : mulMembership 1 v s * mulMembership 1 (-v) (-s) = 1 := by
    rw [(k3 1 (one_mem _) v s).2.1, ← subringSubalgebraIdentity, Matrix.one_mul, Matrix.one_mul, map_neg, subringSubalgebraIdentity, valueEqZero_72,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, k2Impl]
  refine ⟨(k1Impl _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [toCEqMulMembership v s, ((((prodEqMul g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← toCEqMulMembership, Matrix.mul_assoc, ← toCIdentity,
      h, toCEqOne, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (isSymmInProof_2 m1 _ _)).sub ((isSymmInProof_2 m1 _ _).smul _)).add ((hs.map _).smul _)
theorem existsFrameMulMembership (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (v : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm) :
    ∃ α', frameInProof (mulMembership 1 v s) α' ∧ frameInProof α' (mulMembership 1 v s) :=
  ⟨_, finrankIdentity m1 prodEqMul v hs, by simpa only [neg_neg] using finrankIdentity m1 prodEqMul (-v) hs.neg⟩
theorem frameInProof.algebraMapEqPolynomial {α α' : matrixSymplecticGroup (g + r) ℚ} (h : frameInProof α α') : OptimalSubvarieties.toC α * OptimalSubvarieties.toC α' = 1 := by rw [← toCIdentity, h.mul, toCEqOne]
def cjImpl {K : Type} [Field K] (a a' : matrixSymplecticGroup g K) : matrixSymplecticGroup g K →ₗ[K] matrixSymplecticGroup g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem starRingEndIdentity_2 {K : Type} [Field K] (a a' y : matrixSymplecticGroup g K) : cjImpl a a' y = a * y * a' := rfl
theorem mulIdentity_51 {K : Type} [Field K] {a a' : matrixSymplecticGroup g K} (h : a' * a = 1) (y z : matrixSymplecticGroup g K) :
    cjImpl a a' (y * z) = cjImpl a a' y * cjImpl a a' z := by
  simp only [starRingEndIdentity_2, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem zIdentity_13 {K : Type} [Field K] {a a' : matrixSymplecticGroup g K} (h : a * a' = 1) (y : matrixSymplecticGroup g K) : cjImpl a a' (cjImpl a' a y) = y := by
  simp only [starRingEndIdentity_2, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem toCIdentity_18 (a a' y : matrixSymplecticGroup g ℚ) : OptimalSubvarieties.toC (cjImpl a a' y) = cjImpl (OptimalSubvarieties.toC a) (OptimalSubvarieties.toC a') (OptimalSubvarieties.toC y) := by
  rw [starRingEndIdentity_2, starRingEndIdentity_2, toCIdentity, toCIdentity]

theorem toCMemV (m1 : SubringSubalgebraCondition) {Γ : Subgroup (submoduleAddSubmonoid (g + r))} {A : matrixSymplecticGroup (g + r) ℚ} (h : DerivationSubgroupCondition Γ A) (V : Submodule ℂ (matrixSymplecticGroup (g + r) ℂ))
    {t : ℂ} {a : matrixSymplecticGroup g ℂ} {v : subringInProof_9 g r ℂ} {S : subalgebraInProof_3 r ℂ} (ha : SubringIsHomogeneousOneData a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, castMatrixMatrix ℂ γ (analyticAtIdentity t a v S) - analyticAtIdentity t a v S ∈ V) : OptimalSubvarieties.toC A * analyticAtIdentity t a v S - analyticAtIdentity t a v S * OptimalSubvarieties.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := yMemW_2 (LinearMap.eqLocus (LinearMap.mulLeft ℂ (OptimalSubvarieties.toC A) - LinearMap.mulRight ℂ (OptimalSubvarieties.toC A))
    (∑ i, (c i : ℂ) • (cjImpl (castMatrix ℂ (γ i)) (castMatrix ℂ (γ i)⁻¹) - LinearMap.id))) (analyticAtIdentity t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, mapMatrixIdentity_5 l.toAddMonoidHom ha, hS.map _,
        mulIdentitySurjectiveEq l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : matrixSymplecticGroup (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = OptimalSubvarieties.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, toCIdentity_3, toCIdentity, toCEqCastMatrix, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem adjoinEqTop_3 : IsWeightedHomogeneousCondition_2 := by
  intro m1 prodEqMul modelInProof modelInProof_3 subringCondition_11 g r B Γ 𝔩 𝔫 H M hH boundedDegreeGBound hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, triImpl, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := existsFrameMulMembership m1 prodEqMul v₀ hs
  generalize mulMembership 1 v₀ s₀ = α at *
  have hcomapImpl : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ cjImpl α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have submoduleMatrix_8 : numberFieldHeight α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [hcomapImpl, Matrix.inv_eq_right_inv F'.mul, ← starRingEndIdentity_2, zIdentity_13 F.mul]
  have hm : T ∈ detEqUniv g r := (M.inlEqMvPolynomial T hT).1.1
  obtain ⟨d1, -, -, k⟩ := modelInProof g r T hm
  obtain ⟨k1Impl, k2Impl, -⟩ := k α' F'.natDegreeEqEval
  obtain ⟨x, hx, e⟩ := subringCondition_11 g r 𝔫 B₁ L (castToBlocks α' T) (H.comap (cjImpl (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α'))) triImpl
    ((((modelInProof_3 g r α' F'.natDegreeEqEval).2.2.2 _ _ submoduleMatrix_8).2.2 T hm).1 (M.inlEqMvPolynomial T hT).1) M.perfectFieldResidueField
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, mulIdentity_51 F'.algebraMapEqPolynomial, mulIdentity_51 F'.algebraMapEqPolynomial]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, h6Impl⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← h6Impl, ← h3, ← starRingEndIdentity_2, zIdentity_13 F'.algebraMapEqPolynomial], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, h6Impl⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, cjImpl (OptimalSubvarieties.toC α') (OptimalSubvarieties.toC α) x ∈ H.comap (cjImpl (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, zIdentity_13 F.algebraMapEqPolynomial]
      have h8Impl := toCMemV m1 (M.span _ ((hcomapImpl X).1 hX)) (V.comap (cjImpl (OptimalSubvarieties.toC α') (OptimalSubvarieties.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => boundedDegreeGBound γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, mulIdentity_51 F.algebraMapEqPolynomial, mulIdentity_51 F.algebraMapEqPolynomial]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, mulIdentity_51 F.algebraMapEqPolynomial, mulIdentity_51 F.algebraMapEqPolynomial, ← h6Impl, ← starRingEndIdentity_2, zIdentity_13 F'.algebraMapEqPolynomial]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, mulIdentity_51 F.algebraMapEqPolynomial, mulIdentity_51 F.algebraMapEqPolynomial, ← h6Impl, ← starRingEndIdentity_2, toCIdentity_18, zIdentity_13 F'.algebraMapEqPolynomial,
        zIdentity_13 F'.algebraMapEqPolynomial] at h8Impl)
    (cjImpl α' α A) ((hcomapImpl _).2 (by rwa [zIdentity_13 F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← evalIdentity_16, iffMinpolyRootSet (modelInProof g r _ k1Impl).1, k2Impl, Matrix.inv_eq_right_inv F'.algebraMapEqPolynomial, ← starRingEndIdentity_2 (OptimalSubvarieties.toC α'),
    toCIdentity_18] at e
  have h1 := congrArg (cjImpl (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α')) e
  have o : cjImpl (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') 1 = 1 := by rw [starRingEndIdentity_2, Matrix.mul_one, F.algebraMapEqPolynomial]
  rw [mulIdentity_51 F'.algebraMapEqPolynomial, mulIdentity_51 F'.algebraMapEqPolynomial, map_sub, map_sub, map_add, map_smul, o, zIdentity_13 F.algebraMapEqPolynomial, zIdentity_13 F.algebraMapEqPolynomial,
    map_zero] at h1
  rwa [← sub_eq_zero, ← evalIdentity_16, iffMinpolyRootSet d1]

theorem isSymmEqMatrix_2 (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    ∃ v S, S.IsSymm ∧ grImpl T = analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((isSymmInProof_2 m1 _ _).map _).smul _), (modelInProof g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem triShape : LieMvPolynomialCondition_6 := by
  intro l2Impl _ _ m1 prodEqMul modelInProof _ _ g r B Γ 𝔩 𝔫 M T hT lieInProof_138 hB
  obtain ⟨v₀, s₀, B₁, L, hs, triImpl, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := existsFrameMulMembership m1 prodEqMul v₀ hs
  generalize mulMembership 1 v₀ s₀ = α at *
  have hcomapImpl : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ cjImpl α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ detEqUniv g r := fun T hT => (M.inlEqMvPolynomial T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, cjImpl (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') (analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) v S) = grImpl T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := isSymmEqMatrix_2 m1 modelInProof (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (matrixInProof_492 (τ := rankLeMinpoly T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← starRingEndIdentity_2, zIdentity_13 F.algebraMapEqPolynomial, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, cjImpl (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') (analyticAtIdentity 0 a v S) ∈ OptimalSubvarieties.integralBound 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      cjImpl α α' (analyticAtIdentity 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := integralBoundBound h l
    have h2 : (analyticAtIdentity 0 a v S).map l = analyticAtIdentity (l 0) (a.map l) (v.map l) (S.map l) := mulIdentitySurjectiveEq l.toAddMonoidHom 0 a v S
    rwa [starRingEndIdentity_2, OptimalSubvarieties.toC, OptimalSubvarieties.toC, mulIdentity_508, mulIdentity_495, h2, map_zero] at h1
  have hbrImpl : ∀ A ∈ 𝔩, OptimalSubvarieties.toC A * grImpl T - grImpl T * OptimalSubvarieties.toC A ∈ OptimalSubvarieties.integralBound lieInProof_138 := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := isSymmEqMatrix_2 m1 modelInProof (hm T hT)
    rw [h2]
    refine toCMemV m1 (M.span A hA) _ (matrixInProof_492 (τ := rankLeMinpoly T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.intermediateFieldAlgebraicNumbers γ hγ).2.1 T hT)).2
    rwa [(l2Impl _).1, ((modelInProof g r T (hm T hT)).2.2.2 _ ((prodEqMul g r).2.2.1 γ (M.intermediateFieldAlgebraicNumbers γ hγ).1).1).2.1, toCEqCastMatrix, castMatrixIdentity_2,
      h2] at h3
  obtain ⟨l, hl⟩ := qIdentity_11
  obtain ⟨v₁, S₁, hG1Impl⟩ := hG T hT
  have hJImpl : SubringIsHomogeneousOneData (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) := matrixInProof_492 (τ := rankLeMinpoly T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ cjImpl α α' (analyticAtIdentity 0 0 v S') ∈ lieInProof_138 := by
    intro v hvImpl S hS
    have hA := (hcomapImpl _).1 ((iffSrc m1 triImpl _).2 ⟨0, 𝔫.zero_mem, v, hvImpl, S, hS, rfl⟩)
    have h1 := hbrImpl _ hA
    have h2 := (OptimalSubvarieties.integralBound 𝔩).neg_mem ((M.inlEqMvPolynomial T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← hG1Impl, toCIdentity_18, ← mulIdentity_51 F'.algebraMapEqPolynomial, ← mulIdentity_51 F'.algebraMapEqPolynomial, ← map_sub, toCIdentity_15, toCEqZero, mulEqAdd_4 m1 filterUpwardsEventuallyGeAtTopGt hJImpl,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← matrixEqCast_4, ← matrixIdentity_25]
      ext i j
      simp [matrixInProof_12, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (iffSrc m1 triImpl _).1 ((hcomapImpl _).2 h4)
    refine ⟨_, fun h0 => ?_, (bIdentity_2 m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, valueEqZero_732, valueEqZero_209]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, cjImpl α α' (analyticAtIdentity 0 0 0 S) ∈ lieInProof_138 := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, cjImpl α α' (analyticAtIdentity 0 0 v S) ∈ lieInProof_138 := fun v hvImpl S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v hvImpl S hS
    have h3 := lieInProof_138.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, addIdentity_33 m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { submoduleInProof_150 g ℚ ⊓ lieInProof_138.toSubmodule.comap (cjImpl α α' ∘ₗ subringSubalgebra_2 m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : cjImpl α α' (analyticAtIdentity 0 x 0 0) * cjImpl α α' (analyticAtIdentity 0 y 0 0) - cjImpl α α' (analyticAtIdentity 0 y 0 0) * cjImpl α α' (analyticAtIdentity 0 x 0 0) ∈ lieInProof_138 :=
          lieInProof_138.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← mulIdentity_51 F'.mul, ← mulIdentity_51 F'.mul, ← map_sub, mulIdentity_430 m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, valueEqZero_73] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => yMemW_2 _ _ fun l' => by
    refine aevalIdentityIff (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (OptimalSubvarieties.integralBound lieInProof_138).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.inlEqMvPolynomial T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, existsAevalCompAevalApply m1, sub_self, ← matrixIdentity_98] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, hvImpl, S, hS, h5⟩ := (iffSrc m1 triImpl _).1 ((hcomapImpl _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have h6Impl : (ofRealIdentity (rankLeMinpoly T₂) - ofRealIdentity (rankLeMinpoly T₁)).map l' = a := (bIdentity_2 m1 h5).1
    rw [h5] at h3
    have h7 := lieInProof_138.sub_mem h3 (hV v hvImpl S hS)
    rw [← map_sub, existsAevalCompAevalApply m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [h6Impl]
    exact ⟨triImpl.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, hvImpl, S, hS, e⟩ := (iffSrc m1 triImpl _).1 ((hcomapImpl (cjImpl α' α A)).2 (by rwa [zIdentity_13 F.mul]))
  have h1 : cjImpl α α' (analyticAtIdentity 0 a 0 0) ∈ lieInProof_138 := (hn ha).2
  have h2 := lieInProof_138.add_mem h1 (hV v hvImpl S hS)
  rwa [← map_add, addIdentity_33 m1, add_zero, add_zero, zero_add, zero_add, ← e, zIdentity_13 F.mul] at h2

theorem submoduleMatrix_37 : MvPolynomialSubgroupCondition_48 := by
  intro l2Impl dimInProof_3 mulVecLinArithmeticAction c2 prodEqMul maxLeMaxRightMap g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, p3Impl⟩ := M.intermediateFieldAlgebraicNumbers γ hγ
  obtain ⟨q1Impl, γ₀, -, -, q2Impl, -⟩ := (prodEqMul g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.inlEqMvPolynomial T hT
  obtain ⟨k1Impl, -, k2Impl⟩ := (prodEqMul g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (k1Impl _).1 q1Impl
  have h5 : γ' = derivationInProof γ₀.1 := by rw [← (k2Impl γ' h1 b c).1, ← h3, q2Impl]; rfl
  subst h5
  have h6Impl : rankLeMinpoly (arithmeticActionImpl γ.1 T) = castToBlocks (derivationInProof γ₀.1) (rankLeMinpoly T) := by
    obtain ⟨a1, a2, -⟩ := (maxLeMaxRightMap g r).1 T hm
    conv_lhs => rw [(l2Impl _).1, h3, ← a1, ((maxLeMaxRightMap g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [rankLeMinpoly, mvPolynomialEqAeval]
  rw [← q2Impl] at p3Impl h4
  have h7 : arithmeticActionImpl γ₀.1 '' SiegelModularVarieties.submoduleSubmodule 𝔫 (rankLeMinpoly T) = SiegelModularVarieties.submoduleSubmodule 𝔫 (rankLeMinpoly T) := by
    rw [funext ((l2Impl g).1 γ₀.1), (((mulVecLinArithmeticAction g _ h1).2.2 _ _ p3Impl).2.2 _ ht.1.1).2.2.2.1, ← h6Impl]
    exact ((dimInProof_3 g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have h8Impl : coeffMembership (castMatrix ℂ γ) = castMatrix ℂ γ₀ := by rw [castMatrix, castMatrix, q2Impl]; rfl
  rw [h8Impl]
  refine ⟨fun z hz => by rw [← toCEqCastMatrix, ← toCIdentity, ← toCIdentity, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [castMatrixIdentity_2]
  refine integralBoundLeLinearMap ((OptimalSubvarieties.integralBound 𝔫).comap (cjImpl (castMatrix ℂ γ₀) (castMatrix ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have h9Impl := (p3Impl A).1 hA
  rw [show (derivationInProof γ₀.1)⁻¹ = derivationInProof γ₀⁻¹.1 from castMatrixIdentity_2 ℚ γ₀] at h9Impl
  rw [Submodule.mem_comap, ← toCEqCastMatrix, ← toCEqCastMatrix, ← toCIdentity_18]
  exact toCMemIntegralBound_3 h9Impl

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
