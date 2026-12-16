import P.SiegelModularVarieties.UniformizingMaps.ToCFromRowsZero
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem iffSrc (m1 : SubringSubalgebraCondition) {𝔫 : Lie g} {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L : Sub r} (h : ConstVarSaturationData 𝔫 B L) (A : matrixSymplecticGroup (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem toCIdentity_15 (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) :
    OptimalSubvarieties.toC (analyticAtIdentity 0 a v S) = analyticAtIdentity 0 (OptimalSubvarieties.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [toCIdentity_4, Rat.cast_zero]
theorem valueEqZero_732 {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem toCEqZero : OptimalSubvarieties.toC (0 : matrixSymplecticGroup g ℚ) = 0 := valueEqZero_732
theorem evalIdentity_16 {G : ℕ} (T : Pt G) (x y : matrixSymplecticGroup G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem matrixEqZero_137 (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {ζ : matrixSymplecticGroup g ℂ} (h1 : SubringIsHomogeneousOneData ζ)
    (h2 : ζ * matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) = matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * ζ) :
    ev T (analyticAtIdentity 0 ζ (-(ζ * matrixInProof_12 (morGt T))) (-((2 : ℂ)⁻¹ • bkImpl (matrixInProof_12 (morGt T)) (ζ * matrixInProof_12 (morGt T))))) = 0 := by
  obtain ⟨k1Impl, -, k2Impl, -⟩ := modelInProof g r T hT
  have hJImpl : SubringIsHomogeneousOneData (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) := matrixInProof_492 hT.2.1
  rw [matrixIdentity_25] at k2Impl
  generalize matrixInProof_12 (morGt T) = u at *
  generalize matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) = j at *
  have h3 : bkImpl (ζ * u) (j * u) = 0 := by
    have h4 : bkImpl (ζ * u) (j * u) = -bkImpl (ζ * u) (j * u) := by
      conv_lhs => rw [mulIdentity_834 h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← mulIdentity_834 hJImpl, negSubSubringEq]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : analyticAtIdentity 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • bkImpl u (ζ * u))) * grImpl T =
      grImpl T * analyticAtIdentity 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • bkImpl u (ζ * u))) := by
    rw [← sub_eq_zero, k2Impl, mulEqAdd_4 m1 h1 hJImpl, ← subringEqZero]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [negSubSubringEq u, ← subringSubalgebraIdentity (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        subringSubalgebraIdentity, subringSubalgebraIdentity, h3]
      module
  rw [iffMinpolyRootSet k1Impl, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, addEqZero_4 k1Impl, Matrix.mul_zero]

theorem triIntegralBound : SubmoduleMvPolynomialCondition_6 := by
  intro m1 modelInProof lieInProof_5 oneLtLog aevalIffEval_4 g r 𝔫 B L T H triImpl hN perfectFieldResidueField hH hUp hM
  have hT : T ∈ detEqUniv g r := hN.1
  obtain ⟨n0, -, n2Impl⟩ := ((lieInProof_5 g r T hT).2.1 𝔫 B L triImpl).2.1 hN
  have z0 : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℂ) := filterUpwardsEventuallyGeAtTopGt
  have hTriIdentity_2 : ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, SubringIsHomogeneousOneData a := fun a ha => submoduleToC triImpl.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, OptimalSubvarieties.toC A * x - x * OptimalSubvarieties.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, analyticAtIdentity 0 (OptimalSubvarieties.toC a * OptimalSubvarieties.toC a' - OptimalSubvarieties.toC a' * OptimalSubvarieties.toC a)
      (OptimalSubvarieties.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v hvImpl => by
    have h1 := hM _ ((iffSrc m1 triImpl _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (OptimalSubvarieties.toC a')
      (v.map Rat.cast) 0 (toCInProof_3 (triImpl.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((iffSrc m1 triImpl _).2 ⟨a', ha', v, hvImpl, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, toCIdentity_15, valueEqZero_732] at h2
    rwa [toCIdentity_15, mulIdentity_430 m1 (toCInProof_3 (triImpl.1 a ha)) (toCInProof_3 (triImpl.1 a' ha')), valueEqZero_732, Matrix.mul_zero, sub_zero,
      valueEqZero_209] at h1
  obtain ⟨H0, hH0⟩ : ∃ H0 : Submodule ℂ (matrixSymplecticGroup g ℂ), ∀ a, a ∈ H0 ↔ analyticAtIdentity 0 a (0 : subringInProof_9 g r ℂ) 0 ∈ H :=
    ⟨H.comap (subringSubalgebra_2 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, hMatrixBound_9⟩ : ∃ N : Submodule ℂ (subringInProof_9 g r ℂ), ∀ x, x ∈ N ↔ analyticAtIdentity 0 0 x 0 ∈ H ∧
      ∀ y : subringInProof_9 g r ℂ, (∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * y = 0) → bkImpl x y = 0 :=
    ⟨H.comap (subringSubalgebra_2 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : subringInProof_9 g r ℂ) (_ : ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * y = 0), LinearMap.ker ((subringSubalgebra ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, analyticAtIdentity 0 a (0 : subringInProof_9 g r ℂ) 0 ∈ H := fun a ha =>
    (hH0 a).1 (integralBoundLeLinearMap H0 (fun A hA => wMembership_15 H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [valueEqZero_732, Matrix.mul_zero, ← toCIdentity, ← toCIdentity, ← toCIdentity_3] at h1
      exact (hH0 _).2 h1) (perfectFieldResidueField A hA)) ha)
  have hact : ∀ (ζ : matrixSymplecticGroup g ℂ) (v : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ), SubringIsHomogeneousOneData ζ →
      (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, ζ * b = b * ζ) → analyticAtIdentity 0 ζ v S ∈ H → ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [mulIdentity_430 m1 (hTriIdentity_2 a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, valueEqZero_209] at h4
    exact (hMatrixBound_9 _).2 ⟨h4, fun y hy => by rw [mulIdentity_834 (hTriIdentity_2 a ha), hy a ha, valueEqZero_73, neg_zero]⟩
  have hst : ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((hMatrixBound_9 x).1 hx).1 a ha
  have hbkImpl : ∀ x ∈ N, ∀ x' ∈ N, analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) (bkImpl x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((hMatrixBound_9 x).1 hx).1 _ ((hMatrixBound_9 x').1 hx').1
    rwa [mulIdentity_430 m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have existsNumberFieldFinrank : ∀ h ∈ H, ∃ (n ζ : matrixSymplecticGroup g ℂ) (x y : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ),
      h = analyticAtIdentity 0 (n + ζ) (x + y) S ∧ n ∈ OptimalSubvarieties.integralBound 𝔫 ∧ SubringIsHomogeneousOneData ζ ∧
      ζ * matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) = matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * ζ ∧ (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, ζ * b = b * ζ) ∧
      (∀ z : matrixSymplecticGroup g ℂ, (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : subringInProof_9 g r ℂ, (∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * y = 0) ∧
      analyticAtIdentity 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, k1Impl, k2Impl, k3, k4, k5, k6⟩ := aevalIffEval_4 g 𝔫 _ a n0 h1 h2 h3
    have frameInProof_6 : ∀ y : subringInProof_9 g r ℂ, (∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (k6 (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ k1Impl)
    rw [existsAevalCompAevalApply m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, y1Impl, y2⟩ := oneLtLog g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S k2Impl k4 h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((hMatrixBound_9 _).1 y1Impl).1
    rw [existsAevalCompAevalApply m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], k1Impl, k2Impl, k3, k4, k5, frameInProof_6, y1Impl, y2, h5,
      fun x hx => ?_⟩
    have h6Impl := hH _ h5 _ ((hMatrixBound_9 x).1 hx).1
    rw [mulIdentity_430 m1 k2Impl z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, negSubSubringEq,
      ((hMatrixBound_9 x).1 hx).2 y y2, neg_zero] at h6Impl
    exact (hMatrixBound_9 _).2 ⟨h6Impl, fun y hy => by rw [mulIdentity_834 k2Impl, frameInProof_6 y hy, valueEqZero_73, neg_zero]⟩
  have hw : ∀ (a : matrixSymplecticGroup g ℂ) (v : subringInProof_9 g r ℂ) S, SubringIsHomogeneousOneData a →
      analyticAtIdentity 0 a v S * analyticAtIdentity 1 0 0 0 - analyticAtIdentity 1 0 0 0 * analyticAtIdentity 0 a v S = analyticAtIdentity 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [mulEqAdd_4 m1 ha z0]; simp [valueEqZero_73]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (matrixSymplecticGroup (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * analyticAtIdentity 1 0 (0 : subringInProof_9 g r ℂ) 0 - analyticAtIdentity 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (analyticAtIdentity 1 0 0 0) - LinearMap.mulLeft ℂ (analyticAtIdentity 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, a4Impl, -, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, -⟩ := existsNumberFieldFinrank h hh
    obtain ⟨n', ζ', x', y', S', rfl, b1Impl, b2Impl, -, -, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof, reindexFromBlocks, hMulEqMulLeMul_2⟩ := existsNumberFieldFinrank k hk
    have s1 : SubringIsHomogeneousOneData (n' + ζ') := (submoduleInProof_150 g ℂ).add_mem (hTriIdentity_2 _ b1Impl) b2Impl
    rw [hw _ _ _ ((submoduleInProof_150 g ℂ).add_mem (hTriIdentity_2 _ a1) a2), mulIdentity_430 m1 s1 z0]
    have h1 := hH _ reindexFromBlocks _ valuationBoundContainsSpecialLe
    rw [mulIdentity_430 m1 b2Impl a2, pointSubmoduleLePow ζ a4Impl, sub_self, phiInProof y ackBound_5, ackBound_3 y' aclInProof, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((hMatrixBound_9 _).1 (N.add_mem (hst _ b1Impl x a7) (hMulEqMulLeMul_2 x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (hbkImpl x' phiInProof_2 x a7) h1)), ?_⟩
    rw [addIdentity_33 m1, mulIdentity_42 m1, addIdentity_33 m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, phiInProof y ackBound_5, ackBound_5 n' b1Impl]
    · rw [← subringSubalgebraIdentity (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, subringSubalgebraIdentity, subringSubalgebraIdentity,
        subringSubalgebraIdentity, subringSubalgebraIdentity, negSubSubringEq y' x, ((hMatrixBound_9 x).1 a7).2 y' aclInProof, ((hMatrixBound_9 x').1 phiInProof_2).2 y ackBound_5, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, hvImpl, S, hS, rfl⟩ := (iffSrc m1 triImpl A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, ackBound_3, a7, -, valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4⟩ := existsNumberFieldFinrank h hh
  rw [toCIdentity_15, hw _ _ _ (toCInProof_3 (triImpl.1 a ha)), hw _ _ _ ((submoduleInProof_150 g ℂ).add_mem (hTriIdentity_2 _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := bIdentity_2 m1 e
  have e3Impl := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, OptimalSubvarieties.toC a * (OptimalSubvarieties.toC a' * matrixInProof_12 (morGt T)) ∈ N := fun a ha a' ha' => by
    have h1 := matrixIffSubmoduleMatrix (n2Impl a' ha')
    rw [matrixIdentity_25, toR, matrixEqCast_4] at h1
    refine submoduleMatrixLeW (N.comap (mulLeftLinearMap (Fin r) ℂ (OptimalSubvarieties.toC a))) (fun w hw => (hMatrixBound_9 _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [toCEqZero, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, mulIdentity_834 (toCInProof_3 (triImpl.1 a ha)), hy _ (toCMemIntegralBound_3 ha), valueEqZero_73, neg_zero]
  obtain ⟨y₀, y1Impl, y2⟩ := oneLtLog g r 𝔫 _ N (matrixInProof_12 (morGt T)) n0 fun b hb => ⟨integralBoundLeLinearMap
    (N.comap (mulRightLinearMap (idealMvPowerSeries_2 g) ℂ (matrixInProof_12 (morGt T)))) (fun A hA => wMembership_15 _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change OptimalSubvarieties.toC (a * a' - a' * a) * matrixInProof_12 (morGt T) ∈ N
      rw [toCIdentity_3, toCIdentity, toCIdentity, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (perfectFieldResidueField A hA)) hb, hst b hb⟩
  have h1 := hMulLeMulOfNonnegLeftIdentity_4 _ y1Impl
  rw [Matrix.mul_sub, ackBound_3 y₀ y2, sub_zero] at h1
  have h2 := hbkImpl _ y1Impl _ h1
  rw [← subringSubalgebraIdentity, map_sub, LinearMap.sub_apply, subringSubalgebraIdentity, subringSubalgebraIdentity, negSubSubringEq y₀, ((hMatrixBound_9 _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (toCMemIntegralBound_3 ha)) ((hMatrixBound_9 x).1 a7).1) valuationBoundContainsSpecialLe)
    (H.add_mem ((hMatrixBound_9 _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← evalIdentity_16, ← matrixEqZero_137 m1 modelInProof hT a2 a3, toCIdentity_15, mulIdentity_42 m1, addIdentity_33 m1, addIdentity_33 m1, addIdentity_33 m1,
    existsAevalCompAevalApply m1, existsAevalCompAevalApply m1, ← e1, ← e3Impl]
  congr 2 <;> simp

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
