import P.MixedShimuraVarieties.AlgebraicSpecialization.SubringIdentity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem mulIdentity_1050 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem toAffinePoint [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ submoduleMatrix_6 K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((mulIdentity_1050 l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((submoduleMatrix_6 K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem mulIdentity_853 [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, mulIdentity_1050]
theorem mulIdentity_676 [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), mulIdentity_1050, mul_comm (l _)]
theorem matrixCast_2 (D : Matrix m n ℚ) : matrixInProof_12 (matrixInProof_4 D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem matrixIdentity_25 [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B :=
  Matrix.map_mul (f := ofRealHom)
theorem mulIdentity_4 [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : matrixInProof_4 (A * B) = matrixInProof_4 A * matrixInProof_4 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem mulIdentitySurjectiveEq (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrixSymplecticGroup g ℂ) (v : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ) :
    (analyticAtIdentity c a v S).map l = analyticAtIdentity (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← aevalIdentityIdentity_22 ℂ, ← aevalIdentityIdentity_33, mulIdentity_676, aevalIdentityIdentity_22]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective j
  rw [map_apply, analyticAtIdentity, analyticAtIdentity, fromBlocksIdentity_4, fromBlocksIdentity_4, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def continuousAtGt : subalgebraInProof_3 r R →ₗ[R] subalgebraInProof_3 r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem isSymmInProof {S : subalgebraInProof_3 r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem mulIdentity_1026 (x y : subringInProof_9 g r R) : bkImpl (x * D) (y * D) = Dᵀ * bkImpl x y * D := by
  simp only [bkImpl, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def existsMatrixTrace (m1 : SubringSubalgebraCondition) : (R × matrixSymplecticGroup g R × subringInProof_9 g r R × subalgebraInProof_3 r R) →ₗ[R] matrixSymplecticGroup (g + r') R :=
  subringSubalgebra_2 R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (continuousAtGt D)))
theorem existsMulIdentityMatrix (m1 : SubringSubalgebraCondition) (x y : R × matrixSymplecticGroup g R × subringInProof_9 g r R × subalgebraInProof_3 r R) (h : SubringIsHomogeneousOneData x.2.1) (h' : SubringIsHomogeneousOneData y.2.1) :
    ∃ z, subringSubalgebra_2 R m1 z = ⁅subringSubalgebra_2 R m1 x, subringSubalgebra_2 R m1 y⁆ ∧ existsMatrixTrace D m1 z = ⁅existsMatrixTrace D m1 x, existsMatrixTrace D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : matrixSymplecticGroup g R) v S, existsMatrixTrace D m1 (c, a, v, S) = analyticAtIdentity c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (mulEqAdd_4 c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, mulEqAdd_4 _ _ _ _ _ _ m1 h h']
  simp only [mulIdentity_1026, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem sqrtIdentity_5 (τ : Pt g) (v : subringInProof_9 g r ℝ) (s : Pt r) : zzImpl (mvPolynomialEqAeval τ v s) = matrixInProof_36 τ * matrixInProof_12 v := by
  ext i j
  simp only [zzImpl, mvPolynomialEqAeval, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem submatrixEqMatrix (τ : Pt g) (v : subringInProof_9 g r ℝ) (s : Pt r) : (mvPolynomialEqAeval τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((matrixInProof_12 v.toRows₂)ᵀ * (matrixInProof_36 τ * matrixInProof_12 v) + (matrixInProof_36 τ * matrixInProof_12 v)ᵀ * matrixInProof_12 v.toRows₂) := by
  ext i j
  simp only [mvPolynomialEqAeval, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : SubringSubalgebraCondition) {𝔩 𝔪 : Lie (g + r)} {T : Pt (g + r)}
theorem mulMembership_85 {c a v S} (h : analyticAtIdentity c a v S ∈ 𝔩) : analyticAtIdentity c a (v * D) (Dᵀ * S * D) ∈ natDegreeNeEval_2 D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem comapAdjoinLeIffMem (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrixSymplecticGroup g ℂ) (v : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ) :
    (analyticAtIdentity c a (v * matrixInProof_12 (matrixInProof_4 D)) ((matrixInProof_12 (matrixInProof_4 D))ᵀ * S * matrixInProof_12 (matrixInProof_4 D))).map l = analyticAtIdentity (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [mulIdentitySurjectiveEq, matrixCast_2, mulIdentity_676, mulIdentity_676, mulIdentity_853]
theorem pullEqMorGt (maxLeMaxRightMap : MorGtIsSymmCondition) (hT : T ∈ detEqUniv g r) : pull D T ∈ detEqUniv g r' ∧ rankLeMinpoly (pull D T) = rankLeMinpoly T ∧
    morGt (pull D T) = morGt T * matrixInProof_4 D ∧ ssImpl (pull D T) = (matrixInProof_12 (matrixInProof_4 D))ᵀ * ssImpl T * matrixInProof_12 (matrixInProof_4 D) :=
  have h := (maxLeMaxRightMap g r').2.1 (rankLeMinpoly T) hT.2 (morGt T * matrixInProof_4 D) _ (isSymmInProof (matrixInProof_12 (matrixInProof_4 D)) ((maxLeMaxRightMap g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem matrixIdentity_558 (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (hT : T ∈ detEqUniv g r) : ∃ v S, grImpl T = analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) v S ∧
    grImpl (pull D T) = analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) (v * matrixInProof_12 (matrixInProof_4 D)) ((matrixInProof_12 (matrixInProof_4 D))ᵀ * S * matrixInProof_12 (matrixInProof_4 D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := pullEqMorGt D maxLeMaxRightMap hT
  refine ⟨_, _, (modelInProof g r T hT).2.2.1, ?_⟩
  rw [(modelInProof g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (ofRealIdentity _), mulIdentity_1026]
  simp only [matrixIdentity_25, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem mulIff_16 (hp : ∀ A ∈ 𝔩, LowLieCondition A) {A} : A ∈ natDegreeNeEval_2 D 𝔩 ↔ ∃ c a v S, analyticAtIdentity c a v S ∈ 𝔩 ∧ A = analyticAtIdentity c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, analyticAtIdentity c a v S ∈ 𝔩 ∧ A = analyticAtIdentity c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (subringSubalgebra_2 ℚ m1)).map (existsMatrixTrace D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := existsMulIdentityMatrix D m1 x y (isSymmInProof_4 m1 (hp _ hx)).1 (isSymmInProof_4 m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem mulIffAevalIffMem (hp : ∀ A ∈ 𝔩, LowLieCondition A) : ∀ A ∈ natDegreeNeEval_2 D 𝔩, LowLieCondition A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (mulIff_16 D m1 hp).1 h
  (aevalIff_7 m1).2 ⟨c, a, _, _, (isSymmInProof_4 m1 (hp _ h)).1, isSymmInProof D (isSymmInProof_4 m1 (hp _ h)).2, e⟩
theorem normalizerBound_2 (hp : ∀ A ∈ 𝔩, LowLieCondition A) (hp' : ∀ A ∈ 𝔪, LowLieCondition A) (h : 𝔪 ≤ 𝔩.normalizer) : natDegreeNeEval_2 D 𝔪 ≤ (natDegreeNeEval_2 D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (mulIff_16 D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (mulIff_16 D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := existsMulIdentityMatrix D m1 (c, a, v, S) (c', a', v', S') (isSymmInProof_4 m1 (hp' _ h1)).1 (isSymmInProof_4 m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (mulMembership_85 D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem subDepIdentity_9 (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (hT : T ∈ detEqUniv g r) : subDep (pull D T) = natDegreeNeEval_2 D (subDep T) := by
  obtain ⟨v, S, e1, e2⟩ := matrixIdentity_558 D maxLeMaxRightMap modelInProof hT
  obtain ⟨a1, a2, -⟩ := (sizeInProof g r).2.2 T hT
  obtain ⟨b1Impl, b2Impl, -⟩ := (sizeInProof g r').2.2 _ (pullEqMorGt D maxLeMaxRightMap hT).1
  have h1 := (toAffinePoint (U := (subDep (pull D T)).toSubmodule)).1 b1Impl.2.2
  simp only [e2, comapAdjoinLeIffMem] at h1
  refine le_antisymm (b2Impl _ ((toAffinePoint (U := (natDegreeNeEval_2 D (subDep T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (toAffinePoint (U := (subDep T).toSubmodule)).1 a1.2.2 l
    rw [e1, mulIdentitySurjectiveEq] at this
    rw [e2, comapAdjoinLeIffMem]
    exact mulMembership_85 D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (mulIff_16 D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((subDep (pull D T)).toSubmodule.comap (existsMatrixTrace D m1)).map (subringSubalgebra_2 ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := existsMulIdentityMatrix D m1 x y (isSymmInProof_4 m1 (b1Impl.2.1 _ hx)).1 (isSymmInProof_4 m1 (b1Impl.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (subDep (pull D T) : Set _)) h2 ((subDep _).lie_mem hx hy), h1⟩⟩
    ((toAffinePoint (U := ((subDep (pull D T)).toSubmodule.comap (existsMatrixTrace D m1)).map (subringSubalgebra_2 ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, mulIdentitySurjectiveEq]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (bIdentity_2 c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (subDep _).add_mem h3 ((subDep _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [matrixInProof_12]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [continuousAtGt, Matrix.mul_apply]
theorem pullInProof_16 (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (h : SubSubmoduleCondition 𝔩 T) : SubSubmoduleCondition (natDegreeNeEval_2 D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (sizeInProof g r).2.2 T h.1
  rw [((sizeInProof g r').2.2 _ (pullEqMorGt D maxLeMaxRightMap h.1).1).2.2.2.1 _ (mulIffAevalIffMem D m1 h.2.1), subDepIdentity_9 D m1 maxLeMaxRightMap modelInProof sizeInProof h.1]
  exact normalizerBound_2 D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem pullSubsetSubmoduleSubmodule (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (hT : T ∈ detEqUniv g r) : pull D '' submoduleSubmodule 𝔩 T ⊆ submoduleSubmodule (natDegreeNeEval_2 D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := matrixIdentity_558 D maxLeMaxRightMap modelInProof hT
  obtain ⟨v', S', e1', e2'⟩ := matrixIdentity_558 D maxLeMaxRightMap modelInProof h.1
  refine ⟨(pullEqMorGt D maxLeMaxRightMap h.1).1, (toAffinePoint (U := (natDegreeNeEval_2 D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (toAffinePoint (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, e1', existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, mulIdentitySurjectiveEq] at this
  rw [e2, e2', existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, comapAdjoinLeIffMem]
  exact mulMembership_85 D this

theorem minpolyIdentityBound_8 (l1 : coefficientNormImpl) (expLeNorm : SiegelModularVarieties.SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_2 : LieValuationPrimesCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (lieInProof_5 : IsSymmSubDepCondition) (h : SubSubmoduleCondition 𝔩 T)
    (hw : submatrixIdentity_2 g r ∈ subDep T) : submoduleSubmodule (natDegreeNeEval_2 D 𝔩) (pull D T) ⊆ pull D '' submoduleSubmodule 𝔩 T ∧ ∀ 𝔢 : Sub r, detNeAlgebraMap g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → minpolyIdentity (natDegreeNeEval_2 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ minpolyIdentity 𝔩 T := by
  have hp := h.2.1
  have h' := pullInProof_16 D m1 maxLeMaxRightMap modelInProof sizeInProof h
  obtain ⟨a1, -, -, a2, -⟩ := (sizeInProof g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : submatrixIdentity_2 g r' ∈ (natDegreeNeEval_2 D 𝔩).normalizer := normalizerBound_2 D m1 hp a1.2.1 hn (by
    simpa only [submatrixIdentity_2, Matrix.zero_mul, Matrix.mul_zero] using mulMembership_85 D hw)
  obtain ⟨c0, c1, c2, c3Impl⟩ := pullEqMorGt D maxLeMaxRightMap h.1
  obtain ⟨-, b2Impl, b3Impl, b4Impl⟩ := lieInProof_5 g r T h.1
  obtain ⟨t, -, -, pointSubmoduleLePow⟩ := b3Impl 𝔩 hp (hn hw)
  obtain ⟨n1, w1Impl, d1⟩ := pointSubmoduleLePow h
  obtain ⟨-, hZModIdentity_8, hInlIdentity_14, -⟩ := lieInProof_5 g r' _ c0
  obtain ⟨t', -, -, hPowIdentity_265⟩ := hInlIdentity_14 _ h'.2.1 hw'
  obtain ⟨hNeZeroIffDistinct, hSuccIdentity, hAlgebraMapEqHd⟩ := hPowIdentity_265 h'
  have n2Impl := ((b2Impl _ _ _ t).2.1 n1).1
  have hNeZeroIffDistinct_2 := ((hZModIdentity_8 _ _ _ t').2.1 hNeZeroIffDistinct).1
  rw [c1] at hNeZeroIffDistinct_2 hAlgebraMapEqHd
  rw [c1, c2, c3Impl] at hSuccIdentity
  have dec : ∀ {c a v S}, analyticAtIdentity c a v S ∈ natDegreeNeEval_2 D 𝔩 → (∃ c', analyticAtIdentity c' a 0 0 ∈ 𝔩) ∧
      v ∈ (valuationEqOne_3 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (subInProof_7 𝔩).map (continuousAtGt D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (mulIff_16 D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (bIdentity_2 _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨mvPolynomialInProof, k1Impl, k2Impl⟩ := submoduleIdentity m1 hp (hn hw) h1
    exact ⟨⟨_, mvPolynomialInProof⟩, ⟨_, k1Impl, rfl⟩, _, k2Impl, rfl⟩
  have f1 : valuationEqOne_3 (natDegreeNeEval_2 D 𝔩) ≤ _ := fun _ h => (dec ((iffSubmoduleSpanLe_2 m1).1 h)).2.1
  have f2 : subInProof_7 (natDegreeNeEval_2 D 𝔩) ≤ _ := fun _ h => (dec ((iffSubmoduleSpanLe m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (ofRealIdentity (rankLeMinpoly T)) - LinearMap.mulRight ℝ (ofRealIdentity (rankLeMinpoly T))
  have pairIdentity : submoduleInProof_2 (valuationBound_7 (natDegreeNeEval_2 D 𝔩)) ⊓ normLeSingle (rankLeMinpoly T) ≤ submoduleInProof_2 (valuationBound_7 𝔩) := fun Y hY => by
    have k1Impl : ad Y ∈ submoduleInProof_2 (valuationBound_7 𝔩) := nMembership (U := (valuationBound_7 (natDegreeNeEval_2 D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((valuationBoundIff_2 m1 h'.2.1).1 ha)).1
      refine nMembership (U := (SiegelModularVarieties.subDep (rankLeMinpoly T)).toSubmodule) _ (LinearMap.mulRight ℝ (matrixInProof_4 a) - LinearMap.mulLeft ℝ (matrixInProof_4 a))
        (fun x hx => ?_) _ ((logLeMul g).2.2.2.2 _ h.1.2).1.2.2
      have k2Impl := (valuationBoundIff_2 m1 a1.2.1).1 ((b4Impl hw).ge hx)
      have k3 := (𝔩.mem_normalizer_iff _).1 (hn k2Impl) _ hc
      rw [mulEqAdd_4 _ _ _ _ _ _ m1 (isSymmInProof_4 m1 (a1.2.1 _ k2Impl)).1 (isSymmInProof_4 m1 (hp _ hc)).1] at k3
      have k4 := matrixMemSubmoduleMatrix (K := (valuationBound_7 𝔩).toSubmodule) ((valuationBoundIff_2 m1 hp).2 (submoduleIdentity m1 hp (hn hw) k3).1)
      rw [matrixIdentity_339, map_sub, ← matrixIdentity_339, ← matrixIdentity_339, mulIdentity_4, mulIdentity_4] at k4
      exact k4) Y hY.1
    have k2Impl : ad (ad Y) ∈ submoduleInProof_2 (valuationBound_7 𝔩) := nMembership (U := (valuationBound_7 𝔩).toSubmodule) _ ad n2Impl.2.2 _ k1Impl
    have k3 : Y * ofRealIdentity (rankLeMinpoly T) = -(ofRealIdentity (rankLeMinpoly T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have k4 : ∀ Z, ofRealIdentity (rankLeMinpoly T) * (ofRealIdentity (rankLeMinpoly T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ n2Impl.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((submoduleInProof_2 (valuationBound_7 𝔩)).smul_mem (-4⁻¹) k2Impl)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      k3, k4, mul_neg, neg_mul]
    module
  have _ := expLeNorm
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [hSuccIdentity] at hX
    obtain ⟨x0, x1, x2Impl, powBoundInProof_2⟩ := hX
    obtain ⟨hPowBoundOneBound, k1Impl, k2Impl, k3, -⟩ := (dimInProof_2 g _ _).1 hNeZeroIffDistinct_2
    rw [← k3] at x1
    obtain ⟨x, hx, ex⟩ := nMembership ((submoduleMatrix_6 ℝ (valuationEqOne_3 𝔩)).map (mulRightLinearMap _ ℝ (matrixInProof_4 D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, matrixMemSubmoduleMatrix hz, (mulIdentity_4 z D).symm⟩) _ x2Impl
    obtain ⟨y, hy, eyImpl⟩ := nMembership ((submoduleMatrix_6 ℂ (subInProof_7 𝔩)).map (continuousAtGt (matrixInProof_12 (matrixInProof_4 D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [matrixCast_2]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans 
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ powBoundInProof_2
    obtain ⟨y0Impl, y1Impl, y2, hRLeY, -⟩ := (maxLeMaxRightMap g r).2.1 _ x1.1 (morGt T + x) _ (((maxLeMaxRightMap g r).1 T h.1).2.1.add (isSymmInProof_3 ℂ t.2.1 y hy))
    refine ⟨_, w1Impl.ge ⟨y0Impl, ?_, by rwa [y2, add_sub_cancel_left], by rwa [hRLeY, add_sub_cancel_left]⟩, ?_⟩
    · rw [y1Impl]
      exact ⟨x1.1, submoduleMatrixBound_2 ℝ (A := hPowBoundOneBound.toSubmodule) (k2Impl.2 _ ((inf_le_inf_right _
        (submoduleMatrixBound_2 ℝ (A := hPowBoundOneBound.toSubmodule) k1Impl)).trans pairIdentity)) x1.2⟩
    · rw [pull, y1Impl, y2, hRLeY, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * matrixInProof_4 D = morGt X - _ from ex,
        show (matrixInProof_12 (matrixInProof_4 D))ᵀ * y * matrixInProof_12 (matrixInProof_4 D) = ssImpl X - _ from eyImpl, add_sub_cancel, add_sub_cancel]
      exact ((maxLeMaxRightMap g r').1 X x0).1
  · have mvPolynomialInProof : SiegelModularVarieties.minpolyIdentity (valuationBound_7 (natDegreeNeEval_2 D 𝔩)) (rankLeMinpoly T) ≤ SiegelModularVarieties.minpolyIdentity (valuationBound_7 𝔩) (rankLeMinpoly T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf pairIdentity inf_le_right))
    have k1Impl := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have k2Impl := Submodule.finrank_mono f2
    have k3 := LinearMap.finrank_range_add_finrank_ker ((continuousAtGt D).domRestrict (subInProof_7 𝔩))
    have k4 := Submodule.finrank_mono (s := 𝔢.comap (subInProof_7 𝔩).subtype) (t := LinearMap.ker ((continuousAtGt D).domRestrict (subInProof_7 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (iffSubmoduleSpanLe m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at k4
    rw [LinearMap.range_domRestrict] at k3
    linarith [(add_le_add k2Impl k4).trans_eq k3]

theorem mulMembershipMembership (prodEqMul : CharZeroSymplecticGroupCondition) (b : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, LowLieCondition A) (c : numberFieldHeight (mulMembership 1 b s) 𝔩 𝔪) :
    ∀ A ∈ natDegreeNeEval_2 D 𝔩, mulMembership 1 (b * D) (Dᵀ * s * D) * A * (mulMembership 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ natDegreeNeEval_2 D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (mulIff_16 D m1 hp).1 hA
  have ha := (isSymmInProof_4 m1 (hp _ h)).1
  rw [c, mulMembershipEqAdd prodEqMul (one_mem _) b hs t ha] at h
  rw [mulMembershipEqAdd prodEqMul (one_mem _) _ (isSymmInProof D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (mulMembership_85 D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, mulIdentity_1026, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem pullEqMulMembership (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (b : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm)
    (hT : T ∈ detEqUniv g r) : pull D (castToBlocks (mulMembership 1 b s) T) = castToBlocks (mulMembership 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, c3Impl⟩ := pullEqMorGt D maxLeMaxRightMap hT
  obtain ⟨a1, a2, a3⟩ := injectivePolynomial l2Impl m1 maxLeMaxRightMap hT b hs
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := injectivePolynomial l2Impl m1 maxLeMaxRightMap c0 (b * D) (isSymmInProof D hs)
  rw [← ((maxLeMaxRightMap g r').1 _ ((modelInProof g r' _ c0).2.2.2 _ (mulMembership_2 prodEqMul (one_mem _) (b * D) (isSymmInProof D hs))).1).1, b1Impl, b2Impl, b3Impl, c1, c2,
    c3Impl, pull, a1, a2, a3, mulIdentity_4, mulIdentity_4, mulIdentity_4, mulIdentity_1026, show matrixInProof_4 Dᵀ = (matrixInProof_4 D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (matrixInProof_4 D), ← Matrix.add_mul _ _ (matrixInProof_4 D), ← Matrix.mul_add (matrixInProof_4 D)ᵀ, matrixIdentity_25, matrixIdentity_25,
    Matrix.mul_add, Matrix.add_mul _ _ (matrixInProof_12 _)]
  rfl
omit m1 in
theorem cellsHCring (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SiegelModularVarieties.SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_2 : LieValuationPrimesCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition)
    (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) : MatrixPullCondition := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => mulIff_16 D m1 hp⟩
  have e := ((maxLeMaxRightMap g r).1 T hT).1
  have c0 := (pullEqMorGt D maxLeMaxRightMap hT).1
  refine ⟨c0, subDepIdentity_9 D m1 maxLeMaxRightMap modelInProof sizeInProof hT, ?_, ?_, fun 𝔩 h => ⟨pullInProof_16 D m1 maxLeMaxRightMap modelInProof sizeInProof h, ?_⟩⟩
  · rw [← congrArg zzImpl e, pull, sqrtIdentity_5, sqrtIdentity_5, matrixIdentity_25, Matrix.mul_assoc]
  · rw [← congrArg (fun X : Pt (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, submatrixEqMatrix, submatrixEqMatrix,
      show (morGt T * matrixInProof_4 D).toRows₂ = (morGt T).toRows₂ * matrixInProof_4 D from rfl]
    simp only [matrixIdentity_25, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := lieInProof_5 g r T hT
  have natDegreeEqEval := mulMembership_2 prodEqMul (one_mem _) b hs
  have pq' := mulMembership_2 prodEqMul (one_mem _) (b * D) (isSymmInProof D hs)
  obtain ⟨𝔪, c⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 natDegreeEqEval) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((modelInProof_3 g r _ natDegreeEqEval).2.2.2 _ _ c).2.2 T hT
  have c' : numberFieldHeight (mulMembership 1 (b * D) (Dᵀ * s * D)) (natDegreeNeEval_2 D 𝔩) (natDegreeNeEval_2 D 𝔪) := fun A => ⟨mulMembershipMembership D m1 prodEqMul b hs h.2.1 c A, fun hA => by
    have := mulMembershipMembership D m1 prodEqMul (-b) hs.neg (a1 h).2.1 (mulMembershipIdentity_8 prodEqMul b s ▸ derivationInProof_5 (isUnitDet_6 natDegreeEqEval) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← mulMembershipIdentity_8 prodEqMul, nonsing_inv_nonsing_inv _ (isUnitDet_6 pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (isUnitDet_6 pq'),
      nonsing_inv_mul_cancel_left _ _ (isUnitDet_6 pq')] at this⟩
  obtain ⟨-, -, b2Impl, b3Impl⟩ := ((modelInProof_3 g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨k1Impl, k2Impl⟩ := minpolyIdentityBound_8 D m1 l1 expLeNorm logLeMul dimInProof_2 maxLeMaxRightMap modelInProof sizeInProof lieInProof_5 (a1 h) hw
  rw [pullEqMulMembership D m1 l2Impl prodEqMul maxLeMaxRightMap modelInProof b hs hT] at k1Impl k2Impl
  rw [← a2, ← b2Impl] at k1Impl
  rw [a3, b3Impl] at k2Impl
  refine ⟨(pullSubsetSubmoduleSubmodule D m1 maxLeMaxRightMap modelInProof hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => k2Impl 𝔢 ((iffDerivationMatrix (isUnitDet_6 natDegreeEqEval) ((modelInProof_3 g r _ natDegreeEqEval).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := k1Impl ⟨X, hX, rfl⟩
  have can := fun Z hZImpl => tIdentity_7 l2Impl modelInProof modelInProof_3 (modelInProof_3 g r' _ pq').1 (T := Z) hZImpl
  rw [nonsing_inv_nonsing_inv _ (isUnitDet_6 pq')] at can
  rw [pullEqMulMembership D m1 l2Impl prodEqMul maxLeMaxRightMap modelInProof b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (pullEqMorGt D maxLeMaxRightMap hY.1).1, e1, can X hX.1]⟩

end OptimalSubvarieties.PolynomialBounds
