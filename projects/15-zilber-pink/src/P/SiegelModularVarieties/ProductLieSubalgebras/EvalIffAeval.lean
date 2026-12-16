import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.CastAddAddCases
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure frameInProof : Prop where
  (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (hCardBound_3 : LieCondition)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem matrixIdentity_751 : matrixInProof_23 K (atTopElim g r ℚ) = atTopElim g r K := diagonalMapMapZeroEq_2 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrixIdentity_814 : matrixInProof_23 K (pp g r ℚ) = pp g r K := idealBound_4 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrixInProof_631 {G : ℕ} {A : matrixSymplecticGroup G ℚ} (h : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (matrixInProof_23 K A) := by
  have := congrArg (matrixInProof_23 K) h
  rwa [matrixIdentity_179, matrixIdentity_79, matrixIdentity_79, matrixIdentity_96, matrixEqZero_18] at this
omit [CharZero K] in
theorem toCCast {G : ℕ} {Y : matrixSymplecticGroup G K} (h : SubringIsHomogeneousOneData Y) (l : K →ₗ[ℚ] ℚ) : SubringIsHomogeneousOneData (Y.map l) := by
  have := congrArg (fun M : matrixSymplecticGroup G K => M.map l) h
  simp only [← matrixIdentity_96 (K := K), addIdentity_474, toCEqMul_2, toCEqMul, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem ConeCondition.matrixInProof_23 {c : ℚ} {A : matrixSymplecticGroup (g + r) ℚ} (h : ConeCondition c A) : ConeCondition (c : K) (matrixInProof_23 K A) :=
  ⟨matrixInProof_631 h.1, by rw [← matrixIdentity_751, ← matrixIdentity_79, h.2, matrixIdentity_131]⟩
theorem ConeCondition.matrixIdentity_5 {c : K} {Y : matrixSymplecticGroup (g + r) K} (h : ConeCondition c Y) (l : K →ₗ[ℚ] ℚ) : ConeCondition (l c) (Y.map l) :=
  ⟨toCCast h.1 l, by rw [← toCEqMul, matrixIdentity_751, h.2, ← matrixIdentity_751, matrixIdentity_590]⟩
end
def evalIffAeval (g r : ℕ) : Lie (g + r) := lieInProof_8 (fun A => ∃ c, ConeCondition c A) ⟨0, coneCondition_4⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.colIdentity k⟩
theorem lieIff {𝔲 : Sub r} {T : Pt (g + r)} {A : matrixSymplecticGroup (g + r) ℚ} :
    A ∈ closedBallMembership 𝔲 T ↔ (∀ b ∈ lieInProof_2 𝔲 T, A * b - b * A ∈ lieInProof_2 𝔲 T) ∧ LowLieCondition A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr normalizerIffMul_2 ⟨fun h => aevalIff_7.2
    (LieSubalgebra.lieSpan_le (K := evalIffAeval g r).2 (fun _ h => aevalIff_7.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem algebraMapIff_5 {G : ℕ} {𝔩 : Lie G} {Y : matrixSymplecticGroup G ℂ} : Y ∈ OptimalSubvarieties.integralBound 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  submoduleMatrixIff (U := 𝔩.toSubmodule)
theorem toCMemIntegralBound_2 {G : ℕ} {𝔩 : Lie G} {A : matrixSymplecticGroup G ℚ} (h : A ∈ 𝔩) : matrixInProof_23 ℂ A ∈ OptimalSubvarieties.integralBound 𝔩 := submoduleMatrixMembership (U := 𝔩.toSubmodule) h
theorem integralBoundLeLinearMap {G : ℕ} {𝔩 lieInProof_138 : Lie G} (h : 𝔩 ≤ lieInProof_138) : OptimalSubvarieties.integralBound 𝔩 ≤ OptimalSubvarieties.integralBound lieInProof_138 := Submodule.span_mono (Set.image_mono h)
theorem valueEqZero_49 {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ OptimalSubvarieties.integralBound U, ∀ Z ∈ OptimalSubvarieties.integralBound V, Y * Z - Z * Y ∈ OptimalSubvarieties.integralBound W :=
  submoduleMatrixMembership_2 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem existsConeCondition {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, LowLieCondition A) {Y : matrixSymplecticGroup (g + r) ℂ} (hY : Y ∈ OptimalSubvarieties.integralBound 𝔩) : ∃ c, ConeCondition c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := aevalIff_7.1 (h A hA); exact ⟨_, hc.matrixInProof_23⟩
  | zero => exact ⟨0, coneCondition_4⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem aevalIffImp_2 {A : matrixSymplecticGroup (g + r) ℚ} (h : LowLieCondition A) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : LowLieCondition (castMatrixMatrix ℚ γ A) :=
  aevalIff_7.2 ((aevalIff_7.1 h).imp fun _ h => h.AdImpl k)
theorem matrixIdentity_25 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrixIdentity_98 {m n : Type} (A B : Matrix m n ℝ) : matrixInProof_12 (A - B) = matrixInProof_12 A - matrixInProof_12 B := by ext; simp [matrixInProof_12]
theorem matrixIdentity_488 {m n : Type} (A : Matrix m n ℚ) : matrixInProof_12 (matrixInProof_23 ℝ A) = matrixInProof_23 ℂ A := by ext; simp [matrixInProof_12]
theorem matrixIdentity_1336 {G : ℕ} (γ : submoduleAddSubmonoid G) (A : matrixSymplecticGroup G ℝ) : matrixInProof_12 (castMatrixMatrix ℝ γ A) = castMatrixMatrix ℂ γ (matrixInProof_12 A) := by
  rw [castMatrixMatrix, matrixIdentity_25, matrixIdentity_25, ← matrixEqCastMatrix (K := ℝ) γ, ← matrixEqCastMatrix (K := ℝ) γ⁻¹, matrixIdentity_488, matrixIdentity_488, matrixEqCastMatrix, matrixEqCastMatrix]; rfl

namespace frameInProof
variable (F : frameInProof) {T : Pt (g + r)} {𝔲 : Sub r}
include F
theorem subDep_2 (h : T ∈ detEqUniv g r) : OptimalSubvarieties.IntegralIdentityLogCondition (OptimalSubvarieties.subDep T) T := ((F.sizeInProof g r).2.2 T h).1
theorem subDepLeU (h : T ∈ detEqUniv g r) {𝔥 : Lie (g + r)} (k : grImpl T ∈ OptimalSubvarieties.integralBound 𝔥) : OptimalSubvarieties.subDep T ≤ 𝔥 := ((F.sizeInProof g r).2.2 T h).2.1 𝔥 k
theorem lieInProof_15 (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) : OptimalSubvarieties.IntegralIdentityLogCondition (lieInProof_2 𝔲 T) T := (((F.sizeInProof g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem inlEqMvPolynomial {𝔥 : Lie (g + r)} (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T) : OptimalSubvarieties.SubSubmoduleCondition 𝔥 T := (((F.sizeInProof g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem subDepIff (h : T ∈ detEqUniv g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, LowLieCondition A) : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T ↔ OptimalSubvarieties.subDep T ≤ 𝔩.normalizer :=
  ((F.sizeInProof g r).2.2 T h).2.2.2.1 𝔩 k
theorem coneCondition (h : T ∈ detEqUniv g r) : ConeCondition (-I) (grImpl T) :=
  ⟨(existsConeCondition (F.subDep_2 h).2.1 (F.subDep_2 h).2.2).choose_spec.1, lowIffInl.1 (((F.modelInProof g r T h).2.1 _).2 rfl).2.2⟩
theorem addEqZero_4 (h : T ∈ detEqUniv g r) : grImpl T * grImpl T = -1 := by
  have d := (F.modelInProof g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold grImpl
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) vEqZero T * D * nonsing_inv_mul _ d * D * (vEqZero T)⁻¹ + vEqZero T * e * (vEqZero T)⁻¹
    - mul_nonsing_inv _ d
theorem coeffMembershipEqB {R : Type} [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : OptimalSubvarieties.subringInProof_9 g r R) (S : subalgebraInProof_3 r R) : coeffMembership (analyticAtIdentity c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem coeffMembershipEqMatrix (h : T ∈ detEqUniv g r) : coeffMembership (grImpl T) = matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) := by rw [(F.modelInProof g r T h).2.2.1, F.coeffMembershipEqB]
theorem natDegreeEqEval {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : mapMatrixIdentity_2 (derivationInProof γ.1) := ((F.prodEqMul g r).2.2.1 γ k).1
theorem arithmeticActionIdentity_9 {G : ℕ} (γ : matrixSymplecticGroup G ℤ) (τ : Pt G) : arithmeticActionImpl γ τ = castToBlocks (derivationInProof γ) τ := (F.l2Impl G).1 γ τ
theorem arithmeticActionIdentity_24 (h : T ∈ detEqUniv g r) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) :
    arithmeticActionImpl γ.1 T ∈ detEqUniv g r ∧ grImpl (arithmeticActionImpl γ.1 T) = castMatrixMatrix ℂ γ (grImpl T) := by
  obtain ⟨a, b, -⟩ := (F.modelInProof g r T h).2.2.2 _ (F.natDegreeEqEval k)
  rw [F.arithmeticActionIdentity_9, b, show OptimalSubvarieties.toC (derivationInProof γ.1) = castMatrix ℂ γ from matrixEqCastMatrix γ, castMatrixIdentity_2]
  exact ⟨a, rfl⟩
theorem arithmeticActionIdentity_54 (h : T ∈ detEqUniv g r) {γ δ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) (k' : baseVarInProof δ) :
    arithmeticActionImpl (γ * δ).1 T = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 T) := by
  rw [F.arithmeticActionIdentity_9, F.arithmeticActionIdentity_9, F.arithmeticActionIdentity_9, Submonoid.coe_mul, GaloisOrbitLemmas.G.mulIdentity_12]
  exact ((F.modelInProof g r T h).2.2.2 _ (F.natDegreeEqEval k')).2.2 _ (F.natDegreeEqEval k)
theorem arithmeticActionEqX (h : T ∈ detEqUniv g r) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : arithmeticActionImpl (γ⁻¹).1 (arithmeticActionImpl γ.1 T) = T := by
  rw [← F.arithmeticActionIdentity_54 h (baseVarInProof_3 k) k, inv_mul_cancel, GaloisOrbitLemmas.G.arithmeticActionEqEval F.l2Impl]
theorem actIdentity_3 (h : T ∈ detEqUniv g r) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) {γ₀ : submoduleAddSubmonoid g} (e : γ₀.1 = coeffMembership γ.1) :
    rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) := by
  obtain ⟨a, b⟩ := F.arithmeticActionIdentity_24 h k
  obtain ⟨c, d⟩ := toRIdentity F.l2Impl γ₀ (τ := rankLeMinpoly T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change matrixInProof_12 (ofRealIdentity (rankLeMinpoly _)) = matrixInProof_12 _
  rw [← F.coeffMembershipEqMatrix a, b, coeffMembershipIdentity_8 (F.coneCondition h) k e, F.coeffMembershipEqMatrix h, d, matrixIdentity_1336]
theorem continuousAtInProof_2 : ContinuousOn grImpl (detEqUniv g r) := fun T h => by
  have c1 : Continuous (matrixInProof_37 : Pt (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (vEqZero : Pt (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [vEqZero] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [vEqZero] using continuous_const
  have e : (fun T : Pt (g + r) => (vEqZero T)⁻¹) = fun T => ((vEqZero T).det)⁻¹ • (vEqZero T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have c3Impl : ContinuousAt (fun T : Pt (g + r) => (vEqZero T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.modelInProof g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul c3Impl).continuousWithinAt
theorem coeffMembershipIdentity_6 {R : Type} [Field R] {c : R} {A : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) :
    ∃ (v : OptimalSubvarieties.subringInProof_9 g r R) (S : subalgebraInProof_3 r R), SubringIsHomogeneousOneData (coeffMembership A) ∧ S.IsSymm ∧ A = analyticAtIdentity (-c) (coeffMembership A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact lowIffInl.2 h.2⟩
  have : coeffMembership A = a := by rw [h3, F.coeffMembershipEqB]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem mulEqAdd_4 {R : Type} [Field R] (c c' : R) {a a' : matrixSymplecticGroup g R} (v v' : OptimalSubvarieties.subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R) (h : SubringIsHomogeneousOneData a)
    (h' : SubringIsHomogeneousOneData a') : analyticAtIdentity c a v S * analyticAtIdentity c' a' v' S' - analyticAtIdentity c' a' v' S' * analyticAtIdentity c a v S =
      analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem mulMembership_47 {A u : matrixSymplecticGroup (g + r) ℚ} (h : LowLieCondition A) (hu : u ∈ detNeAlgebraMap g 𝔲) : A * u - u * A ∈ detNeAlgebraMap g 𝔲 := by
  obtain ⟨c, h⟩ := aevalIff_7.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.coeffMembershipIdentity_6 h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.mulEqAdd_4 _ _ _ _ _ _ h1 filterUpwardsEventuallyGeAtTopGt]
  simp [bkImpl]
theorem lieLeL (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) : lieInProof_2 𝔲 T ≤ closedBallMembership 𝔲 T := fun A hA =>
  lieIff.2 ⟨fun _ hb => wMembership hA hb, (F.lieInProof_15 h u).2.1 A hA⟩
theorem lieIffLie (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) : OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership 𝔲 T) T :=
  ⟨h, fun _ hA => (lieIff.1 hA).2, integralBoundLeLinearMap (F.lieLeL h u) (F.lieInProof_15 h u).2.2⟩
theorem mulMemIntegralBound (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) {Y : matrixSymplecticGroup (g + r) ℂ} (k : Y ∈ OptimalSubvarieties.integralBound (closedBallMembership 𝔲 T)) :
    Y * grImpl T - grImpl T * Y ∈ OptimalSubvarieties.integralBound (lieInProof_2 𝔲 T) := valueEqZero_49 (fun _ hA => (lieIff.1 hA).1) Y k _ (F.lieInProof_15 h u).2.2
theorem aMembership_24 (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) {A : matrixSymplecticGroup (g + r) ℚ} (hA : LowLieCondition A)
    (k : matrixInProof_23 ℂ A * grImpl T - grImpl T * matrixInProof_23 ℂ A ∈ OptimalSubvarieties.integralBound (closedBallMembership 𝔲 T)) : A ∈ closedBallMembership 𝔲 T := by
  have k2Impl := F.mulMemIntegralBound h u (integralBoundLeLinearMap (F.lieLeL h u) (F.mulMemIntegralBound h u k))
  have k3 : matrixInProof_23 ℂ A * grImpl T - grImpl T * matrixInProof_23 ℂ A ∈ OptimalSubvarieties.integralBound (lieInProof_2 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem k2Impl using 1
    have s := F.addEqZero_4 h
    generalize grImpl T = j at *
    generalize matrixInProof_23 ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : lieInProof_2 𝔲 T ≤ mulEqDiagonal A (lieInProof_2 𝔲 T) := sup_le (F.subDepLeU h (yMemSubmoduleMatrix (F.lieInProof_15 h u).2.2 k3)) fun x hx =>
    ⟨(le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 T) hx, (le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 T) (F.mulMembership_47 hA hx)⟩
  exact lieIff.2 ⟨fun b hb => (this hb).2, hA⟩
theorem aMembership_17 (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) {A : matrixSymplecticGroup (g + r) ℚ} (hA : LowLieCondition A) (k : A ∈ (closedBallMembership 𝔲 T).normalizer) :
    A ∈ closedBallMembership 𝔲 T := F.aMembership_24 h u hA (valueEqZero_49 (fun _ hA => normalizerIffMul_2.1 hA) _ (toCMemIntegralBound_2 k) _ (F.lieIffLie h u).2.2)
theorem submoduleSubmoduleInclusion_3 (h : T ∈ detEqUniv g r) (u : IsSymmSubCondition 𝔲) : OptimalSubvarieties.submoduleSubmodule (closedBallMembership 𝔲 T) T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T := by
  refine ((F.modelInProof_5 g r _ T (F.inlEqMvPolynomial (F.lieIffLie h u))).2.2.2.1 _ (F.inlEqMvPolynomial (F.lieInProof_15 h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.lieLeL h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : grImpl T * matrixInProof_37 T = I • matrixInProof_37 T := (((F.modelInProof g r T h).2.1 _).2 rfl).1
  have e : matrixInProof_36 T = (matrixInProof_37 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [matrixInProof_37, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [matrixInProof_36]
  have r2 : matrixInProof_36 T * grImpl T = -(I • matrixInProof_36 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.coneCondition h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : matrixSymplecticGroup (g + r) ℂ →ₗ[ℂ] Pt (g + r) :=
    ⟨⟨fun Y => matrixInProof_36 T * Y * matrixInProof_37 T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : matrixInProof_36 T * (matrixInProof_23 ℂ A * grImpl T - grImpl T * matrixInProof_23 ℂ A) * matrixInProof_37 T ∈ evalEqCoeff (lieInProof_2 𝔲 T) T :=
    vMembership_3 (U := (lieInProof_2 𝔲 T).toSubmodule) f (evalEqCoeff (lieInProof_2 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.mulMemIntegralBound h u (toCMemIntegralBound_2 hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (grImpl T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (grImpl T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem derivationLie (h : T ∈ detEqUniv g r) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) (lieInProof_2 𝔲 T) (lieInProof_2 𝔲 (arithmeticActionImpl γ.1 T)) := by
  rw [F.arithmeticActionIdentity_9]; exact (F.modelInProof_3 g r _ (F.natDegreeEqEval k)).2.2.1 𝔲 T h
theorem derivationArithmeticAction (h : T ∈ detEqUniv g r) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) (closedBallMembership 𝔲 T) (closedBallMembership 𝔲 (arithmeticActionImpl γ.1 T)) := by
  have c := iffDerivationCastMatrix (F.derivationLie (𝔲 := 𝔲) h k)
  refine factorialMat fun A => ?_
  rw [lieIff, lieIff]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, aevalIffImp_2 b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (castMatrixMatrix ℚ γ⁻¹ x) ((c _).2 (by rwa [xIdentity_20])))
    rwa [mulIdentity_264, xIdentity_20] at this
  · rw [c, mulIdentity_264]; exact a _ ((c x).1 hx)
  · have := aevalIffImp_2 b (baseVarInProof_3 k)
    rwa [xIdentity_18] at this
theorem expGt_5 (h : T ∈ detEqUniv g r) : ∃ w ∈ OptimalSubvarieties.subDep T, ConeCondition (-1) w ∧ coeffMembership w = 0 := by
  obtain ⟨l, hl⟩ := oneIdentity_156 ℝ
  refine ⟨_, algebraMapIff_5.1 (F.subDep_2 h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.coneCondition h).matrixIdentity_5 (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (coeffMembership (grImpl T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : matrixSymplecticGroup g ℚ)
    rw [F.coeffMembershipEqMatrix h]; ext; simp [matrixInProof_12]
end frameInProof

end OptimalSubvarieties.ThetaGaloisOrbits.G
