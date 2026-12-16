import P.MumfordTateHeights.EffectiveLieBounds.SmoothHypersurfaces
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem fromBlocksIdentity_4 (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (S c d : subalgebraInProof_3 r R) (x y) :
    detEqFromCols a v v' S c d (e3Impl g r x) (e3Impl g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def matrixInProof_453 (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev depInProof_5 (R : Type) [CommRing R] : matrixSymplecticGroup (g + r) R →ₗ[R] matrixSymplecticGroup g R := matrixInProof_453 R (fun i => e3Impl g r (.inl i)) fun i => e3Impl g r (.inl i)
abbrev submoduleZMod_9 (R : Type) [CommRing R] : matrixSymplecticGroup (g + r) R →ₗ[R] subringInProof_9 g r R :=
  matrixInProof_453 R (fun i => e3Impl g r (.inl i)) fun j => e3Impl g r (.inr (.inr j))
abbrev placeValuationIdentity (R : Type) [CommRing R] : matrixSymplecticGroup (g + r) R →ₗ[R] subalgebraInProof_3 r R :=
  matrixInProof_453 R (fun i => e3Impl g r (.inr (.inl i))) fun j => e3Impl g r (.inr (.inr j))
variable (c c' : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R)
theorem depEqA : depInProof_5 R (analyticAtIdentity c a v S) = a := Matrix.ext fun _ _ => fromBlocksIdentity_4 ..
theorem submoduleZModEqV : submoduleZMod_9 R (analyticAtIdentity c a v S) = v := Matrix.ext fun _ _ => fromBlocksIdentity_4 ..
theorem sIdentity_32 : placeValuationIdentity R (analyticAtIdentity c a v S) = S := Matrix.ext fun _ _ => fromBlocksIdentity_4 ..
theorem inrEqC (j : Fin r) : analyticAtIdentity c a v S (e3Impl g r (.inr (.inr j))) (e3Impl g r (.inr (.inr j))) = c :=
  (fromBlocksIdentity_4 ..).trans (by simp)
def subringSubalgebra (R : Type) [Field R] : subringInProof_9 g r R →ₗ[R] subringInProof_9 g r R →ₗ[R] subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem reindexIdentity : bkImpl v v' = subringSubalgebra R v v' := rfl
theorem negSubSubringEq : bkImpl v v' = -bkImpl v' v := (neg_sub _ _).symm
theorem valueEqZero_72 : subringSubalgebra R v v = 0 := sub_self _
theorem valueEqZero_73 : bkImpl v 0 = 0 := (subringSubalgebra R v).map_zero
theorem valueEqZero_209 : bkImpl 0 v = 0 := by rw [negSubSubringEq, valueEqZero_73, neg_zero]
theorem filterUpwardsEventuallyGeAtTopGt : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g R) := by simp [SubringIsHomogeneousOneData]
variable (m1 : SubringSubalgebraCondition)
include m1
theorem bIdentity_2 : analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem addIdentity_33 : analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem existsAevalCompAevalApply : analyticAtIdentity c a v S - analyticAtIdentity c' a' v' S' = analyticAtIdentity (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem subringEqZero : analyticAtIdentity (0 : R) 0 (0 : subringInProof_9 g r R) 0 = 0 := by
  simpa only [sub_self] using (existsAevalCompAevalApply (0 : R) 0 0 0 (0 : subringInProof_9 g r R) 0 0 0 m1).symm
theorem mulIdentity_42 : c' • analyticAtIdentity c a v S = analyticAtIdentity (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, subringEqZero m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem isSymmInProof_2 : (bkImpl v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem mulEqAdd_4 (h : SubringIsHomogeneousOneData a) (h' : SubringIsHomogeneousOneData a') : ⁅analyticAtIdentity c a v S, analyticAtIdentity c' a' v' S'⁆ =
    analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def subringSubalgebra_2 (R : Type) [Field R] (m1 : SubringSubalgebraCondition) : (R × matrixSymplecticGroup g R × subringInProof_9 g r R × subalgebraInProof_3 r R) →ₗ[R] matrixSymplecticGroup (g + r) R where
  toFun x := analyticAtIdentity x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (addIdentity_33 _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (mulIdentity_42 _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : matrixSymplecticGroup G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem mulIdentity_642 (h : IsUnit α.det) (A B : matrixSymplecticGroup G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem mulEqA (h : IsUnit α.det) (A : matrixSymplecticGroup G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def lieInProof_12 (α : matrixSymplecticGroup G ℚ) : matrixSymplecticGroup G ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem existsDerivation (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, numberFieldHeight α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (lieInProof_12 α), fun {x y} hx hy => 
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (mulIdentity_642 h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem derivationInProof_5 (h : IsUnit α.det) (c : numberFieldHeight α 𝔩 𝔪) : numberFieldHeight α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, mulEqA h]
theorem existsExistsDerivationIsUnitNonsing (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, numberFieldHeight α 𝔩 𝔪 :=
  (existsDerivation (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ derivationInProof_5 (isUnit_nonsing_inv_det _ h) c
theorem aInProof_3 (c : numberFieldHeight α 𝔩 𝔪) (c' : numberFieldHeight β 𝔪 𝔫) : numberFieldHeight (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem normalizerInProof_2 (h : IsUnit α.det) (c : numberFieldHeight α 𝔩 𝔪) : numberFieldHeight α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← mulEqA h B, ← mulIdentity_642 h, ← c]
    exact hA _ ((c _).2 (by rwa [mulEqA h]))
  · rw [c, mulIdentity_642 h]
    exact hA _ ((c _).1 hB)
theorem iffDerivationMatrix {lieInProof_138 submoduleInProof_681 : Lie G} (h : IsUnit α.det) (c : numberFieldHeight α 𝔩 𝔪) (c' : numberFieldHeight α lieInProof_138 submoduleInProof_681) : 𝔩 ≤ lieInProof_138 ↔ 𝔪 ≤ submoduleInProof_681 :=
  ⟨fun hl B hB => by
    rw [← mulEqA h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem mulEqOne_9 (γ : submoduleAddSubmonoid G) : (derivationInProof γ.1)⁻¹ = derivationInProof γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (aevalIdentityIdentity_30 ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem isUnitDet_6 {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : SubringSubalgebraCondition) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : matrixSymplecticGroup g ℚ} {v : subringInProof_9 g r ℚ} {S : subalgebraInProof_3 r ℚ}
include m1
theorem aevalIff_7 {A : matrixSymplecticGroup (g + r) ℚ} : LowLieCondition A ↔ ∃ c a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem isSymmInProof_4 (h : LowLieCondition (analyticAtIdentity c a v S)) : SubringIsHomogeneousOneData a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (aevalIff_7 m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (bIdentity_2 _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem iffSubmoduleSpanLe_2 : v ∈ valuationEqOne_3 𝔨 ↔ analyticAtIdentity 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (subringSubalgebra_2 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem iffSubmoduleSpanLe : S ∈ subInProof_7 𝔨 ↔ analyticAtIdentity 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (subringSubalgebra_2 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem valuationBoundIff_2 (hp : ∀ A ∈ 𝔨, LowLieCondition A) : a ∈ valuationBound_7 𝔨 ↔ analyticAtIdentity 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (subringSubalgebra_2 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅analyticAtIdentity 0 x 0 0, analyticAtIdentity 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [mulEqAdd_4 _ _ _ _ _ _ m1 (isSymmInProof_4 m1 (hp (analyticAtIdentity 0 x 0 0) hx)).1 (isSymmInProof_4 m1 (hp (analyticAtIdentity 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, valueEqZero_73] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem submoduleIdentity (hp : ∀ A ∈ 𝔨, LowLieCondition A) (hw : submatrixIdentity_2 g r ∈ 𝔨.normalizer) (h : analyticAtIdentity c a v S ∈ 𝔨) :
    analyticAtIdentity c a 0 0 ∈ 𝔨 ∧ v ∈ valuationEqOne_3 𝔨 ∧ S ∈ subInProof_7 𝔨 := by
  have key : ∀ c a v S, analyticAtIdentity c a v S ∈ 𝔨 → analyticAtIdentity 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [submatrixIdentity_2, mulEqAdd_4 _ _ _ _ _ _ m1 (isSymmInProof_4 m1 (hp _ h)).1 filterUpwardsEventuallyGeAtTopGt] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, valueEqZero_73, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((iffSubmoduleSpanLe m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((iffSubmoduleSpanLe m1).1 h4)
  simp only [existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (iffSubmoduleSpanLe_2 m1).2 h3, h4⟩
theorem aMemSubring (h : analyticAtIdentity c a 0 0 ∈ 𝔨) (hvImpl : v ∈ valuationEqOne_3 𝔨) (hS : S ∈ subInProof_7 𝔨) : analyticAtIdentity c a v S ∈ 𝔨 := by
  simpa only [addIdentity_33 _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((iffSubmoduleSpanLe_2 m1).1 hvImpl)) ((iffSubmoduleSpanLe m1).1 hS)
def submoduleInProof_105 (p : Submodule ℚ ℚ) (q : Submodule ℚ (matrixSymplecticGroup g ℚ)) (s : Submodule ℚ (subringInProof_9 g r ℚ)) : Submodule ℚ (matrixSymplecticGroup (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (subringSubalgebra_2 ℚ m1)
theorem submoduleIff_31 {p q s} {A : matrixSymplecticGroup (g + r) ℚ} : A ∈ submoduleInProof_105 m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, analyticAtIdentity c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (prodEqMul : CharZeroSymplecticGroupCondition) {γ : matrixSymplecticGroup g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm)
include prodEqMul hγ hs
omit m1 in
theorem mulMembership_2 : mapMatrixIdentity_2 (mulMembership γ b s) := (((prodEqMul g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem mulMembershipEqAdd (c : ℚ) (ha : SubringIsHomogeneousOneData a) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) : mulMembership γ b s * analyticAtIdentity c a v S * (mulMembership γ b s)⁻¹ =
    analyticAtIdentity c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + bkImpl b (γ * v) - (2 : ℚ)⁻¹ • bkImpl b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((prodEqMul g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (isUnitDet_6 (mulMembership_2 prodEqMul hγ b hs))]
omit m1 in
theorem mulMembershipEqAdd_2 (c : ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) : mulMembership γ b s * analyticAtIdentity c 0 v S * (mulMembership γ b s)⁻¹ =
    analyticAtIdentity c 0 (γ * v + c • b) (S + bkImpl b (γ * v) + (2 * c) • s) := by
  simp only [mulMembershipEqAdd prodEqMul hγ b hs c filterUpwardsEventuallyGeAtTopGt, Matrix.mul_zero, Matrix.zero_mul, sub_zero, valueEqZero_73, smul_zero]
theorem pNeNatDegree_2 (hp : ∀ A ∈ 𝔨, LowLieCondition A) (cjImpl : numberFieldHeight (mulMembership γ b s) 𝔨 𝔪) (h : analyticAtIdentity c a v S ∈ 𝔪) : ∃ v' S',
    analyticAtIdentity c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ analyticAtIdentity c (γ⁻¹ * a * γ) v' S' = (mulMembership γ b s)⁻¹ * analyticAtIdentity c a v S * mulMembership γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := isUnitDet_6 (mulMembership_2 prodEqMul hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (cjImpl ((mulMembership γ b s)⁻¹ * analyticAtIdentity c a v S * mulMembership γ b s)).2 (by rwa [mulEqA hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (aevalIff_7 m1).1 (hp _ h1)
  have e1 := mulEqA hu (analyticAtIdentity c a v S)
  rw [e, mulMembershipEqAdd prodEqMul hγ b hs c' h2] at e1
  have e2 : analyticAtIdentity c' a' v' S' = analyticAtIdentity c a' v' S' :=
    (bIdentity_2 _ _ _ _ _ _ _ _ m1).2 ⟨((bIdentity_2 _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have e3Impl := mulEqA hu (analyticAtIdentity c a v S)
  rw [e, e2, mulMembershipEqAdd prodEqMul hγ b hs c h2, bIdentity_2 _ _ _ _ _ _ _ _ m1] at e3Impl
  obtain ⟨-, a1, a2, a3⟩ := e3Impl
  have a4Impl : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [a4Impl]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, valueEqZero_73, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, valueEqZero_73, add_zero] at a3

end OptimalSubvarieties.PolynomialBounds
