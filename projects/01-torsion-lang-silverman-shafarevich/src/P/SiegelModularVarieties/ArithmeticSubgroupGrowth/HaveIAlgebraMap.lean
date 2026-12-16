import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.FromBlocksIdentity
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem uMembership_3 {𝔩 : Lie g} (f : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ) (U : Submodule ℝ (matrixSymplecticGroup g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ submoduleInProof_2 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem submoduleMembership_17 {𝔩 : Lie g} {x : matrixSymplecticGroup g ℝ} {U : Submodule ℝ (matrixSymplecticGroup g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ submoduleInProof_2 𝔩, x * Y - Y * x ∈ U := uMembership_3 (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem submoduleMembership_48 {α : submoduleAddSubmonoid g} {𝔩 lieInProof_138 : Lie g} (h : ∀ A ∈ 𝔩, castMatrixMatrix ℚ α A ∈ lieInProof_138) : ∀ Y ∈ submoduleInProof_2 𝔩, castMatrixMatrix ℝ α Y ∈ submoduleInProof_2 lieInProof_138 :=
  uMembership_3 (LinearMap.mulRight ℝ (castMatrix ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (castMatrix ℝ α)) _ fun A hA => by
    have := toRMemSubmodule_2 (h A hA)
    have e : ∀ β : submoduleAddSubmonoid g, toR (castMatrix ℚ β) = castMatrix ℝ β := fun β => toRDerivation β.1
    rwa [castMatrixMatrix, toRIdentity_2, toRIdentity_2, e, e] at this
theorem transposeSubTransposeMul {R : Type} [CommRing R] {x y : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData x) (k : SubringIsHomogeneousOneData y) : SubringIsHomogeneousOneData (x * y - y * x) := by
  simp only [SubringIsHomogeneousOneData, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem arithmeticEqMvPolynomial {𝔫 K : Lie g} {x : matrixSymplecticGroup g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem sMemEval (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) {G : Type} [Group G] {ρ : Bool → G →* submoduleAddSubmonoid g} {𝒯}
    (F : FamImpl ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : ofRealIdentity (s false) ∈ submoduleInProof_2 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ submoduleInProof_2 𝔫 ↔ SubringIsHomogeneousOneData Y ∧ ∀ γ, castMatrixMatrix ℝ (ρ false γ) Y ∈ submoduleInProof_2 𝔪) ∧ ∀ t ∈ 𝒯, SubSubmoduleCondition 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ submoduleInProof_2 𝔩 ↔ castMatrixMatrix ℝ (ρ false γ) Y ∈ submoduleInProof_2 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (mulVecLinArithmeticAction g _ ((l2Impl g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨submoduleMembership_48 (fun A hA => (iffDerivationCastMatrix h _).2 (by rwa [xIdentity_18])) Y, fun hY => ?_⟩⟩
    have := submoduleMembership_48 (fun A hA => (iffDerivationCastMatrix h A).1 hA) _ hY
    rwa [xIdentity_18] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (logLeMul g).2.1
  have mem : ∀ Y, Y ∈ submoduleInProof_2 (sInf (insert 𝔰 (Set.range f))) ↔ SubringIsHomogeneousOneData Y ∧ ∀ γ, castMatrixMatrix ℝ (ρ false γ) Y ∈ submoduleInProof_2 𝔪 := fun Y => by
    rw [(logLeMul g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, z1Impl, z2Impl⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ submoduleInProof_2 𝔫, castMatrixMatrix ℝ (ρ false γ) x ∈ submoduleInProof_2 𝔫 := fun γ x hx =>
    (mem _).2 ⟨transposeTransposeMul _ _ ((mem x).1 hx).1, fun δ => by rw [← mulIdentity_111, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ submoduleInProof_2 𝔫, x ∈ submoduleInProof_2 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, xIdentity_13] at this
  have e : ∀ x, Z * x - x * Z = (ofRealIdentity (s false) * x - x * ofRealIdentity (s false)) -
      ((ofRealIdentity (s false) - Z) * x - x * (ofRealIdentity (s false) - Z)) := fun x => by noncomm_ring
  have hx := toRMemSubmodule_2 hA
  have hZImpl : Z * toR A - toR A * Z ∈ submoduleInProof_2 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact transposeSubLinearCombination (transposeSubTransposeMul ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (z2Impl _ st s hs _ hx)).1,
    fun γ => by
    rw [subIdentity_25, mulIdentity_98, mulIdentity_98, z1Impl, e]
    exact sub_mem (((expLeNorm g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (z2Impl _ st s hs _ (st γ _ hx)))⟩
  convert add_mem hZImpl (z2Impl _ st t ht _ hx) using 1
  noncomm_ring

theorem haMem_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (colLeSpan : ContainsSpecialLinearCardCondition) :
    SubfieldAddSubmonoidCondition := fun g => by
  obtain ⟨c, colLeSpan⟩ := colLeSpan g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 lieInProof_140 N F s hs τ hτ ha ⟨x, x1, x2Impl, powBoundInProof_2⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, inlEqMvPolynomial⟩ := sMemEval l1 l2Impl expLeNorm logLeMul mulVecLinArithmeticAction F 𝔥.normalizer hs (submoduleBound 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, k1Impl, k2Impl, k3, k4⟩ := (dimInProof_2 g 𝔫 _).1 (inlEqMvPolynomial s hs)
  have pf := ((dimInProof_2 g 𝔨 _).2 k2Impl).2.1
  have hJImpl := ((l1 g).1 _ hn.1).1
  have analyticAtGtPolynomial : ∀ Y, Y ∈ normLeSingle (s false) ↔ ofRealIdentity (s false) * Y + Y * ofRealIdentity (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ subDep (s false) := k2Impl.2 _ fun Y ⟨y1Impl, y2⟩ => by
    have hRLeY := ((mem Y).1 (submoduleBound k1Impl y1Impl)).2 1
    rw [map_one, xIdentity_13] at hRLeY
    have maxInProof := submoduleMembership_17 (((logLeMul g).2.2.1 𝔥 Y).1 hRLeY) _ ha.1.2.2
    have ofRealInv := submoduleMembership_17 (x := ofRealIdentity (s false)) (U := submoduleInProof_2 (subDep (s false))) (fun A hA => by
      have := submoduleMembership_17 (x := toR A) (U := submoduleInProof_2 (subDep (s false))) (fun B hB => by
        have := toRMemSubmodule_2 (ha.2 A hA B hB)
        rwa [toRIdentity_5, toRIdentity_2, toRIdentity_2] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ maxInProof
    have hAddEqCastAdd := (analyticAtGtPolynomial Y).1 y2
    refine ((submoduleInProof_2 (subDep (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert ofRealInv using 1
    linear_combination (norm := noncomm_ring) hJImpl * Y + 3 * Y * hJImpl - 2 * hAddEqCastAdd * ofRealIdentity (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (dimInProof_5 g _).2.1 lieInProof_140 ha'.1
  have prodEqMul : 𝔨 ≤ lieInProof_140 := m1.trans (((logLeMul g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have maxLeMaxRightMap : subDep (τ false) ≤ 𝔫.normalizer :=
    ((logLeMul g).2.2.2.2 _ ha'.1.1).2 _ (((logLeMul g).2.2.1 𝔫 _).2 (inlEqMvPolynomial τ hτ).2.2)
  obtain ⟨N', n1, n2Impl⟩ := colLeSpan lieInProof_140 𝔨 _ N hn k2Impl.1 prodEqMul (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (arithmeticEqMvPolynomial pf (fun a h => k4 (arithmeticEqMvPolynomial pf (fun a h => maxLeMaxRightMap (ha'.2 y hy a (prodEqMul h))) k1Impl a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => powBoundInProof_2 ?_, k2Impl, m1, n2Impl, by exact_mod_cast n1⟩
  have := (((dimInProof_3 g 𝔫 _ (inlEqMvPolynomial s hs)).2.2.2.1 𝔨 k2Impl.1).1.1 k3.symm.subset)
    ⟨submoduleMembership_17 (inlEqMvPolynomial s hs).2.2 x ((mem x).2 ⟨x1, x2Impl⟩), (analyticAtGtPolynomial _).2 (by linear_combination (norm := noncomm_ring) hJImpl * x - x * hJImpl)⟩
  have z := uMembership_3 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem haveIAlgebraMap : CoefficientNormCondition := fun l1 l2Impl expLeNorm logLeMul _ dimInProof_3 dimInProof_2 dimInProof_5 mulVecLinArithmeticAction colLeSpan => haMem_2 l1 l2Impl expLeNorm logLeMul dimInProof_3 dimInProof_2 dimInProof_5 mulVecLinArithmeticAction colLeSpan

end SiegelModularVarieties.GaloisOrbitLemmas.G
