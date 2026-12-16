import P.SiegelModularVarieties.ProductLieSubalgebras.CoeffSupportCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem castMatrixIdentity_5 {R : Type} [CommRing R] {G : ℕ} (γ δ : submoduleAddSubmonoid G) : castMatrixMatrix R γ (castMatrix R δ - 1) = castMatrix R (γ * δ * γ⁻¹) - 1 := by
  rw [castMatrixMatrix, mul_sub, sub_mul, mul_one, castMatrixEqOne_4, castMatrixIdentity, castMatrixIdentity]
theorem mulMemOfReal {R : Type} [CommRing R] {G : ℕ} {δ : submoduleAddSubmonoid G} (h : (castMatrix R δ - 1) * (castMatrix R δ - 1) = 0) (y : matrixSymplecticGroup G R) :
    2 • ((castMatrix R δ - 1) * y - y * (castMatrix R δ - 1)) = castMatrixMatrix R δ y - castMatrixMatrix R δ⁻¹ y ∧ 2 • (castMatrixMatrix R δ y - y) =
      2 • ((castMatrix R δ - 1) * y - y * (castMatrix R δ - 1)) + ((castMatrix R δ - 1) * ((castMatrix R δ - 1) * y - y * (castMatrix R δ - 1)) -
        ((castMatrix R δ - 1) * y - y * (castMatrix R δ - 1)) * (castMatrix R δ - 1)) := by
  have e : castMatrix R δ⁻¹ = 1 - (castMatrix R δ - 1) := by
    linear_combination (norm := noncomm_ring) castMatrix R δ⁻¹ * h - castMatrixEqOne_2 (R := R) δ * (castMatrix R δ - 1 - 1)
  rw [castMatrixMatrix, castMatrixMatrix, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem addSubgroupMembership_6 {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem matrixEqCastMatrix_3 {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : submoduleAddSubmonoid G) : matrixInProof_23 K (castMatrix ℚ δ - 1) = castMatrix K δ - 1 := by
  rw [matrixIdentity_100, matrixEqOne_14, matrixEqCastMatrix]

theorem toSubmoduleEqSubmodule {G : Type} [Group G] {π : Bool → G →* submoduleAddSubmonoid g} {𝒯} (D : FamImpl π 𝒯) (R : G)
    (h1 : ∀ γ, (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) * (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, SubringIsHomogeneousOneData (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, SiegelModularVarieties.SubSubmoduleCondition 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, castMatrixMatrix ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨castMatrixMatrix ℚ (π true γ), addIdentity_267 _⟩, subIdentityMulIdentityEq _⟩ : matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((castMatrixIdentity_5 _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := lieInProof_8 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (mulMemOfReal (h1 δ) b).1] at this
      exact addSubgroupMembership_6 (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact filterUpwardsEventuallyGeAtTopGt
    | add x y _ _ a b => exact addGt_39 a b
    | smul c x _ a => exact smulNeZeroImpMem c a
  · obtain ⟨Z, z1Impl, z2Impl⟩ := D.split true
    have k1Impl := z2Impl (submoduleInProof_2 𝒰) (fun γ => submoduleMembership_48 (st γ)) τ hτ _ (toRMemSubmodule_2 hA)
    have k2Impl : Z * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * Z = 0 := matrixMemV (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := z1Impl (γ * R * γ⁻¹)
      have e' := castMatrixEqOne_2 (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * matrixInProof_23 ℝ _ - matrixInProof_23 ℝ _ * Z = 0
      rw [matrixEqCastMatrix_3]
      unfold castMatrixMatrix at e
      generalize castMatrix ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize castMatrix ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert k1Impl using 1
    change _ * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * _ = _ * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * _
    linear_combination (norm := noncomm_ring) k2Impl

theorem mulEqToSubmodule (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) {a s : Pt g} {𝒰 𝔥 : Lie g} {S : Set (matrixSymplecticGroup g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (sumLeMul : SiegelModularVarieties.SubSubmoduleCondition 𝒰 a) (evalEqOne : SiegelModularVarieties.SubSubmoduleCondition 𝒰 s)
    (mulBoundInProof : ∀ x ∈ S, x ∈ (SiegelModularVarieties.subDep a).normalizer) (ssImpl : ∀ x ∈ S, x ∈ (SiegelModularVarieties.subDep s).normalizer) (maxNonnegative : ofRealIdentity s ∈ submoduleInProof_2 (SiegelModularVarieties.subDep a))
    (ha : SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 a) (hn : 𝔥 ≤ (SiegelModularVarieties.subDep a).normalizer) : ∃ (ε : matrixSymplecticGroup g ℚ) (𝔨 : Lie g), CoeffSupportCondition 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (matrixInProof_89 ε) ∧ MatrixMatrixCondition 𝔨 ∧ matrixInProof_23 ℝ ε * ofRealIdentity s ∈ submoduleInProof_2 𝔨 ∧ SiegelModularVarieties.submoduleSubmodule 𝔨 s ⊆ SiegelModularVarieties.submoduleSubmodule (SiegelModularVarieties.subDep s) s := by
  obtain ⟨ε, E⟩ := inlEqOne l1 sumLeMul
  have idealMvPowerSeries_4 : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have liftInProof_8 : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (logLeMul g).2.2.2.2 a sumLeMul.1
  have as := ((logLeMul g).2.2.2.2 s evalEqOne.1).1
  have u1 : 𝒰 ≤ SiegelModularVarieties.subDep a := liftInProof_8 _ fun x hx => xIdentity_63 l1 logLeMul addBound_3 am (sumLeMul.2.1 x (idealMvPowerSeries_4 x hx)) (sq x hx) (mulBoundInProof x hx)
  have primrecGtUnpair := submoduleMembership_28 (U := SiegelModularVarieties.subDep a) fun A hA => normalizerIffMul_2.1 (lm _ (((logLeMul g).2.2.1 𝒰 _).2 sumLeMul.2.2) hA)
  have wittVector := submoduleMembership_28 (U := 𝔥) fun A hA => normalizerIffMul_2.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 s := ⟨evalEqOne.1, ha.2.1, submoduleBound u4 maxNonnegative⟩
  have e3Impl : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, z1Impl, z2Impl, -⟩ := oneLtLog l1 addBound_3 (submoduleSubmoduleIdentity am) (wittVector (matrixInProof_23 ℝ A) (toRMemSubmodule_2 hA))
    convert primrecGtUnpair _ z1Impl y hy using 1
    linear_combination (norm := noncomm_ring) (z2Impl y (submoduleBound u1 hy)).1
  have subalgebraMatrixOfReal : ∀ X ∈ submoduleInProof_2 𝔥, matrixInProof_23 ℝ ε * X - X * matrixInProof_23 ℝ ε = 0 := submoduleMembership_17 (U := ⊥) fun A hA => by
    change matrixInProof_23 ℝ ε * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * matrixInProof_23 ℝ ε = 0
    rw [← matrixIdentity_79, ← matrixIdentity_79, e3Impl A hA, sub_self]
  let 𝔨 : Lie g := lieInProof_8 (· ∈ 𝔥.toSubmodule.map (matrixInProof_89 ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, wMembership hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * e3Impl B hB * A - ε * e3Impl A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ submoduleInProof_2 𝔥, matrixInProof_23 ℝ ε * X ∈ submoduleInProof_2 𝔨 := uMembership_3 (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change matrixInProof_23 ℝ ε * matrixInProof_23 ℝ A ∈ _
    rw [← matrixIdentity_79]; exact toRMemSubmodule_2 (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : MatrixMatrixCondition 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold SubringIsHomogeneousOneData at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * e3Impl A hA
  have subringInProof_20 := subalgebraMatrixOfReal _ hs.2.2
  have sq' := ((l1 g).1 s evalEqOne.1).1
  have mulIdentity_16 : SiegelModularVarieties.SubSubmoduleCondition 𝔨 s := ⟨evalEqOne.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((submoduleSubmoduleIdentity hs).2.2 A hA) using 1
    change _ * matrixInProof_23 ℝ (ε * A) - matrixInProof_23 ℝ (ε * A) * _ = _ * (_ * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * _)
    rw [matrixIdentity_79]
    linear_combination (norm := noncomm_ring) -(subringInProof_20 * matrixInProof_23 ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), injectiveMatrix_2 (K := ℝ) ((matrixIdentity_79 ε x).trans (E.unit _ (toRMemSubmodule_2 hx)))⟩,
    e3Impl, fun φ h => E.comm φ (submoduleMembership_17 fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((dimInProof_3 g 𝔨 s mulIdentity_16).2.2.2.1 _ (submoduleSubmoduleIdentity as)).1.2 fun Y ⟨y1Impl, y2⟩ => ?_⟩
  · change matrixInProof_23 ℝ φ * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * matrixInProof_23 ℝ φ ∈ _
    rw [← matrixIdentity_79, ← matrixIdentity_79, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change ofRealIdentity s * Y + Y * ofRealIdentity s = 0 at y2
    refine yMemSubmodule_5 sq' as.2.2 y2 (submoduleMembership_28 (fun A hA => normalizerIffMul_2.1 (liftInProof_8 _ ssImpl hA)) Y (addSubgroupMembership_6 ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (submoduleInProof_2 𝔥).map (LinearMap.mulLeft ℝ (matrixInProof_23 ℝ ε)) := uMembership_3 LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, toRMemSubmodule_2 hA, (matrixIdentity_79 ε A).symm⟩) Y y1Impl
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have x2Impl := add_mem x1 ((addBound_3 g 𝔥 s (submoduleSubmoduleIdentity hs)).1 X x1)
    have powBoundInProof_2 : ofRealIdentity s * (X + ofRealIdentity s * X * ofRealIdentity s) + (X + ofRealIdentity s * X * ofRealIdentity s) * ofRealIdentity s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * ofRealIdentity s + ofRealIdentity s * X * sq'
    obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := oneLtLog l1 addBound_3 evalEqOne (primrecGtUnpair _ (yMemSubmodule_5 sq' maxNonnegative powBoundInProof_2 (wittVector _ x2Impl _ maxNonnegative)))
    have finCasesExacts := E.kill _ z fun x hx => matrixMemV (LinearMap.mulRight ℝ z) ⊥ (fun x hx => normLePadicAlgCl l1 logLeMul addBound_3 evalEqOne (powMemAddSubmonoid powBoundInProof_2)
      (fun y hy => (z2Impl y hy).1) (toRMemSubmodule_2 (idealMvPowerSeries_4 x hx)) (by rw [← matrixIdentity_79, sq x hx, matrixEqZero_18])) x (hS.le hx)
    convert z1Impl using 1
    linear_combination (norm := noncomm_ring) E.unit _ z1Impl + finCasesExacts - subringInProof_20 * X * ofRealIdentity s - y2 * ofRealIdentity s + matrixInProof_23 ℝ ε * X * sq'

end OptimalSubvarieties.ThetaGaloisOrbits.G
