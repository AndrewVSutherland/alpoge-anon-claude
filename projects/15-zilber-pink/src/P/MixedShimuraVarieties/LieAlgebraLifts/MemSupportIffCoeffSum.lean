import P.MumfordTateHeights.EffectiveLieBounds.First
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
import P.MumfordTateHeights.ThetaFunctions.LtOfLeOfNeSubAddCancel
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem tendstoAtTop (l1 : coefficientNormImpl) (expLeNorm : SiegelModularVarieties.SubmoduleFinrankCondition) (addBound_3 : LieSubmoduleCondition) (addLePow_2 : GrpOverDetCondition) (powerSeriesCardLe : IsSymmMatrixCondition) (argumentInProof_5 : LieSubmoduleSubmoduleCondition_5) (dimInProof_3 : LieSubmoduleSubmoduleCondition) : powerSeries := by
  intro g 𝔫
  by_cases h : ∃ τ, SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (addBound_3 g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := SiegelModularVarieties.MumfordTateBounds.T.linearIndependentIff l1 expLeNorm addBound_3 addLePow_2 powerSeriesCardLe argumentInProof_5 dimInProof_3 g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem matrixOneApply : IBImpl 1 (J (Fin g) ℚ) := ⟨_, oneApplyAevalIdentityLe, aevalIdentityIdentity_22 ℚ⟩
theorem cardInProof_84 {X Y : ℕ} {x y : subringInProof_9 g r ℚ} (h : IBImpl X x) (h' : IBImpl Y y) :
    IBImpl (2 * (Fintype.card (idealMvPowerSeries_2 g) ^ 2 * (X * Y))) (bkImpl x y) :=
  (((h'.algebraicIndependentEqZero.mul matrixOneApply).mul h).intermediateFieldGt ((h.algebraicIndependentEqZero.mul matrixOneApply).mul h')).mono (le_of_eq (by ring))
theorem cardInProof_88 {X k : ℕ} {a : matrixSymplecticGroup g ℚ} {v : subringInProof_9 g r ℚ} {S : subalgebraInProof_3 r ℚ} (hk : k ≤ X) (ha : IBImpl X a) (hvImpl : IBImpl X v)
    (hS : IBImpl X S) : IBImpl (X + Fintype.card (idealMvPowerSeries_2 g) * (X * 1)) (analyticAtIdentity (k : ℚ) a v S) := iffMatrixMono.2 fun i j => by
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (idealMvPowerSeries_2 g) * (X * 1))
  have h1 : IBImpl _ ((k : ℚ) • (1 : subalgebraInProof_3 r ℚ)) := (matrixInProof_270.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (idealMvPowerSeries_2 g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [analyticAtIdentity, fromBlocksIdentity_4, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [iffMatrixMono.1 (ha.mono le) x y, h0, iffMatrixMono.1 (hvImpl.mono le) x y,
    iffMatrixMono.1 ((hvImpl.algebraicIndependentEqZero.mul matrixOneApply).existsCharZeroIsAlgClosed.mono (Nat.le_add_left _ _)) x y, iffMatrixMono.1 h1.existsCharZeroIsAlgClosed x y, iffMatrixMono.1 (hS.mono le) x y,
    h0, h0, iffMatrixMono.1 h1 x y]

theorem existsPolyLie_2 (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : subringInProof_9 g r ℚ)
    (W : subalgebraInProof_3 r ℚ), ConstVarSaturationData 𝔥 B L → 0 < q → q ≤ X → IBImpl X V → IBImpl X W → W.IsSymm →
      numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → SubmoduleSpanCondition 𝔥.toSubmodule X → SubmoduleSpanCondition B X → SubmoduleSpanCondition L X →
      SubmoduleSpanCondition 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (idealMvPowerSeries_2 g))
  have i2Impl := Poly.idImpl.mul .idImpl
  have i3Impl := (Poly.const 2).mul .idImpl
  have i4Impl := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.idImpl.mul h))
  have P := (((((i3Impl.mul .idImpl).mul .idImpl).add (i3Impl.mul (n0.mul i2Impl))).add (i3Impl.mul (i4Impl .idImpl))).add (i4Impl (n0.mul i2Impl))).add
    (i3Impl.mul i3Impl)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 q1Impl hV hW hs cjImpl s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have q2Impl := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have injectiveNeSubmatrix : 1 ≤ X := q0.trans_le q1Impl
  beta_reduce
  generalize hZImpl : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | IBImpl (Z + Fintype.card (idealMvPowerSeries_2 g) * (Z * 1)) A}
  let Φ := lieInProof_12 (mulMembership 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ subringSubalgebra_2 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, IBImpl X a → IBImpl X v → IBImpl X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v hvImpl S hS ia lieLeNorm is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((cjImpl _).1 ((hm _).2 ⟨k, hε, a, ha, v, hvImpl, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = analyticAtIdentity ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • bkImpl V v - bkImpl V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (mulMembershipEqAdd prodEqMul (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [mulIdentity_42 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, reindexIdentity, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have b1Impl : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have b2Impl : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have b3Impl : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have b4Impl : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have pointSubmoduleLePow : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) b4Impl
    have isIntegrallyClosedMvPolynomial := IBImpl.mul (m := idealMvPowerSeries_2 g) ia hV
    rw [e]
    exact cardInProof_88 (by omega) ((ia.smul _).mono (by omega))
      (((((lieLeNorm.smul _).mono b1Impl).intermediateFieldGt ((isIntegrallyClosedMvPolynomial.smul _).mono (b3Impl _))).add ((hV.smul _).mono pointSubmoduleLePow)).mono (by omega))
      ((((((is.smul _).mono b1Impl).add (((cardInProof_84 hV lieLeNorm).smul _).mono (b3Impl _))).intermediateFieldGt (cardInProof_84 hV isIntegrallyClosedMvPolynomial)).add
        ((hW.smul _).mono b4Impl)).mono (by omega))
  rw [← mulEqA hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, hvImpl, S, hS, e⟩ := (hm _).1 ((cjImpl _).2 hA)
  have mvPolynomialInProof := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrixInProof_295 matrixInProof_295 matrixInProof_295)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => mvPolynomialInProof _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrixInProof_295 matrixInProof_295) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => mvPolynomialInProof 0 𝔥.zero_mem _ h2 0 L.zero_mem matrixInProof_295 ⟨Z, h1, rfl⟩ matrixInProof_295) v hvImpl)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => mvPolynomialInProof 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrixInProof_295 matrixInProof_295 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem tIdentity_7 (l2Impl : TendstoFilterCondition) (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    castToBlocks α (castToBlocks α⁻¹ T) = T := by
  rw [← ((modelInProof g r T hT).2.2.2 _ (modelInProof_3 g r α h).1).2.2 α h, mul_nonsing_inv _ (isUnitDet_6 h), ((l2Impl _).2.2.1 T).1]
theorem normalizerMembership (m1 : SubringSubalgebraCondition) {𝔥 : Lie g} {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L : Sub r} (t : ConstVarSaturationData 𝔥 B L) (ε : Bool) :
    submatrixIdentity_2 g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, hvImpl, S, hS, rfl⟩ := (hm _).1 hA
  rw [submatrixIdentity_2, mulEqAdd_4 _ _ _ _ _ _ m1 (t.1 a ha) filterUpwardsEventuallyGeAtTopGt]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, hvImpl, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, valueEqZero_73, one_smul, mul_one]

theorem existsPolyLie (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → TotalDegreeCondition 𝔩 N → SubSubmoduleCondition 𝔩 T → (IntegralIdentityLogCondition 𝔩 T → SubmoduleSpanCondition 𝔩.toSubmodule (f N)) ∧
      ∃ lieInProof_138 : Lie (g + r), SubmoduleSpanCondition lieInProof_138.toSubmodule (f N) ∧ lieInProof_138 ≤ 𝔩 ∧ SubSubmoduleCondition lieInProof_138 T ∧ submoduleSubmodule lieInProof_138 T = submoduleSubmodule 𝔩 T ∧
        ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔩 → detNeAlgebraMap g 𝔲 ≤ lieInProof_138 := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := existsPolyLie_2 m1 prodEqMul g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, q1Impl, hs, hvImpl, hs', cjImpl, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have natDegreeEqEval := mulMembership_2 prodEqMul (one_mem _) ((q : ℚ)⁻¹ • aevalIdentity_14 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := isUnitDet_6 natDegreeEqEval
  obtain ⟨pq', dvdRflAlg, -, h6Impl⟩ := modelInProof_3 g r _ natDegreeEqEval
  have n1 := (((modelInProof_3 g r _ pq').2.2.2 _ _ (derivationInProof_5 hu cjImpl)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := lieInProof_5 g r _ n1.1
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨n2Impl, w1Impl, -⟩ := univPiFinset n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 q1Impl ⟨v, by exact_mod_cast hvImpl, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨lieInProof_138, c2⟩ := existsExistsDerivationIsUnitNonsing hu (mk false (valuationBound_7 𝔨) (valuationEqOne_3 𝔨) (subInProof_7 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have w2Impl := ((a3 _ n2Impl.2.1 (normalizerMembership m1 t1 false)).2.2.2 n2Impl).2.1
  rw [e0, e1, e2, ← w1Impl] at w2Impl
  have b1Impl := (h6Impl _ _ c2).2.2 _ n1.1
  have b2Impl := ((h6Impl _ _ cjImpl).2.2 _ n1.1).2.2.1
  rw [tIdentity_7 l2Impl modelInProof modelInProof_3 natDegreeEqEval hT.1] at b1Impl b2Impl
  refine ⟨fun h => key true 𝔩 (t3Impl (hA h) ▸ cjImpl :), lieInProof_138, key false lieInProof_138 c2, (iffDerivationMatrix hu c2 cjImpl).1 t2, b1Impl.1 n2Impl,
    by rw [← b1Impl.2.2.1, w2Impl, b2Impl], fun 𝔲 h => (iffDerivationMatrix hu (dvdRflAlg 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (iffSubmoduleSpanLe m1).2 ((iffDerivationMatrix hu (dvdRflAlg 𝔲) cjImpl).2 h hA), rfl⟩

theorem evalIdentity_55 (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : submoduleFrame_5) : LieIntegralBoundCondition_2 := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := existsPolyLie l2Impl m1 prodEqMul modelInProof modelInProof_3 lieInProof_5 ms g r hc
  obtain ⟨e, he⟩ := (polyCardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := evalIdentity_3 ((hf 𝔥 T N hT hS (((sizeInProof g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (cardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : matrixSymplecticGroup (g + r) ℤ, toC (derivationInProof B) = aevalIdentity_14 ℂ B := aevalIdentityIdentity_33 ℂ
  have k1Impl : Submodule.span ℂ (Set.range fun k => aevalIdentity_14 ℂ (h k)) ≤ integralBound 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have k2Impl : ∀ Y, (∀ k, matrixInProof_208 ℂ (aevalIdentity_14 ℂ (l k)) ⬝ᵥ matrixInProof_208 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => aevalIdentity_14 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => k2Impl Y ((h4 ℂ Y).1 hY)) k1Impl, fun Y => ⟨fun hY k => (traceIdentity_9 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => k1Impl (k2Impl Y fun k => (traceIdentity_9 _ _).trans (hY k))⟩⟩

theorem lieToSubmodule_2 (G X : ℕ) : {𝔨 : Lie G | SubmoduleSpanCondition 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : matrixSymplecticGroup G ℚ | IBImpl X A}.Finite := Set.Finite.image (aevalIdentity_14 ℚ) (s := {B : matrixSymplecticGroup G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | IBImpl X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h lieComap h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem isOpenMemTarget (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (γ : submoduleAddSubmonoid g) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    ∃ δ : submoduleAddSubmonoid (g + r), baseVarInProof δ ∧ ∀ᶠ T' in 𝓝[detEqUniv g r] T, ∀ c, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 (rankLeMinpoly T')) → MorGtSubmoduleCondition c (arithmeticActionImpl δ.1 T') := by
  obtain ⟨a1, a2, -, comapIffValuation, cs, -⟩ := maxLeMaxRightMap g r
  obtain ⟨b, hb⟩ : ∃ b : subringInProof_9 g r ℤ, ∀ i j, |(toR (derivationInProof γ.1) * morGt T + matrixInProof_4 (aevalIdentity_14 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (derivationInProof γ.1) * morGt T) i j), fun i j => by
      simpa [matrixInProof_4, sub_eq_add_neg] using abs_sub_round ((toR (derivationInProof γ.1) * morGt T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (prodEqMul g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((isSymmInProof_2 (matrixInProof_4 (aevalIdentity_14 ℚ b)) (toR (derivationInProof γ.1) * morGt T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((l2Impl g).2.1 γ).1
  have subIsSymm : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((prodEqMul g r).1 ℚ).1 _).1 ((prodEqMul g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (fromBlocksIdentity_4 ..).symm.trans
      ((congrFun (congrFun (congrArg (submoduleZMod_9 ℚ) e') i) j).trans (fromBlocksIdentity_4 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (fromBlocksIdentity_4 ..).symm.trans
      ((congrFun (congrFun (congrArg (placeValuationIdentity ℚ) e') i) j).trans (fromBlocksIdentity_4 ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : subringInProof_9 g r ℝ × Pt r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (morGt T, ssImpl T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[detEqUniv g r] T, ∀ i j, |F (morGt T', ssImpl T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((comapIffValuation T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : subringInProof_9 g r ℝ × Pt r => toR (derivationInProof γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : subringInProof_9 g r ℝ × Pt r => bkImpl (matrixInProof_4 (aevalIdentity_14 ℚ b)) (toR (derivationInProof γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (derivationInProof γ.1) * p.1 + matrixInProof_4 (aevalIdentity_14 ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (aevalIdentity_14 ℚ b)) (toR (derivationInProof γ.1) * p.1) + matrixInProof_4 s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (rankLeMinpoly T') h1.2 (morGt T') (ssImpl T') (a1 T' h1).2.1).2.2.2.2 _ hγ (aevalIdentity_14 ℚ b) s subIsSymm
  rw [show mvPolynomialEqAeval _ _ _ = T' from (a1 T' h1).1, ← e, ← (l2Impl _).1, ← (l2Impl _).1] at h4
  obtain ⟨k1Impl, k2Impl, k3, k4, -⟩ := a2 _ hc.1 (toR (derivationInProof γ.1) * morGt T' + matrixInProof_4 (aevalIdentity_14 ℚ b)) _ ((a1 T' h1).2.1.add (((subIsSymm.map Rat.cast).add
    ((isSymmInProof_2 (matrixInProof_4 (aevalIdentity_14 ℚ b)) (toR (derivationInProof γ.1) * morGt T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨k1Impl, k2Impl.symm ▸ hc, k3.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun k4 i) j)).trans
    ((add_assoc (ssImpl T' i j).re (matrixInProof_4 s i j) _).symm.trans (add_right_comm _ _ _))

theorem memSupportIffCoeffSum (l2Impl : TendstoFilterCondition) (valuationSubringMembership : SubmoduleCondition_9) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4)
    (ms : submoduleFrame_5) : LieSubmoduleSubmoduleCondition_2 := by
  intro g r
  have inlEqMvPolynomial : ∀ {𝔥 : Lie (g + r)} {T}, IntegralIdentityLogCondition 𝔥 T → SubSubmoduleCondition 𝔥 T ∧ submoduleSubmodule 𝔥 T = submoduleSpanInProof_5 𝔥 := fun h => ((sizeInProof g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, TotalDegreeCondition 𝔩 N := fun 𝔩 => (existsIsNoetherianNoetherian_2 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := existsPolyLie l2Impl m1 prodEqMul modelInProof modelInProof_3 lieInProof_5 ms g r hc
    exact ⟨_, lieToSubmodule_2 _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (inlEqMvPolynomial h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ := (valuationSubringMembership g).2.2.2.2 (rankLeMinpoly T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (valuationSubringMembership g).2.2.2.1 K mulBoundInProof_4 oneBound
  obtain ⟨f, -, hf⟩ := existsPolyLie l2Impl m1 prodEqMul modelInProof modelInProof_3 lieInProof_5 ms g r c0
  choose δ hδ hLe_2 using fun γ => isOpenMemTarget l2Impl m1 prodEqMul maxLeMaxRightMap γ hT'
  have tr : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ 𝔩, ∃ 𝔪, numberFieldHeight (derivationInProof γ.1) 𝔩 𝔪 ∧ (TotalDegreeCondition 𝔩 N → TotalDegreeCondition 𝔪 N) ∧ ∀ T ∈ detEqUniv g r,
      (IntegralIdentityLogCondition 𝔩 T → IntegralIdentityLogCondition 𝔪 (arithmeticActionImpl γ.1 T)) ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T = submoduleSubmodule 𝔪 (arithmeticActionImpl γ.1 T) := fun γ h 𝔩 => by
    have natDegreeEqEval := ((prodEqMul g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 natDegreeEqEval) 𝔩
    obtain ⟨b1Impl, -, b2Impl⟩ := (modelInProof_3 g r _ natDegreeEqEval).2.2.2 _ _ c
    rw [← funext ((l2Impl _).1 γ.1)] at b2Impl
    exact ⟨𝔪, c, b1Impl γ rfl N, fun T hT => ⟨(b2Impl T hT).2.1, (b2Impl T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (submoduleAddSubmonoid g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | SubmoduleSpanCondition 𝔨.toSubmodule (f N)},
      {𝔨 | numberFieldHeight (derivationInProof (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (lieToSubmodule_2 _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h lieComap h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have powLeAck := fin.inter_of_left {𝔨 | ∃ T₁, IntegralIdentityLogCondition 𝔨 T₁ ∧ submoduleSubmodule 𝔨 T₁ ⊆ fixedFieldMemIcc Γ (submoduleSubmodule 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => hLe_2 γ).and (mem_nhdsWithin_of_mem_nhds
    ((oneMemPow.preimage (f := rankLeMinpoly) (continuous_id.matrix_submatrix _ _)).mem_nhds powBoundInProof)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, submoduleSpanInProof_5 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, k1Impl, k2Impl⟩ := tr γ (hΓ γ hγ) 𝔥
      have k3 := (k2Impl T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (grImpl T₁) (grImpl T) ▸ (integralBound 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h k3.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (powBoundInProof_18 ⟨h3, k3.1.2⟩)
      obtain ⟨𝔫, n1, n2Impl, toNNRealSubmodule⟩ := tr _ (hδ γ₀) 𝔨
      have powBoundInProof_3 := (toNNRealSubmodule _ k3.1).1 k3
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, IntegralIdentityLogCondition 𝔨 T₁ ∧ submoduleSubmodule 𝔨 T₁ ⊆ fixedFieldMemIcc Γ (submoduleSubmodule 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | SubmoduleSpanCondition 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | numberFieldHeight (derivationInProof (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (n2Impl (k1Impl hN)) (inlEqMvPolynomial powBoundInProof_3).1).1 powBoundInProof_3) n1),
        _, (k2Impl T hA.1).1 hA, ?_⟩ ((inlEqMvPolynomial k3).2 ▸ (modelInProof_5 g r 𝔨 _ (inlEqMvPolynomial k3).1).1)
      rw [← (k2Impl T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [powLeAck.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, k1Impl, k2Impl⟩, k3⟩ := key
  exact k2Impl ((modelInProof_5 g r 𝔨 T₁ (inlEqMvPolynomial k1Impl).1).2.2.1 T' hT' ((inlEqMvPolynomial k1Impl).2.symm ▸ k3))

end OptimalSubvarieties.PolynomialBounds
