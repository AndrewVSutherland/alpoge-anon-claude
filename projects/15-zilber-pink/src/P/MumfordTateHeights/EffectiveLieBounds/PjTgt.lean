import P.MumfordTateHeights.EffectiveLieBounds.FromRowsSubmatrix
import P.MumfordTateHeights.EffectiveLieBounds.MulMembershipEqAdd
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem existsDenDetIff {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, MvPolynomialIsHomogeneousCondition_2 q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, detIff.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem MvPolynomialIsHomogeneousCondition_2.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 D α) (h' : MvPolynomialIsHomogeneousCondition_2 D β) : MvPolynomialIsHomogeneousCondition_2 D (α + β) := by
  simpa using h.intermediateFieldGt h'.existsCharZeroIsAlgClosed
theorem MvPolynomialIsHomogeneousCondition_2.bkImpl {a b : ℕ} {p q : OptimalSubvarieties.subringInProof_9 g r ℚ} (h : MvPolynomialIsHomogeneousCondition_2 a p) (h' : MvPolynomialIsHomogeneousCondition_2 b q) : MvPolynomialIsHomogeneousCondition_2 (a * b) (subringSubalgebra ℚ p q) :=
  (((h'.algebraicIndependentEqZero.mul mapJCastRingHom).mul h).mulIdentity_10 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).intermediateFieldGt
    (((h.algebraicIndependentEqZero.mul mapJCastRingHom).mul h').mulIdentity_10 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem MvPolynomialIsHomogeneousCondition_2.trace {a : ℕ} {Y : subalgebraInProof_3 r ℚ} (h : MvPolynomialIsHomogeneousCondition_2 a Y) (χ : subalgebraInProof_3 r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (traceIdentity_8 (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem matrixEqSubringSubalgebra {K : Type} [Field K] [CharZero K] (p q : OptimalSubvarieties.subringInProof_9 g r ℚ) : matrixInProof_23 K (subringSubalgebra ℚ p q) = subringSubalgebra K (matrixInProof_23 K p) (matrixInProof_23 K q) :=
  subalgebraIdentity_22 (Rat.castHom K) p q

theorem subalgebraCast_5 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u} (mm : SrcTgtPureClsData σ T T' u) {𝔨 B L} (t : ConstVarSaturationData 𝔨 B L)
    (ad : OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ subgroupRingAut D P w) (hP : ∀ N : ℕ, 0 < N → GaloisOrbitLemmas.Dv N (valuationLePow (Fin r) (coeffMembership (u N)) * P - P' * valuationLePow (Fin r) (coeffMembership (u N))))
    (D0Impl : 0 < D) : (∀ χ : subalgebraInProof_3 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, subgroupRingAut D P' x → subgroupRingAut D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * subringSubalgebra ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, analyticAtIdentity (c : ℚ) 0 v X ∈ lieInProof_2 ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : OptimalSubvarieties.subringInProof_9 g r ℚ) (n : subalgebraInProof_3 r ℚ), MvPolynomialIsHomogeneousCondition_2 1 b ∧ MvPolynomialIsHomogeneousCondition_2 1 z ∧ MvPolynomialIsHomogeneousCondition_2 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - matrixInProof_44 (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : subalgebraInProof_3 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + subringSubalgebra ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := traceDivisibility_2 E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N inlInr_2 => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := existsDenDetIff x
    obtain ⟨b, b0Impl, y', eyImpl⟩ := existsDenDetIff y
    have z : ψ (χ * subalgebraInProof_113 (matrixInProof_44 P' x') (matrixInProof_44 P' y')).trace = 0 :=
      xEqZero_22 fun N inlInr_2 => ((k N inlInr_2).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [traceIdentity_8, subalgebraIdentity_22, matrixIdentity_157, matrixIdentity_157, show x'.map ψ = _ from ex, show y'.map ψ = _ from eyImpl, map_smul, map_smul,
      matrixIff_8.1 hx, matrixIff_8.1 hy] at z
    change (_ * subringSubalgebra ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', b0Impl.ne',
      D0Impl.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := existsDenDetIff v
  obtain ⟨a', ha'⟩ := existsDenDetIff X
  obtain ⟨q0, V, eVImpl⟩ := ha.up ha'.1
  obtain ⟨-, X', eXImpl⟩ := ha'.mulIdentity_10 q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 eVImpl eXImpl
  replace eVImpl : V.map ψ = _ := eVImpl
  replace eXImpl : X'.map ψ = _ := eXImpl
  have q1Impl : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 inlInr_2)
  obtain ⟨k1Impl, k2Impl⟩ := k (q * c) V X' (by
    have := (lieInProof_2 ⊥ T').smul_mem (q : ℚ) h
    rw [mulIdentity_42 _ _ _ _ _ E.matrixIdentity_5.1, smul_zero] at this
    rwa [show derivationInProof (reindexFromBlocks_2 _ V X') = analyticAtIdentity _ 0 _ _ from surjectiveMapApplyEq_2 ψ _ V X', eVImpl, eXImpl, qc])
  choose z hz using k1Impl
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, MvPolynomialIsHomogeneousCondition_2.int _, MvPolynomialIsHomogeneousCondition_2.int _, MvPolynomialIsHomogeneousCondition_2.int _, smul_right_injective _ q1Impl ?_,
    fun χ h => (k2Impl χ h).imp fun s e => mul_left_cancel₀ q1Impl ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), smulIdentity_8, eVImpl, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), smulIdentity_8, matrixIdentity_157, e1, smulIdentity_8, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this eVImpl eXImpl qc
    rw [traceIdentity_8, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), smulIdentity_8, subalgebraIdentity_22, eVImpl, eXImpl, qc] at this
    change (_ * (_ + subringSubalgebra ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem powEqMul_8 {b v w z b₁ v₁ : OptimalSubvarieties.subringInProof_9 g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : subalgebraInProof_3 r ℚ) :
    S + subringSubalgebra ℚ v w = (S + subringSubalgebra ℚ v b - n) + (n + x • subringSubalgebra ℚ (y • v) z - subringSubalgebra ℚ w b₁) - subringSubalgebra ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem powEqEquivPerm {p w v₁ : OptimalSubvarieties.subringInProof_9 g r ℚ} {s X c : subalgebraInProof_3 r ℚ} {v : OptimalSubvarieties.subringInProof_9 g r ℝ} (e : -p - v₁ = w)
    (eXImpl : -((2 : ℚ) • s) + subringSubalgebra ℚ (-p) w = X) : matrixInProof_12 (matrixInProof_4 (-c) + (2 : ℝ)⁻¹ • subringSubalgebra ℝ (matrixInProof_23 ℝ (-w)) v) =
      matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 p) v) + matrixInProof_12 (matrixInProof_23 ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • subringSubalgebra ℝ (matrixInProof_23 ℝ v₁) (v + matrixInProof_23 ℝ (-w))) := by
  have valuationSubringInProof_2 : ∀ {m n : Type} (a : Matrix m n ℚ), matrixInProof_23 ℝ (-a) = -matrixInProof_23 ℝ a := fun a => by ext; simp
  rw [matrixInProof_12, matrixInProof_12, matrixInProof_12, ← Matrix.map_add _ ofReal_add, ← eXImpl, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change matrixInProof_23 ℝ _ + _ = matrixInProof_23 ℝ s + _ • subringSubalgebra ℝ (matrixInProof_23 ℝ p) _ + _
  simp only [ThetaGaloisOrbits.G.matrixIdentity_100, ThetaGaloisOrbits.G.matrixIdentity_179, ThetaGaloisOrbits.G.matrixIdentity_131, matrixEqSubringSubalgebra, valuationSubringInProof_2, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, valueEqZero_72, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem matrixConst : ExtMatrixConditionCondition_2 := by
  intro E hO hR hS hK g r
  obtain ⟨isAdicCompleteSpan, hO⟩ := hO r
  obtain ⟨matrixInProof_11, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have b1Impl := GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow matrixInProof_11
  have b2Impl := ((GaloisOrbitLemmas.CardBallCondition.PbImpl.const 2).mul (GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow isAdicCompleteSpan)).mul (b1Impl.mul b1Impl)
  obtain ⟨c, hc⟩ := ((((GaloisOrbitLemmas.CardBallCondition.PbImpl.const 2).mul b2Impl).mul b2Impl).add ((b1Impl.add (GaloisOrbitLemmas.CardBallCondition.PbImpl.const 2)).pow cS)).add GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl
  clear b1Impl b2Impl
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, sizeInProof, modelInProof_3, lieInProof_5⟩ := E.matrixIdentity_5
  obtain ⟨D₀, χ, hTgt_12, hTgt_6, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, IdealBindTheory, pj, hB⟩ := hR (rankLeMinpoly T) mm.src.2 B Y t.2.2.1 fun w h => vMembership_3 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (matrixInProof_4 w)) _ (fun a x => by
      have := submoduleMatrixMembership (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [ThetaGaloisOrbits.G.matrixIdentity_79] at this) _ (((lieInProof_5 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, lieComap, B', addLtR, st, s1, s2, hB'⟩ := hS (rankLeMinpoly T') mm.tgt.2 D P' pj'
  obtain ⟨z1Impl, k⟩ := subalgebraCast_5 E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hTgt_12.ne'
  have hq : ∀ X : subalgebraInProof_3 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => aMemU (K := ℚ) (ho ℚ X x)
  have subalgebraInProof_26 : ∀ X : subalgebraInProof_3 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have subIsSymm : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℚ, (subringSubalgebra ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, subgroupRingAut D P' a → subgroupRingAut D P' b → subringSubalgebra ℚ a b ∈ L := fun a b x y =>
    subalgebraInProof_26 _ (subIsSymm a b) fun i j => z1Impl _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, addBound⟩ : ∃ pr : OptimalSubvarieties.subringInProof_9 g r ℚ →ₗ[ℚ] OptimalSubvarieties.subringInProof_9 g r ℚ, (∀ w, subgroupRingAut D P' (pr w)) ∧
      (∀ w, matrixInProof_44 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, MvPolynomialIsHomogeneousCondition_2 1 w → MvPolynomialIsHomogeneousCondition_2 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • matrixInProof_44 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact matrixCastRingHom pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, matrixInProof_44 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact matrixIdentity_157 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (lieInProof_5 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, mvPolynomialEqMul_2⟩ := mulMembershipEqMorGt E (one_mem _) p hs mm.tgt
  have cjImpl := (modelInProof_3 g r _ (mulMembership_2 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : matrixSymplecticGroup g ℚ) = 1 from ThetaGaloisOrbits.G.matrixEqOne_14, Matrix.one_mul] at v1 mvPolynomialEqMul_2
  generalize castToBlocks (mulMembership 1 p s) T' = T₁ at hw n₁ v1 mvPolynomialEqMul_2 cjImpl
  have a₁ := ((sizeInProof g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (lieInProof_5 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, hvImpl, hss⟩ := ((lieInProof_5 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, analyticAtIdentity (c : ℚ) 0 (v + (c : ℚ) • p) (X + subringSubalgebra ℚ p v + (2 * c : ℚ) • s) ∈ OptimalSubvarieties.subDep T₁ →
      analyticAtIdentity (c : ℚ) 0 v X ∈ lieInProof_2 ⊥ T' := fun c v X h => (cjImpl _).2 (by
    rw [mulMembershipEqAdd E (one_mem _) p hs c ThetaGaloisOrbits.G.filterUpwardsEventuallyGeAtTopGt]
    simpa [reindexIdentity, lieInProof_2] using le_sup_left (b := detNeAlgebraMap g ⊥) h)
  have hComapEqHB : valuationEqOne_3 (OptimalSubvarieties.subDep T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (derivationInProof γ.1)) := fun v h => (hB' v).2 (matrixIff_8.2
    (sub_eq_zero.1 (Matrix.ext fun i j => xEqZero_22 fun N inlInr_2 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-subringSubalgebra ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((iffMkIffToC E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N inlInr_2
      obtain ⟨x, hx⟩ := (detIff.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : subInProof_7 (OptimalSubvarieties.subDep T₁) ≤ L := fun S h => subalgebraInProof_26 S (t₁.2.1 S h) fun i j => xEqZero_22 fun N inlInr_2 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((iffMkIffToC E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N inlInr_2
    simpa using e _ (hχ i j).2.2.2
  have g0Impl := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [valueEqZero_72, submatrixIdentity_2] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at g0Impl
  obtain ⟨w, vAddRingChar⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have wbImpl : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← vAddRingChar, map_sub]; abel
  have mulIdentity_9 : MvPolynomialIsHomogeneousCondition_2 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := g0Impl 1 one_pos
    have := ((hb.mulIdentity_10 pj.1 (one_dvd _)).intermediateFieldGt (addBound b hb)).add ((hz.evalLePow pj.1).mulIdentity_10 pj.1 (by simp))
    nth_rewrite 1 [wbImpl b z 1 e] at this
    simpa using this
  have DDImpl := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, eXImpl⟩ : ∃ X, -((2 : ℚ) • s) + subringSubalgebra ℚ (-p) w = X := ⟨_, rfl⟩
  have nonnegativeStarIdentity : X.IsSymm := eXImpl ▸ (hs.smul _).neg.add (subIsSymm _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have hMulEqDetIff : MvPolynomialIsHomogeneousCondition_2 (D * D) Ω := eΩ ▸ detIff.2 ⟨DDImpl, fun i j => by
    obtain ⟨q, q0, V, eVImpl⟩ := existsDenDetIff (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := g0Impl q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.mulIdentity_10 DDImpl (one_dvd _)).add ((((MvPolynomialIsHomogeneousCondition_2.int V).bkImpl hz).evalLePow pj.1).mulIdentity_10 DDImpl (by simp))).intermediateFieldGt
      (mulIdentity_9.bkImpl (addBound b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + subringSubalgebra ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • subringSubalgebra ℚ (V.map Int.cast) z - subringSubalgebra ℚ w (pr b)) -
        subringSubalgebra ℚ (pr (-p)) (pr b) := by
      rw [← eXImpl, eVImpl]
      exact powEqMul_8 (wbImpl b z q e) vAddRingChar _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, z1Impl _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, supportEqUpdate, polynomialEqMvPolynomial⟩ : ∃ c₀ : subalgebraInProof_3 r ℚ, c₀.IsSymm ∧ MvPolynomialIsHomogeneousCondition_2 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      hMulEqDetIff.evalLePow (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X nonnegativeStarIdentity)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have subringInProof_509 := ((E.fr.hL2 g).2.1 γ).1
  have hSymplecticGroupIdentity_3 := SymplecticGroup.mem_iff'.1 subringInProof_509
  have triImpl : ConstVarSaturationData lieComap B' L := ⟨addLtR.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det subringInProof_509)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det subringInProof_509)] at y ⊢
    change subalgebraInProof_113 _ _ ∈ L
    rw [subalgebraIdentity_13 (hSymplecticGroupIdentity_3.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, existsSubringSubmodule⟩ := mulMembershipEqMorGt E subringInProof_509 (derivationInProof γ.1 * -w) sc.neg mm.tgt
  have y0Impl : morGt T' + matrixInProof_23 ℝ (-w) ∈ submoduleMatrix_6 ℝ (B'.comap (mulLeftLinearMap _ ℚ (derivationInProof γ.1))) := by
    have := add_mem (submoduleMatrixBound_2 hComapEqHB hvImpl) (submoduleMatrixMembership (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show matrixInProof_4 p = matrixInProof_23 ℝ p from rfl, ← ThetaGaloisOrbits.G.matrixIdentity_179, show p + pr (-p) = -w by rw [← vAddRingChar]; abel] at this
  have q1Impl : matrixInProof_4 (derivationInProof γ.1 * -w) = toR (derivationInProof γ.1) * matrixInProof_23 ℝ (-w) := ThetaGaloisOrbits.G.matrixIdentity_79 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, lieComap, B', mulMembership_2 E subringInProof_509 _ sc.neg, mulMembership_17 ((MvPolynomialIsHomogeneousCondition_2.int γ.1).mulIdentity_10 supportEqUpdate.1 (one_dvd _))
    (((MvPolynomialIsHomogeneousCondition_2.int γ.1).mul mulIdentity_9.existsCharZeroIsAlgClosed).mulIdentity_10 supportEqUpdate.1 ⟨2 * D₀ * D, by ring⟩) supportEqUpdate.existsCharZeroIsAlgClosed,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨triImpl, wordInProof s1 up, wordInProof s2 up, wordInProof t.2.2.2 (by omega)⟩, ((lieInProof_5 g r _ n₂).2.1 _ _ _ triImpl).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact addLtR, ?_, ?_⟩⟩
  · rw [v2, q1Impl, ← Matrix.mul_add]
    exact vMembership_3 (mulLeftLinearMap _ ℝ (toR (derivationInProof γ.1))) _ (fun a x => by
      have := submoduleMatrixMembership (K := ℝ) (U := B') (A := derivationInProof γ.1 * a) x
      rwa [ThetaGaloisOrbits.G.matrixIdentity_79] at this) _ y0Impl
  · have b1Impl : subringSubalgebra ℝ (matrixInProof_23 ℝ (pr (-p))) (morGt T' + matrixInProof_23 ℝ (-w)) ∈ submoduleMatrix_6 ℝ L := vMembership_3 (subringSubalgebra ℝ _) _
      (fun a x => matrixEqSubringSubalgebra (K := ℝ) _ a ▸ submoduleMatrixMembership (bL _ a (r1 _) ((hB' a).1 x))) _ y0Impl
    have b2Impl := add_mem (submoduleMatrixBound_2 lL hss) (ThetaGaloisOrbits.G.matrixIffSubmoduleMatrix.2 (add_mem (submoduleMatrixMembership (K := ℝ) polynomialEqMvPolynomial) (Submodule.smul_mem _ (2 : ℝ)⁻¹ b1Impl)))
    have b3Impl : bkImpl (toR (derivationInProof γ.1) * matrixInProof_23 ℝ (-w)) (toR (derivationInProof γ.1) * morGt T') = subringSubalgebra ℝ (matrixInProof_23 ℝ (-w)) (morGt T') :=
      (subalgebraIdentity_13 (k := 1) (by
        have := congrArg (matrixInProof_23 ℝ) hSymplecticGroupIdentity_3
        rw [ThetaGaloisOrbits.G.matrixIdentity_79, ThetaGaloisOrbits.G.matrixIdentity_79, ThetaGaloisOrbits.G.matrixIdentity_96] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [existsSubringSubmodule, q1Impl, b3Impl, powEqEquivPerm vAddRingChar eXImpl, ← add_assoc, ← mvPolynomialEqMul_2]
end OptimalSubvarieties.EffectiveLieBounds
