import P.MixedShimuraVarieties.JacobiForms.ToCMulVecLin

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.L MixedShimura.EqTsubOfAddEqFromColsZeroTheory SubmoduleFinAttributeCandData
open OptimalSubvarieties (analyticAtIdentity coeffMembership toC LowLieCondition low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubmoduleSubmoduleSubmoduleCondition_3 : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ g _ _ 𝔲 e => ∀ U : CoeffConstantZeroCondition _, ∀ μ₁ ∈ hermitianDomain D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ ofRealIdentity_3 ℂ x ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition _ ℚ))) → ∃ l, SubSubmoduleCondition l (e.σ μ₁) ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 ∧
    submoduleSubmodule l (e.σ μ₁) = e.σ '' {μ ∈ hermitianDomain D μ₀ | μ - μ₁ ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition _ ℚ))}

namespace submoduleInProof_6
variable {n g r : ℕ} {D : Datum n} {μ₀ μ ν : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
  {P : Matrix (Fin B.DsImpl.n) (Fin n) ℚ} {U : CoeffConstantZeroCondition n}

def Z : CoeffConstantZeroCondition n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem colIdentitySubMulVecMem (x y : MatrixMvPolynomialCondition n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.colIdentity x).1
  obtain ⟨-, c', q⟩ := (e.colIdentity y).1
  rw [(e.colIdentity x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem lowSmulMemIffLe : D.u ≤ Z e := fun s h => by
  have := colIdentitySubMulVecMem e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem existsMulIdentityMatrix (φ : ℂ →ₗ[ℚ] ℚ) (μ : MatrixMvPolynomialCondition n ℂ) (x : MatrixMvPolynomialCondition n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ ofRealIdentity_3 ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.matrixIdentityMapNegEq]
  exact funext fun i => dotProductMulCommEq φ _ x

variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem subMemIntegralBound_3 (m : μ ∈ hermitianDomain D μ₀) (m' : ν ∈ hermitianDomain D μ₀) : μ - ν ∈ integralBound (Z e) := toCMemIntegralBound.2 fun φ j => by
  have k : ∀ μ ∈ hermitianDomain D μ₀, (2 * I) • ofRealIdentity e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, k2Impl⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • ofRealIdentity e.ρ μ = _ from k2Impl.symm]
    exact (((a.l.extInProof_9 g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : ofRealIdentity e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← piEqSumUnivMapSumEq_2]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ hermitianDomain D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ ofRealIdentity_3 ℂ x ∈ integralBound U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : coeffMembership (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : CoeffConstantZeroCondition n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [addIdentity_2, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [valueEqZero, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [matrixMapSmulEq, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, w1Impl, w2Impl, v₀, S₀, submoduleExpSym⟩ := expGt_5 e a (U := N) ⟨m, (toCMemIntegralBound (U := N)).2 fun φ x u => existsMulIdentityMatrix φ μ x ▸ toCMemIntegralBound.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.extInProof_7 g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.colIdentity d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (coeffMembershipEqB a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.extInProof_7 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = analyticAtIdentity 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = analyticAtIdentity 0 0 (v + t • v) (S + t • (OptimalSubvarieties.bkImpl v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (w1Impl x u)), by simp only [mulVec_add, mulVec_smul, mulVecMulVecColIdentityEq, w2Impl, valueEqZero]; simp, by
      rw [map_add, map_smul, (e.colIdentity w).2.2, q, submoduleExpSym, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SiegelModularVarieties.SubringIsHomogeneousOneData]) (by simp [SiegelModularVarieties.SubringIsHomogeneousOneData]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ := st (-1) _ h v S q
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := st (-2⁻¹) x x1 _ _ powBoundInProof_2
  refine ⟨y, y1Impl, hRLeY.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans x2Impl⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show OptimalSubvarieties.bkImpl v₀ 0 = 0 by simp [OptimalSubvarieties.bkImpl], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem comapIdentityIdentity_65 {m : ℕ} (x y : MatrixMvPolynomialCondition m ℝ) : comapIdentity (x - y) = comapIdentity x - comapIdentity y := funext fun i => ofReal_sub _ _

theorem integralBoundIdentity_6 (p : ∀ x, B.ρ (P *ᵥ x) = coeffMembership (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ hermitianDomain D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ ofRealIdentity_3 ℂ x ∈ integralBound U) (z : U ≤ Z e) :
    SubSubmoduleCondition (e.lieSubalgebraLieSpan U) (e.σ μ) ∧ submoduleSubmodule (e.lieSubalgebraLieSpan U) (e.σ μ) = e.σ '' {ν ∈ hermitianDomain D μ₀ | ν - μ ∈ integralBound U} := by
  obtain ⟨k, k1Impl, k2Impl⟩ := comapIdentityIdentity_21 e a p m
  have h1 : ∀ ν ∈ integralBound U, ofRealIdentity e.ρ ν ∈ OptimalSubvarieties.integralBound (e.lieSubalgebraLieSpan U).1 := fun ν u =>
    (OptimalSubvarieties.ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound (U := (e.lieSubalgebraLieSpan U).1.toSubmodule)).2 fun φ => by
      rw [piEqSumUnivMapSumEq_2]; exact (iffLieSubalgebraLieSpanLe e s).2 ⟨_, toCMemIntegralBound.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ integralBound U, mvPolynomialInProof_5 ℂ (H e P) *ᵥ ν ∈ integralBound (e.lieSubalgebraLieSpan U).2 := fun ν u => toCMemIntegralBound.2 fun φ => by
    rw [castHomIdentity_2]; exact (mulVecLinIdentity e p).ge ⟨_, toCMemIntegralBound.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.filterInProof_4 x ∈ B.E.X := fun k => (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (iffLieSubalgebraLieSpanLe e s).1 h; k ▸ (e.colIdentity x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (iffLieSubalgebraLieSpanLe e s).1 h
    rw [k1Impl, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (mvPolynomialIdentity_144 _ x).symm, ← mulIdentity_216]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [mulVecLinIdentity e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, mulIdentity_414 e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (mulVecLinIdentity e p).le h
    rw [← LT.A.comapIdentityIffSubmodule, comapIdentityEqOfReal, ← comapIdentityEqOfRealHom, k2Impl, matrixMapSmulEq, smul_mulVec, show comapIdentity (isAdicCompleteIdeal ((H e P).mulVecLin x)) = mvPolynomialInProof_5 ℂ (H e P) *ᵥ ofRealIdentity_3 ℂ x from
      (funext fun i => ofReal_ratCast _).trans (mvPolynomialIdentity_34 _ x).symm, ← mvPolynomialIdentity_290 e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, primrecGtUnpair⟩ := (Submodule.span_le (p := (integralBound U).map (ofRealIdentity e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (iffLieSubalgebraLieSpanLe e s).1 k
      exact ⟨_, supportedMembership u, mvPolynomialIdentity_144 _ x⟩) ((OptimalSubvarieties.integralBound _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, y1Impl, y2⟩ := integralBoundBound _ (mulVecLinIdentity e p ▸ (integralBound _).smul_mem I⁻¹ (LT.A.comapIdentityIffSubmodule.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at primrecGtUnpair y2
    rw [sub_eq_iff_eq_add, k1Impl, ← smul_add, ← map_add] at primrecGtUnpair
    rw [comapIdentityIdentity_65, sub_eq_iff_eq_add, k2Impl, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (filterEqLab e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, c3Impl⟩ := integralBoundLeLinearMap (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((integralBound U ⊓ LinearMap.ker (ofRealIdentity e.ρ)).map (mvPolynomialInProof_5 ℂ e.α).mulVecLin).comap (mvPolynomialInProof_5 ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨supportedMembership b, (mvPolynomialIdentity_144 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (mvPolynomialIdentity_34 _ d').trans (q ▸ (mvPolynomialIdentity_34 _ d).symm)⟩)
      (toCMemIntegralBound.2 fun φ => ⟨toCMemIntegralBound.1 (sub_mem u1 y1Impl) φ, (castHomIdentity_2 φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((subEqUniv e a p h.1.1 primrecGtUnpair).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.prodIdentity_2.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = mvPolynomialInProof_5 ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show mvPolynomialInProof_5 ℂ e.α *ᵥ c = mvPolynomialInProof_5 ℂ e.α *ᵥ _ from c3Impl, ← mulVec_sub]; congr 1; abel)),
      primrecGtUnpair.trans (congrArg _ (show _ = ofRealIdentity e.ρ _ by rw [map_sub, show ofRealIdentity e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, j1Impl, j2Impl⟩ := comapIdentityIdentity_21 e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [j1Impl, k1Impl, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.comapIdentityIffSubmodule, comapIdentityIdentity_65, j2Impl, k2Impl, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem submoduleInProof_442 : SubmoduleSubmoduleSubmoduleCondition_3 := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := coeffMembershipIdentity_5 e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, colIdentitySubMulVecMem e x y⟩
  obtain ⟨h1, h2⟩ := integralBoundIdentity_6 e a p s' m (fun x b => toCMemIntegralBound.2 fun φ =>
    ⟨(toCMemIntegralBound (U := U)).1 (t x b.1) φ, by rw [existsMulIdentityMatrix]; exact colIdentitySubMulVecMem e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (toCMemIntegralBound (U := U)).2 fun φ => (toCMemIntegralBound.1 h φ).1,
      fun h => toCMemIntegralBound.2 fun φ => ⟨(toCMemIntegralBound (U := U)).1 h φ, toCMemIntegralBound.1 (subMemIntegralBound_3 e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.subIsSymm.2 A).1 h
  exact (iffLieSubalgebraLieSpanLe e s').2 ⟨x, ⟨u b, lowSmulMemIffLe e b⟩, rfl⟩
end submoduleInProof_6
end MixedShimura
