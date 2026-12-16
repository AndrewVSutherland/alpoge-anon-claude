import P.MixedShimuraVarieties.ThetaFormComparison.SymplecticGroupMulVecAdd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open SiegelModularVarieties (idealMvPowerSeries_2 SubringIsHomogeneousOneData matrixSymplecticGroup ofRealIdentity derivationInProof submoduleAddSubmonoid PrimesPminLogPminData)
open OptimalSubvarieties (e3Impl rankLeMinpoly baseVarInProof mapMatrixIdentity_2)
variable {n g r : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)

theorem valuationIdentity_6 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem expSym_12 {N : ℕ} {γ γ' : memPts n} (h : idealIdentity (ZMod N) γ = idealIdentity (ZMod N) γ') : expSym N (γ⁻¹ * γ').1 1 := fun i j => by
  have := idealIdentityIdentity_2 (R := ZMod N) γ⁻¹ γ'
  rw [← h, (idealIdentityIdentity γ).2, ← idealIdentityEqOne] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem castInProof_30 {γ γ' : memPts n} (h : ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast)) (h' : ArithmeticActionCondition_2 D μ₀ (γ'.1.map Int.cast)) :
    ArithmeticActionCondition_2 D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := idealIdentityIdentity (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from idealIdentityIdentity_2 γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (MvPolynomialIsHomogeneousCondition.fderivIdentity h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : FlipCondition n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (idealIdentity ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def singleIdentityLeD (M : ℕ) : Subgroup (memPts n) where
  carrier := {γ | ∃ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ ∈ B.D.subMembership M, ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [logBoundIdentity, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [oneIdentity_18, show algebraMapIffMul _ = _ from idealIdentityEqOne, show algebraMapIffMul _ = _ from idealIdentityEqOne]; exact pMembership e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.fderivIdentity (logBoundEqOne β).2 (invEqRightInvMemPtsEq δ).2 (invEqRightInvMemPtsEq _).1⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (h₀ : μ₀ ∈ pts D)
include a
theorem submoduleSubmoduleIffSubmodule (m : μ ∈ hermitianDomain D μ₀) {z} : z ∈ SubmoduleFinAttributeCandData.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)), μ + s ∈ hermitianDomain D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := vMembership_4 e m
  have k : ∀ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)), mvPolynomialInProof_5 ℂ e.α *ᵥ (I • (μ + s)) = comapIdentity (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, arrIdentity e (existsAevalIff o), add_zero]
  constructor
  · rintro ⟨⟨z1Impl, z2Impl⟩, -, powMemAddSubmonoid⟩
    obtain ⟨s, o, hs⟩ := (integralBoundEqSubmodule e).le z2Impl
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have finCasesExacts : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.filterInProof_4 z - B.filterInProof_4 (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) powMemAddSubmonoid
      simpa [SubmoduleFinAttributeCandData.filterInProof_4, AdelicGaloisAction.degreeOfEqMinpoly, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (castRingHomIdentity_3 e).2 ⟨⟨z1Impl, finCasesExacts ▸ x.2⟩, by rw [k _ o, finCasesExacts], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := vMembership_4 e m'
    have w : (e.σ (μ + s)).1 ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (integralBoundEqSubmodule e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.extInProof_3 g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.subIsSymm.1).2.2.2.subset w
    refine ⟨w, (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [SubmoduleFinAttributeCandData.filterInProof_4, SubmoduleFinAttributeCandData.filterInProof_4, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show rankLeMinpoly (e.σ (μ + s)).1 = rankLeMinpoly (e.σ μ).1 by rw [hS]; ext; simp [rankLeMinpoly, OptimalSubvarieties.distBound_6], sub_self]
    exact zero_mem _
theorem mulMembership (x : LieCanonicalHeightsAddBoundGraphData) : AddSubgroupMatrixCondition := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine supportedBound (dvdMulRightDvdMulLeftGt (a.b.extInProof_13 g) (algebraMapIdentity_4 e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.extInProof_2 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ OptimalSubvarieties.subgroupInProof_5 g r M → baseVarInProof β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, ∀ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ δ ∈ B.D.subMembership M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.idealIdentity_2 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := projectiveVarieties e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.idealIdentity_2 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, e.σ μ' ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M {e.σ μ} ↔ ∃ γ ∈ singleIdentityLeD e M, μ' = mvPolynomialInProof_5 ℂ (algebraMapIffMul γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.extInProof_10 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.coeffX _).1]
        rw [← ((a.l.extInProof_9 g r _ (vMembership_4 e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (logBoundEqOne β).2, ((a.G.f.coeffX _).2.2.1 _).1])
        (by simp only [w, arithmeticAction]; rw [mulVec_mulVec, (idealIdentityIdentity δ).2, one_mulVec]))
      have := R.mul R'
      rw [(logBoundEqOne β).1, (invEqRightInvMemPtsEq δ).1] at this
      obtain ⟨γ, rfl⟩ := uIdentity_14 i i' this.ackMembership
      have v := R.matrixEqExp a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, vMembershipMulVecSmulEq e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.matrixEqExp a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨singleIdentityLeD e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.subgroupEquiv_2 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := valuationIdentity_6 (Q := fun γ => ∃ (β : submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧
      ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)) (fun γ _ => idealIdentity (ZMod N) γ) fun γ i γ' i' h => l _ (castInProof_30 i i') (by simpa using castInProof_30 i' i) (expSym_12 h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 p3Impl using fun (γ : memPts n) (h : ∃ (β : submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧
      ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := valuationIdentity_6 (Q := (· ∈ singleIdentityLeD e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), idealIdentity (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, expSym_12 (congrArg Prod.snd h)⟩, by
        rw [logBoundIdentity, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _]
        exact ((p3Impl γ i).fderivIdentity (logBoundEqOne _).2 (invEqRightInvMemPtsEq _).2 (invEqRightInvMemPtsEq _).1).mul (p3Impl γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [mvPolynomialEqCast]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [valueEqZero, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      valueEqZero, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (submoduleSubmoduleIffSubmodule e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, addIdentity_295 e a m h₀ (existsAevalIff o), ← mvPolynomialEqCast]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, addIdentity_295 e a m h₀ (existsAevalIff o), ← mvPolynomialEqCast] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.matrixEqExp a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← mvPolynomialIdentity_15, (invEqRightInvMemPtsEq γ).2, mvPolynomialEqOne, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (submoduleSubmoduleIffSubmodule e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end MixedShimura.ProjectiveVarietiesImpl
