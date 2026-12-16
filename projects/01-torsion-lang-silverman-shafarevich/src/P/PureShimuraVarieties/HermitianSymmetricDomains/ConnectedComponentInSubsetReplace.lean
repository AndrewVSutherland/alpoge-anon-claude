import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
open Complex Filter Topology
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y b : MatrixMvPolynomialCondition D.n ℝ}

theorem subEqZero_6 {n : ℕ} {L : LieLattice n} {R : Type} [Field R] (V : Submodule R (MatrixMvPolynomialCondition n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ isKillingDistinct L R *ᵥ x = 0) → w = 0) (z : MatrixMvPolynomialCondition n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ isKillingDistinct L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (isKillingDistinct L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (isKillingDistinct L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem wEqZero_2 (h : D.SubSubmoduleCondition U y) : ∀ w ∈ submoduleInProof_2 U, (∀ x ∈ submoduleInProof_2 U, w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun finsuppStrictBound => (addNegInProof h.1 finsuppStrictBound).ne
    (k _ (add_mem a ((submoduleInProof_2 U).smul_mem _ (wMembership h.2.2 _ (wMembership h.2.2 w a)))))
theorem valueEqZero_60 {w : MatrixMvPolynomialCondition D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) : ∀ x ∈ submoduleInProof_2 U, isAdicCompleteIdeal w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((submoduleIff (W := LinearMap.ker (toBilin' (isKillingDistinct D.L ℝ) (isAdicCompleteIdeal w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [isAdicCompleteIdeal, isKillingDistinct, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem subEqZero_22 {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : FlipCondition n ℤ) (N : K) (V : Submodule K (MatrixMvPolynomialCondition n K))
    (κ : FlipCondition n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : MatrixMvPolynomialCondition n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem singleIdentity_25 {n : ℕ} (i : Fin n) : zeroLocusGt (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [zeroLocusGt, Pi.single_apply]
theorem inlInrCastRingHom_2 {N : ℕ} (inlInr_2 : 0 < N) (v : Fin D.n → MatrixMvPolynomialCondition D.n ℤ)
    (h : ∀ i, zeroLocusGt (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - zeroLocusGt (v i)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) :
    D.AddSubmonoidFormIsHomogeneousData U N (of v)ᵀ :=
  ⟨inlInr_2, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • zeroLocusGt a - b) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (subEqZero_22 (Int.castRingHom ℚ) (of v)ᵀ N U _ h (zeroLocusGt a))⟩
theorem existsCastEqZeroSubmoduleMembership (h : D.SubSubmoduleCondition U y) : ∃ N v, D.AddSubmonoidFormIsHomogeneousData U N v := by
  choose b b1Impl b2Impl using fun i => subEqZero_6 U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (wEqZero_2 h _ (submoduleMembership a) (valueEqZero_60 k)) j)) (Pi.single i 1)
  obtain ⟨N, inlInr_2, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, inlInrCastRingHom_2 inlInr_2 (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (zeroLocusGt fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [zeroLocusGt, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (b1Impl i), fun x a => by rw [smul_dotProduct, b2Impl i x a, smul_zero]⟩
theorem mulIdentity_159 (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y := by
  rw [comapIdentityIdentity_5, comapIdentityIdentity_2]
  exact linearMapIff (comapIdentity_5 (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem iffCast_3 (auImpl : N.SubfieldCountableCondition) (h : D.SubSubmoduleCondition U y) {N v} (p : D.AddSubmonoidFormIsHomogeneousData U N v) (a : x ∈ D.X) :
    D.DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) x ↔ D.SubSubmoduleCondition U x := by
  have k := subEqZero_22 (Int.castRingHom ℝ) v N (submoduleInProof_2 U) (isKillingDistinct D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ submoduleInProof_2 U) (funext fun j => by simp [isAdicCompleteIdeal, zeroLocusGt])).mp (submoduleMembership p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [isAdicCompleteIdeal, zeroLocusGt, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (valueEqZero_60 p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (submoduleInProof_2 U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (wEqZero_2 h _
      (sub_mem ((submoduleInProof_2 U).smul_mem _ (submoduleMembership m)) (k _).1) (k _).2), mulVec_mulVec, ← ((auImpl D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (wEqZero_2 h _ (sub_mem (k _).1 (wMembership c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, vecMulTransposeDotProductMulVecEq, (k z).2 _ (wMembership c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.ofRealIdentity_2 x) := by
    rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.natDegreeNeEval_2 x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (mulIdentity_159 a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (mulIdentity_159 a).2, sub_self, zero_mul]⟩
theorem lieIffSubmodule (h : D.SubSubmoduleCondition U y) : Lie.xiImpl D.L y b ∈ integralBound U ↔ b ∈ submoduleInProof_2 U := by
  have c : ∀ z ∈ submoduleInProof_2 U, comapIdentity z ∈ integralBound U := fun z a => toCMemIntegralBound.2 fun φ =>
    toRMemSubmodule.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => toRMemSubmodule.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (lieIdentity_6 b i))).mp
    (toCMemIntegralBound.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((integralBound U).smul_mem I (c _ (wMembership h.2.2 b a)))⟩
theorem finrankEqMinpolyIdentity_2 (h : D.SubSubmoduleCondition U y) : finrank ℂ (D.slice U y) = D.minpolyIdentity U y := by
  have e : (submoduleInProof_2 U ⊓ D.pp y).map (toFunLie D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(lieIffSubmodule h).2 a.1, _, lieIdentity_5 h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, Dt.pm, mul_smul_comm, mul_sub, ← pow_succ', Dt.ofRealIdentity_2,
        comapIdentityIdentity (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = comapIdentity u + I • comapIdentity v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [comapIdentity]) (by simp [comapIdentity])⟩
    rw [comapIdentityIdentity_34] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [comapIdentity] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(lieIffSubmodule h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [comapIdentity, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (toFunLie D y) injectiveLie (submoduleInProof_2 U ⊓ D.pp y)).finrank_eq
  rw [e, finrankEqMinpolyIdentity h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : LieLattice n} {t : ℂ}
theorem analyticAtGtMul_3 {A B : ℂ → FlipCondition n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : MatrixMvPolynomialCondition n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem analyticAtGtAdd_6 (P : FlipCondition n ℂ) (y₀ y b₀ b₁ : MatrixMvPolynomialCondition n ℂ) {c : ℂ → MatrixMvPolynomialCondition n ℂ} {p : ℂ → FlipCondition n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → MatrixMvPolynomialCondition n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((matrixInProof_14 L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ analyticAtGtMul_3 (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (analyticAtGtMul_3 ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem comapIdentityDistinct (m : b ∈ Lie.tailGt D.L y) : (1 - ad D.L ℂ (comapIdentity b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (comapIdentity b))⁻¹ * (1 + ad D.L ℂ (comapIdentity b))) *ᵥ comapIdentity y = comapIdentity (Lie.polynomialInProof_2 D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (comapIdentity b) = ofRealHom.mapMatrix (ad D.L ℝ b) := comapIdentityEqOfRealHom b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (comapIdentityEqOfReal _ _).symm
theorem analyticAtGt_46 {n : ℕ} {φ : MatrixMvPolynomialCondition n ℂ → ℂ} {S} {r : ℂ → MatrixMvPolynomialCondition n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem analyticAtEqLie (ch : N.EqvSymCondition) {f} (hf : D.OpensDifferentiableAtToMulData f) {b₀ b₁ : MatrixMvPolynomialCondition D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.tailGt D.L y →
    Lie.polynomialInProof_2 D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.polynomialInProof_2 D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → MatrixMvPolynomialCondition D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (comapIdentity b₀ + s • comapIdentity b₁))⁻¹ * (1 + ad D.L ℂ (comapIdentity b₀ + s • comapIdentity b₁))) *ᵥ comapIdentity y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → FlipCondition D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → MatrixMvPolynomialCondition D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ comapIdentity D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := ((ch D).1 _ y0Impl).2 _ x
  obtain ⟨e0, e1⟩ := comapIdentityDistinct m
  rw [show comapIdentity (b₀ + t • b₁) = comapIdentity b₀ + (t : ℂ) • comapIdentity b₁ from funext fun i => by simp [comapIdentity]] at e0 e1
  generalize Lie.polynomialInProof_2 D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, Dt.pm, Dt.ofRealIdentity_2]
  have e3Impl : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← k1Impl, hr, Dt.co, ← e2]
  have a := analyticAtGtAdd_6 _ (comapIdentity D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← e3Impl] at k3
  exact ⟨analyticAtGt_46 f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (mulIdentity_159 y0Impl).1]⟩).eventually_mem (k3 _ self_mem_nhdsWithin)), by rw [f2 _ x, ← e3Impl]⟩

theorem connectedComponentInSubsetReplace (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) : F.LieSubmoduleCondition := by
  intro D U y h
  obtain ⟨k1Impl, k3, -, -, -, -, k2Impl⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, c3Impl⟩ := co D y h.1
  replace k2Impl := fun b a => (k2Impl b a).2.2 _ (lieSub_2 h.2.1) (wMembership h.2.2)
  have d : ∀ N v, D.AddSubmonoidFormIsHomogeneousData U N v → D.MatrixSubmoduleCondition U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(existsCastEqZeroSubmoduleMembership h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (subEqZero_6 _ (wEqZero_2 h) y).imp fun a p => ⟨p.1, submoduleIff_4.2 fun x m => wEqZero_2 h _ ?_ fun z c => ?_⟩, cenInProof h, subDep_2 h.1,
    fun x a => ?_, finrankEqMinpolyIdentity_2 h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => iffCast_3 auImpl h p⟩
  · choose v hvImpl using fun i => p.2 (Pi.single i 1)
    exact ⟨_, inlInrCastRingHom_2 p.1 v (by simpa only [singleIdentity_25] using hvImpl)⟩
  · rw [mulVec_sub, mulVecDotProductEq]
    exact sub_mem (neg_mem (wMembership h.2.2 x m)) (lieSub_2 h.2.1 x m a p.1)
  · exact (vecMulTransposeDotProductMulVecEq _ _ _).trans (neg_eq_zero.2 (p.2 _ (lieSub_2 h.2.1 x m z c)))
  · obtain ⟨b, b1Impl, rfl⟩ := k1Impl.surjOn (c1.ge a)
    rw [(c3Impl b b1Impl).1]
    exact ⟨fun m => ⟨(lieIffSubmodule h).2 ((k2Impl b b1Impl).1 m.2), _, lieIdentity_5 h.1 (c2.le b1Impl.1)⟩, fun m => ⟨a, (k2Impl b b1Impl).2 ((lieIffSubmodule h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, x2Impl⟩, z, z1Impl, z2Impl⟩ := k
  obtain ⟨u, u1, rfl⟩ := k1Impl.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := k1Impl.surjOn (c1.ge z1Impl.1)
  obtain ⟨g, g1⟩ := analyticAtEqLie (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := analyticAtEqLie (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => k3.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (k1Impl.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (k1Impl.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => x2Impl ?_) fun k => z2Impl ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (k1Impl.mapsTo (m t i)), (k2Impl _ (m t i)).2 (add_mem ((k2Impl u u1).1 x1.2)
      ((submoduleInProof_2 U).smul_mem t (sub_mem ((k2Impl v v1).1 z1Impl.2) ((k2Impl u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end PureShimura.L
