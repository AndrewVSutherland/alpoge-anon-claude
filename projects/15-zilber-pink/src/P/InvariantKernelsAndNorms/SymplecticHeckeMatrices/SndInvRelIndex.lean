import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SumDotProductMulVecSum
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 toRDerivation up matrixIff)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y v : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}

theorem addMemIsUnitNonsingInvIff (δ δ' : SiegelModularVarieties.submoduleAddSubmonoid g) {σ : Pt g} (h : σ ∈ pNeEval g) : SiegelModularVarieties.arithmeticActionImpl (δ * δ').1 σ = SiegelModularVarieties.arithmeticActionImpl δ.1 (SiegelModularVarieties.arithmeticActionImpl δ'.1 σ) := by
  obtain ⟨l1, l2Impl, -, logLeMul⟩ := zmultiplesInProof g
  rw [l1, l1, l1, ← ((logLeMul _ (l2Impl δ').1).2 σ h).2.2 _ (l2Impl δ).1, ← SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_12, Submonoid.coe_mul]
theorem isUnitOneDiagonal (σ : Pt g) : SiegelModularVarieties.arithmeticActionImpl (1 : SiegelModularVarieties.submoduleAddSubmonoid g).1 σ = σ := by
  rw [(zmultiplesInProof g).1, Submonoid.coe_one, SiegelModularVarieties.MumfordTateBounds.T.oneIdentity_5, ((zmultiplesInProof g).2.2.1 σ).1]
theorem intermediateFieldEqTop_5 (γ γ' : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (γ * γ') y = arithmeticAction γ (arithmeticAction γ' y) :=
  (congrArg (· *ᵥ y) (idealIdentityIdentity_2 γ γ')).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticActionEqY (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction 1 y = y := (congrArg (· *ᵥ y) idealIdentityEqOne).trans (one_mulVec y)
theorem subgroupEquiv_2 (a : γ ∈ D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D 3).1 γ).1 a).1
theorem arithmeticActionIdentity_56 (a : γ ∈ D.subMembership 3) (y v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D (arithmeticAction γ y) (arithmeticAction γ v) = instValuationSubringMax D y v :=
  A.Is.instValuationSubringMax (m := D.mem) (m' := D.mem) ⟨(idealIdentityIdentity γ).1, idealIdentityIdentity_3 (subgroupEquiv_2 a)⟩ y v
theorem arithmeticActionMemMatrix_2 (a : γ ∈ D.subMembership 3) (c : isAlgebraicIff γ * l = l * isAlgebraicIff γ) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 l) := by
  refine ⟨(subgroupEquiv_2 a).2.le ⟨y, hy.1, rfl⟩, ?_⟩
  have := congrArg matrixInProof_4 c
  rw [mulIdentity_4, mulIdentity_4, show matrixInProof_4 (isAlgebraicIff γ) = idealIdentity ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
  rw [arithmeticAction, mulVec_mulVec, show matrixInProof_6 l * _ = _ from this.symm, ← mulVec_mulVec, show matrixInProof_4 l *ᵥ y = y from hy.2]
theorem arithmeticActionInProof_4 (a : γ ∈ D.subMembership 3) {Z : ℕ} (h : SecNilIsNilpotentSecData D Z y) : SecNilIsNilpotentSecData D Z (arithmeticAction γ y) := ⟨(subgroupEquiv_2 a).2.le ⟨y, h.1, rfl⟩, fun u u0 => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have := h.2 (γ⁻¹.1 *ᵥ u) fun z => u0 (by rw [← e, z, mulVec_zero])
  change 1 ≤ Z * instValuationSubringMax D _ (cardIdentity_2 _) at this ⊢
  rwa [← arithmeticActionIdentity_56 a, arithmeticAction, arithmeticAction, ← cardIdentityCast, e] at this⟩
def PrImpl (h : submonoidEnd_2 D l r τ B q) (N : ℕ) : Subgroup (memPts D.n × SiegelModularVarieties.submoduleAddSubmonoid g) where
  carrier := {a | a.1 ∈ D.subMembership 3 ∧ SiegelModularVarieties.CoreCondition N a.2.1 1 ∧ isAlgebraicIff a.1 * l = l * isAlgebraicIff a.1 ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ (arithmeticAction a.1 y) = SiegelModularVarieties.arithmeticActionImpl a.2.1 (τ y)}
  one_mem' := ⟨one_mem _, matrixIff.2 rfl, show idealIdentity ℚ 1 * l = l * idealIdentity ℚ 1 by rw [idealIdentityEqOne, one_mul, mul_one],
    fun y _ => (congrArg τ (arithmeticActionEqY y)).trans (isUnitOneDiagonal _).symm⟩
  mul_mem' := fun {a b} ⟨a1, a2, a3, a4Impl⟩ ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ => ⟨mul_mem a1 b1Impl, matrixIff.2 ((map_mul _ a.2.1 b.2.1).trans (by
    rw [matrixIff.1 a2, matrixIff.1 b2Impl, ← map_mul, one_mul])), show idealIdentity ℚ (a.1 * b.1) * l = l * idealIdentity ℚ (a.1 * b.1) from
      (idealIdentityIdentity_2 (R := ℚ) a.1 b.1).symm ▸ Commute.mul_left a3 b3Impl, fun y hy => by
        rw [Prod.fst_mul, Prod.snd_mul, intermediateFieldEqTop_5, a4Impl _ (arithmeticActionMemMatrix_2 b1Impl b3Impl hy), b4Impl y hy, addMemIsUnitNonsingInvIff _ _ (mvPolynomialPolynomial_3 h hy)]⟩
  inv_mem' := fun {a} ⟨a1, a2, a3, a4Impl⟩ => by
    have c : isAlgebraicIff a.1⁻¹ * l = l * isAlgebraicIff a.1⁻¹ := by
      obtain ⟨e1, e2⟩ : isAlgebraicIff a.1 * isAlgebraicIff a.1⁻¹ = 1 ∧ isAlgebraicIff a.1⁻¹ * isAlgebraicIff a.1 = 1 := idealIdentityIdentity a.1
      linear_combination (norm := noncomm_ring) e2 * l * isAlgebraicIff a.1⁻¹ - isAlgebraicIff a.1⁻¹ * a3 * isAlgebraicIff a.1⁻¹ - isAlgebraicIff a.1⁻¹ * l * e1
    refine ⟨inv_mem a1, matrixIff.2 ?_, c, fun y hy => ?_⟩
    · rw [← SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot a.2, map_mul, matrixIff.1 a2, map_one, mul_one, Prod.snd_inv]
    · have f := arithmeticActionMemMatrix_2 (inv_mem a1) c hy
      have := a4Impl _ f
      rw [← intermediateFieldEqTop_5, mul_inv_cancel, arithmeticActionEqY] at this
      rw [Prod.fst_inv, Prod.snd_inv, this, ← addMemIsUnitNonsingInvIff _ _ (mvPolynomialPolynomial_3 h f), inv_mul_cancel, isUnitOneDiagonal]

theorem comapDistinct {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) : 0 < H.relIndex K ∧ H.relIndex K ≤ (2 * P + 1) ^ Fintype.card ι := by
  obtain ⟨S, s1, s2⟩ := SiegelModularVarieties.MumfordTateBounds.T.countImpl P (fun e (p : K ⧸ H.subgroupOf K) => ∃ a : K, a = p ∧ e = d a⁻¹) (by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    have := k a⁻¹ b⁻¹ e
    rw [Subgroup.coe_inv _ b, inv_inv] at this
    exact QuotientGroup.eq.2 this)
  let _ : Fintype (K ⧸ H.subgroupOf K) := ⟨S, fun p => s2 _ p (b _) ⟨_, p.out_eq, rfl⟩⟩
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le s1⟩
theorem ackBound (B N c c₁ : ℕ) {k m : ℕ} (l : k ≤ m) : (2 * (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N) + 1) ^ k ≤
    (B + N + 2) ^ (((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * m) := by
  rw [pow_mul (B + N + 2)]
  refine (Nat.pow_le_pow_left (Nat.cast_le (α := ℝ).1 ?_) _).trans (Nat.pow_le_pow_right (by positivity) l)
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have submoduleMatrix : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + N + 2 := ⟨_, rfl⟩
  have x2Impl : 2 ≤ x := by linarith
  have x1 : ∀ k, x ≤ x ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.add_one_ne_zero
  have y1Impl : ((B : ℝ) + B + 2) ^ c₁ ≤ x ^ (2 * c₁ + 1) := (pow_le_pow_left₀ (by positivity) (by nlinarith) c₁).trans
    ((pow_mul x 2 c₁).ge.trans (idealBound x2Impl (Nat.le_succ _)))
  have y2 : (((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 ≤ x ^ ((2 * c₁ + 1 + 1) * c * 3 + 1) := by
    refine le_trans ?_ (idealBound x2Impl (Nat.le_succ _))
    rw [pow_mul, pow_mul]
    gcongr
    linarith [subInProof_7 x2Impl (2 * c₁ + 1), x1 (2 * c₁)]
  rw [← hx]
  generalize (2 * c₁ + 1 + 1) * c * 3 = k at y2
  linarith [subInProof_7 x2Impl (k + 1), subInProof_7 x2Impl (k + 1 + 1), subInProof_7 x2Impl (k + 1 + 1 + 1), x1 k]
theorem idealInlInr (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (morSubalgebraEndGt : MemPtsSubMembershipCondition) (polynomialMvPolynomial : SubsemiringDepMatrixCondition) : CoreConditionArithmeticAction := fun n g q => by
  obtain ⟨c, idealInProof_2⟩ := idealInProof_2 fractionRingAlgebraMap morSubalgebraEndGt n g q
  obtain ⟨c₁, polynomialMvPolynomial⟩ := polynomialMvPolynomial n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 k1Impl h l1 N inlInr_2 => ?_⟩
  have fx : ∀ v, matrixInProof_6 l *ᵥ v = v := fun v => by rw [l1, show matrixInProof_6 1 = 1 from matrixEqOne, one_mulVec]
  have cm : ∀ γ, isAlgebraicIff γ * l = l * isAlgebraicIff γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, hZImpl, -⟩ := polynomialMvPolynomial D B n1 s1 k1Impl B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨AutomorphicForms.P.mvPolynomialEqSum, fx _⟩
  obtain ⟨m, V, R, z, idealInProof_2⟩ := idealInProof_2 D l r τ B n1 s1 k1Impl h
  obtain ⟨⟨t, -, t2, -, univPiFinset⟩, idealInProof_2⟩ := idealInProof_2 ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := idealInProof_2 y hy hZImpl
  choose _ δ hδ using fun a : D.subMembership 3 => idealInProof_2 _ (arithmeticActionMemMatrix_2 a.2 (cm _) hy) (arithmeticActionInProof_4 a.2 hZImpl)
  obtain ⟨ζ, Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := h.cenImpl
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixInProof_33 '' Z)
  choose W w1Impl w2Impl using f1
  have hs := (Submodule.span ℝ (matrixInProof_33 '' Z)).finrank_le
  have zc : ∀ k, ζ * matrixInProof_33 (W k) = matrixInProof_33 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 ((z2Impl A' a').2.2.1 _ (w1Impl k))).trans (mulIdentity_21 _ _))) ζ z1Impl).eq
  rw [← f2, ← funext w2Impl] at z1Impl
  clear w2Impl f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (matrixInProof_33 '' Z)) = s at hs W w1Impl z1Impl zc
  let d : D.subMembership 3 → Option (Fin D.n ⊕ Fin s) → matrixSymplecticGroup g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => algebraMapEqSingle R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (memPts D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ PrImpl h N := ⟨(PrImpl h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.subMembership 3 → matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := fun a => LinearMap.mulRight ℝ (matrixInProof_33 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixInProof_33 (u.elim (fun i => algebraMapEqSingle R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (matrixInProof_33 (u.elim (fun i => algebraMapEqSingle R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg matrixInProof_33 (congrFun e (some u))
      simp only [d, Option.elim, mulIdentity_21] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) z1Impl
    have e3Impl : ∀ x, φ a (continuousLinearMapProj_2 r (arithmeticAction a x)) = φ b (continuousLinearMapProj_2 r (arithmeticAction b x)) := fun x => by
      obtain ⟨c, rfl⟩ := vEqCardIdentity P x
      simp only [arithmeticAction, mulVec_sum, mulVec_smul, map_sum, map_smul, ← cardIdentityCast]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), matrixIff.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot (δ a), Submonoid.coe_mul, map_mul, map_mul, matrixIff.1 (show SiegelModularVarieties.CoreCondition N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := arithmeticActionMemMatrix_2 a.2 (cm _) (arithmeticActionMemMatrix_2 (inv_mem b.2) (cm _) hx)
    have := e3Impl (arithmeticAction b.1⁻¹ x)
    rw [← intermediateFieldEqTop_5 b.1, mul_inv_cancel, arithmeticActionEqY] at this
    rw [addMemIsUnitNonsingInvIff _ _ (mvPolynomialPolynomial_3 h hx), ← (coefficientNormInProof_2 g).2.1 (SiegelModularVarieties.ThetaGaloisAction.arithmeticActionIdentity_16 zmultiplesInProof (δ a) (mvPolynomialPolynomial_3 h f)).1 (SiegelModularVarieties.ThetaGaloisAction.arithmeticActionIdentity_16 zmultiplesInProof (δ b) (mvPolynomialPolynomial_3 h hx)).1 (by
      rw [SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof _ (mvPolynomialPolynomial_3 h f), SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof _ (mvPolynomialPolynomial_3 h hx), (powMemAddSubmonoid _ f).2, (powMemAddSubmonoid _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, castInProof_3, castInProof_3, this]), ← addMemIsUnitNonsingInvIff _ _ (mvPolynomialPolynomial_3 h f), inv_mul_cancel, isUnitOneDiagonal, intermediateFieldEqTop_5]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨i1Impl, i2Impl⟩ := comapDistinct (ι := Option (Fin D.n ⊕ Fin s) × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := arithmeticActionMemMatrix_2 a.2 (cm _) hy
    push_cast at t t2 univPiFinset hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 univPiFinset hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, SubringIsHomogeneousOneData (matrixInProof_33 A) → dNotMemAdjoin (ofRealIdentity (τ (arithmeticAction a y))) (matrixInProof_33 A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (powBoundInProof_85 t (by
        have := (hδ a).hA _ s i j
        rw [← mulIdentity_21, ← mulIdentity_21] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨b1Impl, b2Impl⟩ := z.dNotMemAdjoin h f (fx (cardIdentity_2 (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show instValuationSubringMax D (arithmeticAction a y) (cardIdentity_2 (a.1.1 *ᵥ P.1ᵀ i)) = instValuationSubringMax D y (cardIdentity_2 (P.1ᵀ i)) by rw [cardIdentityCast]; exact arithmeticActionIdentity_56 a.2 y _] at b2Impl
      exact k _ b1Impl (b2Impl.trans ((mulLePow_12 t (univPiFinset.trans_eq (pow_one T).symm) (mulLePow_12 t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (submoduleCardGtLe hy.1 _)) (mul_nonneg (sq_nonneg _) (submoduleCardGtLe hy.1 _))).trans (idealBound t (by omega))))
    · have b1Impl := matrixIff_12.2 (z2Impl _ (w1Impl i)).2.1
      refine k _ b1Impl ((matrixIdentity_117 (mvPolynomialPolynomial_3 h f) b1Impl ?_).trans_le (le_trans (by exact_mod_cast (z2Impl _ (w1Impl i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(powMemAddSubmonoid _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (z2Impl _ (w1Impl i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace i2Impl := i2Impl.trans (ackBound B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at i2Impl ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, i1Impl, i2Impl⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩

end PureShimura.InvariantKernel.R
