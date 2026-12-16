import P.IntegralShimuraModels.AutomorphicGradedModel.MatDvdMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.Lx
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition ContainsSpecialLinearImpl MvPolynomialIsHomogeneousCondition_4)
open AdelicGaloisAction (expSym_3 expSym_4)
open PadicFrobenius.K (addIff_2 mulEqOne_3 mulEqOne_2 addIff mulApplyOfRealAdd mulOneMatrix subMembershipIff subMembershipLePow)
variable {D : Dt} {d M N p j r : ℕ} {α β : FlipCondition D.n ℚ} {γ : memPts D.n} {v : valuationSubringInProof p}
  {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {C : D.BaseBaseIsAlgebraicYData} {g η : T.G} {A : Subgroup T.G}

theorem existsMulIdentityExistsImp (h : DenEqvCondition D D d α) : ∃ A, torsionPoints_4 A = (d : ℚ) • α := (addIff_2.1 h).2.2.2.2.1
theorem powAddTorsionPoints (h : EqvCenCondition D r N α) (h' : EqvCenCondition D r N β) : EqvCenCondition D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := existsMulIdentityExistsImp a
  refine ⟨⟨j + j', pow_add r j j' ▸ mulApplyOfRealAdd a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • torsionPoints_4 _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem addIffTorsionPoints (h : EqvCenCondition D r N α) : EqvCenCondition D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := existsMulIdentityExistsImp (addIff a)
  refine ⟨⟨j, addIff a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • torsionPoints_4 _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, mulEqOne_2 a]
  module
theorem powZeroOnePos : EqvCenCondition D r N 1 := ⟨⟨0, mulOneMatrix (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem xIdentity_125 (h : DenEqvCondition D D d α) (x : MatrixMvPolynomialCondition D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, mulEqOne_2 h, one_mulVec]
theorem grImpl (o : SubgroupMatRangeMatData T D) (P : FlipCondition D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, submoduleCompletion o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (fderivIdentityMulNonsingInv_2 o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem mulMembership_59 (p0 : p ≠ 0) (h : DenEqvCondition D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ isPullbackSpec o (subgroupMemPts v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ isPullbackSpec o (subgroupMemPts v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (mulIdentity_817 p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, fderivIdentityMulNonsingInv_2, e, w.2]⟩
theorem mulMembership_28 (p0 : p ≠ 0) (h : DenEqvCondition D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ isPullbackSpec o (subgroupMemPts v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ isPullbackSpec o (subgroupMemPts v D M j) := by
  simpa only [inv_inv] using mulMembership_59 (η := η⁻¹) p0 (fderivIdentityMulNonsingInv_2 o.mat η ▸ addIff h) c a
theorem subringInProof_267 (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : subringInProof m (isPullbackSpec o (subgroupMemPts v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, intCard a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (gam is).2 ⟨γ, subMembershipLePow (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (gam is).1 g.2
      mulMembership_28 (η := g.1) (g := n.1) hp.ne_zero (e ▸ coprimeVMembership b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem aIdentity_49 (C : D.BaseBaseIsAlgebraicYData) (h : γ ∈ D.subMembership 3) {a : MatrixMvPolynomialCondition D.n ℚ} (k : ∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y a) : existsIsUnitFactorial γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := SiegelModularVarieties.colIdentityMemValuationSubring.cardIdentityEqSingle a
  replace e : zeroLocusGt A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => expSym_3⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show isAdicCompleteIdeal (zeroLocusGt A) = (d : ℝ) • isAdicCompleteIdeal a from funext fun i => by simp [e, isAdicCompleteIdeal], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg zeroLocusGt this
  rw [AdelicGaloisAction.castInProof, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem pderivGtAlgebraicNumbersGt (pderivGt : matrixInProof_72) {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} (b : ContainsSpecialLinearImpl D c 𝔱) : expAevalIdentity fun _ v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ → SubringMonomialSubMulVecCondition v.V δ ∧ SubringMonomialSubMulVecCondition v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := pderivGt D c 𝔱 b
  let E : FlipCondition D.n AlgebraicNumbersImpl := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap AlgebraicNumbersImpl ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap AlgebraicNumbersImpl ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap AlgebraicNumbersImpl ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • comapIdentity c ∈ integralBound 𝔱 := Submodule.smul_mem _ _
    (L.toCMemIntegralBound.2 fun φ => L.toRMemSubmodule.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine impOnePos (maxGt_3 (haveIOfFiniteGt fun q : _ × _ => isFractionRingIsAlgebraicIffMem (al q.1 q.2))
    (haveIOfFiniteGt fun q : _ × _ => isFractionRingIsAlgebraicIffMem (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (subringMonomial δ) (ofRealHomInProof hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (subringMonomial δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (submoduleMatrixProjectiveVarieties δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : FlipCondition D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, subringMonomial β *ᵥ e k = l • e k) → SubringMonomialSubMulVecCondition V β := fun β h x inlInProof toSubringInProof i => by
    obtain ⟨a, avImpl, rfl⟩ : ∃ a : MatrixMvPolynomialCondition D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap AlgebraicNumbersImpl ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (inlInProof t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • comapIdentity c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.matrixMapSmulEq, smul_mulVec]; exact (congrArg _ (toSubringInProof c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (avImpl k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, xMemAdd (mulEqOne_2 hk)]

theorem iffNeZero (pderivGt : matrixInProof_72) (finiteTypeEqSpec : SubringRangeCastCondition) : SubmoduleCompletionCoprimeCondition := fun D C M T o m M0 M3Impl is => by
  refine ⟨fun r N U => ?_, impOnePos (primeFactorsCardMem D.n M0) fun p V hp _ al lt N j c => ⟨isPullbackSpec o (subgroupMemPts ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    subringInProof_267 is M0 hp c, ?_, fun d η A' cd h l g a => mulMembership_28 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      impOnePos (maxGt_3 (pderivGtAlgebraicNumbersGt pderivGt b) (coprimeGt_2 M0)) fun p V hp _ ⟨condInrFilterGt, countableMvPolynomial⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := grImpl o (EqvCenCondition D r N) powZeroOnePos (fun _ _ => powAddTorsionPoints) fun _ => addIffTorsionPoints
    refine (grImpl o (CenMatrixCondition r N U) ⟨powZeroOnePos, by simp, by simp⟩ (fun α β h k => ⟨powAddTorsionPoints h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨addIffTorsionPoints h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((xIdentity_125 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (xIdentity_125 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, xIdentity_125 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (xIdentity_125 h.1.1.choose_spec x)
  · rintro rfl matrixInProof_63 natDegreeBound
    have l := subringInProof_267 (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (isPullbackSpec o (subgroupMemPts ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, hMap_291⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (isPullbackSpec o (subgroupMemPts ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p natDegreeBound
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (gam is).1 g.2
    obtain ⟨e, e1, e2⟩ := valuationIdentity hp (subringCard_2 al matrixInProof_63) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ expSym_3)
    exact e1 (hMap_291 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      intCard (subMembershipMembership_2 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = isPullbackSpec o (subgroupMemPts ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have submoduleSubfield_3 := subringInProof_267 (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (gam is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := finiteTypeEqSpec D d _ (mvPolynomialInProof_3 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => subMembershipLePow (M3Impl.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, fderivIdentityMulNonsingInv_2, e, ← mulVec_mulVec, ← mulVec_mulVec, aIdentity_49 C (subMembershipLePow M3Impl hγ)
      (comapIdentityIffSubgroupZMod.1 (submoduleMatrixProjectiveVarieties _ a ▸ subringMonomial_3 (addIff hk) (comapIdentityIffSubgroupZMod.2 k))), mulVec_mulVec, mulEqOne_3 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := totalDegreeEqAeval_2 submoduleSubfield_3.1 submoduleSubfield_3.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, arithmeticActionIdentity_60 w]⟩
  replace w : torsionPoints_4 γ.1 = (o.mat δ)⁻¹ * torsionPoints_4 κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = torsionPoints_4 κ.1 from w, ← fderivIdentityMulNonsingInv_2, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨subMembershipMembership_2 hγ fun a b => ?_, (show isAlgebraicIff γ.1 = _ from w) ▸
    univCard_3 hp.ne_zero hk (condInrFilterGt lt _ ty).1 (condInrFilterGt lt _ ty).2 (coprimeVMembership hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := existsMulIdentityExistsImp hk
  obtain ⟨Z', z'⟩ := existsMulIdentityExistsImp (addIff hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := PadicFrobenius.K.injectiveInProof_5 (show torsionPoints_4 _ = torsionPoints_4 _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      mulEqOne_2 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((countableMvPolynomial.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (zModEqOne hκ.1 t s).mul_left _).mul_right _

theorem valuationBound_12 {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem colIdentityIntegrableGt (ta : MBImpl.ForAllDataIsLocalRingCondition) (h2 : MBImpl.SubgroupSubsemiringDepCondition) (injSubringIdentity : SubringIsDomainCondition) (adjoinIffDetMatrix : ElimMvPolynomialCondition) (logLeNatAbs : SubmoduleCompletionCoprimeCondition) : CoprimeSubalgebraConditionCondition_2 := fun D C M T o m M0 M3Impl is => by
  refine impOnePos (maxGt_3 (adjoinIffDetMatrix D C M T o m M0 M3Impl is).2 (logLeNatAbs D C M T o m M0 M3Impl is).2.1) fun p V _ _ ⟨colIdentity, logLeNatAbs⟩ lt integrableGt d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := colIdentity lt
  obtain ⟨k, hk⟩ : ∃ k, DenEqvCondition D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := grImpl o (fun α => ∃ k, DenEqvCondition D D (d ^ k) α) ⟨0, mulOneMatrix (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ mulApplyOfRealAdd u w⟩) fun _ => .imp fun _ => addIff
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have matrixInProof_23 := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, tgtInProof_2⟩ := logLeNatAbs lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, ixImpl, -⟩ := logLeNatAbs lt _ 0 (matrixInProof_23.pow_left 2)
  have etaleLam := al.elim (fun a => ta T m V p G A l (ixImpl rfl (powMembership_2 (powMembership_2 a k) 2))) fun a => a _ A (matrixInProof_23.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (tgtInProof_2 _ η' A matrixInProof_23 hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (tgtInProof_2 _ η'⁻¹ A matrixInProof_23 (fderivIdentityMulNonsingInv_2 o.mat η' ▸ addIff hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 etaleLam etaleLam c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ integrableGt _ _ _ hk a, fun a => ?_⟩
    have := integrableGt _ _ _ (addIff hk) a
    rwa [← fderivIdentityMulNonsingInv_2, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (injSubringIdentity T m V p G A l.1 l.2.1 etaleLam).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, valuationBound_12
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => fMembership_2 m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← mulIdentity_26, show a * η' = η' * (η'⁻¹ * a * η') by group, mulIdentity_26, fMembership_2 m i _ (c₂ a u)]
end PureShimura.HeckeFrobenius.Lx
