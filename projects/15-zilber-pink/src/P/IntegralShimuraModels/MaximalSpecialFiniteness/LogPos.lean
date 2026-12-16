import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatPowLeft
import P.IntegralShimuraModels.MaximalSpecialFiniteness.Dense
import P.IntegralShimuraModels.MaximalSpecialFiniteness.InlLeExp
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ValuationSubring
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ValuationSubring2
import P.IntegralShimuraModels.MaximalSpecialFiniteness.HasDerivAtEqEta

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeFrobenius.Lx
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition ContainsSpecialLinearImpl MvPolynomialIsHomogeneousCondition_4)
open AdelicGaloisAction (expSym_3 expSym_4)
open PadicFrobenius.K (addIff_2 mulEqOne_3 mulEqOne_2 addIff mulApplyOfRealAdd mulOneMatrix subMembershipIff subMembershipLePow)
variable {D : Dt} {d M N p j r : ℕ} {α β : FlipCondition D.n ℚ} {γ : memPts D.n} {v : valuationSubringInProof p}
  {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {C : D.BaseBaseIsAlgebraicYData} {g η : T.G} {A : Subgroup T.G}
theorem pderivGtEquivFinGt {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (pderivGt : PureShimuraBounds.M.matrixInProof_72 ℱ) {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {R} (z₀ : PureShimuraBounds.M.KerIsOfFinAddOrderRangeKerData D c 𝔱 R) :
    PureShimuraBounds.M.Bp (ℱ (ℱ R)) fun _ v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ → SubringMonomialSubMulVecCondition v.V δ ∧ SubringMonomialSubMulVecCondition v.V δ⁻¹ := by
  obtain ⟨e, smImpl, he⟩ := pderivGt D c 𝔱 R z₀
  have al := fun i j => PureShimuraBounds.M.rangeIffIsAlgebraic (smImpl i j)
  have b := z₀.2.1
  have := equivFinInProof.subMemSubmodule z₀.1.1
  let E : FlipCondition D.n AlgebraicNumbersImpl := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap AlgebraicNumbersImpl ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap AlgebraicNumbersImpl ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap AlgebraicNumbersImpl ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • comapIdentity c ∈ integralBound 𝔱 := Submodule.smul_mem _ _
    (L.toCMemIntegralBound.2 fun φ => L.toRMemSubmodule.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (PureShimuraBounds.M.haveIOfFiniteGt fun q : _ × _ => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem (smImpl q.1 q.2))
    (PureShimuraBounds.M.haveIOfFiniteGt fun q : _ × _ => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem (c := (E⁻¹ q.1 q.2).1) (equivFinInProof.instInvMatrix (E := of e) smImpl F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (equivFinInProof.auxTerm R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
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
theorem equivFinIff {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (finiteTypeEqSpec : SubringRangeCastCondition) (pderivGt : PureShimuraBounds.M.matrixInProof_72 ℱ) : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition (PureShimuraBounds.casesZero ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, M3Impl, is, _, _⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  refine ⟨fun r N U => ?_, PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n M0) fun p V hp _ al lt N j c => ⟨isPullbackSpec o (subgroupMemPts ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    subringInProof_267 is M0 hp c, ?_, fun d η A' cd h l g a => mulMembership_28 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (pderivGtEquivFinGt equivFinInProof pderivGt b) (PureShimuraBounds.M.coprimeGt_2 M0)) fun p V hp _ ⟨condInrFilterGt, countableMvPolynomial⟩ lt N j A δ cN l ty g hg fx => ?_⟩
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
theorem equivFinMaxGt {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (ta : MBImpl.ForAllDataIsLocalRingCondition) (h2 : MBImpl.SubgroupSubsemiringDepCondition) (injSubringIdentity : SubringIsDomainCondition) (adjoinIffDetMatrix : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 (PureShimuraBounds.casesZero ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, M3Impl, is, _, _⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (adjoinIffDetMatrix D C M T o m R z₀).2 (logLeNatAbs D C M T o m R z₀).2.1) fun p V _ _ ⟨colIdentity, logLeNatAbs⟩ lt integrableGt d cd al η h η' hη => ?_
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
namespace PureShimura.HeckeFrobenius.hInlGt
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition Bd subfieldInProof_2 OverValuationCondition_2 SubmoduleSubmoduleValuationCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : valuationSubringInProof p} {y : MatrixMvPolynomialCondition D.n ℝ}
  {f f' : T.R}
theorem matInProof_6 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (colIdentityIntegrableGt : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (al : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) {M R r} (z₀ : PureShimuraBounds.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    PureShimuraBounds.M.BsImpl (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, DenEqvCondition D D (r ^ j) (o.mat η)) → intermediateFieldAlgebraicClosure m v.V Δ := by
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.impPrime (colIdentityIntegrableGt _ _ _ _ o m R z₀)) (PureShimuraBounds.M.powGt_6 equivFinInProof R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (PureShimuraBounds.M.impPrime (PureShimuraBounds.M.matrixEqMul_14 al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem elimEquivFin_2 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (lv : F.CanonicalHeightsImpl) (injSubringIdentity : SubringIsDomainCondition) (leAntisymmFderivIdentity : IsIntegralMatrixCondition) (valuationCen : ValuationRationalPointCondition_2) (pderivGt : matrixInProof_72) (al : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (adjoinIffDetMatrix : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S)
    (iffNeZero : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (colIdentityIntegrableGt : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (detMatrixInj : PureShimuraBounds.M.CoprimeCondition ℱ S) (tyInProof : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_3 ℱ S) (valuationEqMinpoly : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition ℱ S) : PureShimuraBounds.M.SubmoduleMeasureCondition (PureShimuraBounds.casesZero ℱ) S := by
  intro D c 𝔱 R elimInProof_5 n n0 _
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBoundIdentity := elimInProof_5.2.1
  have M0 : 0 < 3 * n := by omega
  have M3Impl := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := detMatrix.mapDomainEqDegree (R := (ℱ R)) rfl (PureShimuraBounds.M.castLeMatrix elimInProof_5.1) ⟨M0, M3Impl, equivFinInProof.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (adjoinIffDetMatrix _ _ _ _ o m _ z₀).1 _ (pderivGt D c 𝔱 factorialBoundIdentity).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)
  have submatrixInProof := xs.totalDegreeEqAeval
  obtain ⟨I, -⟩ := m.imm x
  refine PureShimuraBounds.M.withReducibleLeRfl_3 (PureShimuraBounds.M.maxGt (detMatrixInj D _ 𝔱 _ T o m _ elimInProof_5.up z₀) (tyInProof D _ 𝔱 _ T o m _ elimInProof_5.up z₀)) fun r _ hr _ ⟨natDegreeEqQ, den⟩ => ?_
  have := equivFinInProof.subMemSubmodule (show 65536 ≤ r by omega)
  choose W _ _ _ natDegreeEqQ using fun U : {U | ValuationPrimesFinrankCondition (o.pr x) 𝔱 U} => natDegreeEqQ U U.2 x rfl xs.up I
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGtLeISup natDegreeEqQ) (PureShimuraBounds.M.maxGt den (matInProof_6 equivFinInProof colIdentityIntegrableGt al z₀.up hr le_rfl))) (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.impPrime (adjoinIffDetMatrix _ _ _ _ o m _ z₀).2)
    (PureShimuraBounds.M.impPrime (iffNeZero _ _ _ _ o m _ z₀).2.1)) (PureShimuraBounds.M.maxGt (valuationEqMinpoly D _ 𝔱 _ T o m _ elimInProof_5.up z₀) (PureShimuraBounds.M.impPrimeGt_2 xs.mvPolynomialEqAeval))))
    fun p v hp ⟨⟨natDegreeEqQ, den, K⟩, ⟨⟨G, colIdentity, op, _, op'⟩, logLeNatAbs⟩, etaleLam, pxImpl⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (iffNeZero _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl pxImpl
  have top : ∀ η ∈ Δ, CenMatrixCondition r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.xEqZero_2 D.mem (ext_iff_mulVec.2 fun z => by rw [L.mulVecDotProductEq, L.cenIff.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : FlipCondition D.n ℚ → Prop}, (∃ α, CenMatrixCondition r (3 * n) U α ∧ Q α) → ∃ j α, DenEqvCondition D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.cenIff.2 fun x k => by rw [L.mulVecDotProductEq, h x k, neg_zero]), e⟩
  have two : ∀ U, ValuationPrimesFinrankCondition (o.pr x) 𝔱 U → ∀ A, subringInProof m A → m.Et v.V A → ∀ O O', IndexMatrixCondition_2 v o m A O → IndexMatrixCondition_2 v o m A O' → (∃ y ∈ D.submoduleSubmodule U (o.pr x), y ∈ O) →
      (∃ y ∈ D.submoduleSubmodule U (o.pr x), y ∈ O') → ∃ α, CenMatrixCondition r (3 * n) U α ∧ algebraicIndependentEqZero α (o.pr x) ∈ O ∧ algebraicIndependentEqZero α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (iffNeZero _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := idealMembership_2 colIdentity K pxImpl submatrixInProof h a ((natDegreeEqQ ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := idealMembership_2 colIdentity K pxImpl submatrixInProof h' a' ((natDegreeEqQ ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := valuationBound_4 K pxImpl b b' d d' fun t => by
      have i := (injSubringIdentity T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (natDegreeEqQ ⟨U, rk⟩).2 Δ j j' g f (cardLePow_5 bot_le b) f' (cardLePow_5 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (natDegreeEqQ ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := idealMembership_2 colIdentity K₀ pxImpl submatrixInProof (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := idealMembership_2 colIdentity K₀ pxImpl submatrixInProof (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := valuationBound_4 K₀ pxImpl b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.Pt v.V z → ⟨f, (leAntisymmFderivIdentity T m _ p G).1.le b⟩ ∈ m.aevalIdentity_2 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (valuationCen T m _ p G).1 f (cardLePow_5 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, valuationLtOne⟩ := G.2
      exact (valuationLtOne.adjoinMembership_2.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, mulIdentity_96 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := logLeNatAbs 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, IndexMatrixCondition_2 v o m m.Γ O → IndexMatrixCondition_2 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (cardLePow_5 l.2.1)
    exact (two U rk A l (etaleLam 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, mulIdentity_96 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := logLeNatAbs M 0 cp
  have E := etaleLam M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := idealMembership_2 colIdentity K₀ pxImpl submatrixInProof (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := valuationBound_4 K₀ pxImpl b b c c fun t => by
      have b := cardLePow_5 bot_le (mul_mem b b)
      have := (valuationCen T m _ p G).1 _ b (((valuationCen T m _ p G).2 Δ x K₀ (multiplicativeIff lv is g) pxImpl den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end PureShimura.HeckeFrobenius.hInlGt
namespace PureShimura.NumberFieldValuationCondition_2.CommuteFourTheory
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius PureShimura.HeckeFrobenius.hInlGt
open matrixInProof_3 (valuationSubringInProof DenEqvCondition DimFinrankCondition ActValidCondition MvPolynomialIsHomogeneousCondition_4)
variable {D : Dt} {p M N : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {𝔱 : CoeffConstantZeroCondition D.n}
theorem dynamicalSetting {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (ta : SubringMvPolynomialCondition_4) (div : SubalgebraIsTranscendenceBasis) (den : IsAlgClosedMvPolynomialCondition_2) (powDvdIdeal : HeckeFrobenius.MBImpl.ForAllDataIsLocalRingCondition) (ofNatCond : PureShimuraBounds.M.logHeightDistinct ℱ S) (nb : PureShimuraBounds.M.mulIdentityEqMatrix ℱ) (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder ℱ)
    (gp : PureShimuraBounds.M.IsHomogeneousAevalCondition ℱ S) (colIdentityIntegrableGt : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (adjoinIffDetMatrix : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) : PureShimuraBounds.M.DynamicalSettingImpl (PureShimuraBounds.casesZero ℱ) S := by
  intro D 𝔱 ρ C M T o m R submoduleInProof_2 z₀
  obtain ⟨M0, M3Impl, is, _, _⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  have on := submoduleInProof_2.1
  obtain ⟨d, x, _, d0, pxImpl, xs, h⟩ := ofNatCond D 𝔱 ρ C M T o m R submoduleInProof_2 z₀
  have r' := xs.totalDegreeEqAeval
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 M3Impl is x pxImpl
  refine PureShimuraBounds.M.withReducibleLeRfl_3 (gp D 𝔱 ρ C M T o m R submoduleInProof_2 z₀) fun r _ hr _ gp => ?_
  have := equivFinInProof.subMemSubmodule (show 65536 ≤ r by omega)
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.onePosMatrixGt (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (submoduleInProof_2.factorialBoundIdentity z₀.sd).up (Nat.mul_pos M0 d0) (equivFinInProof.mul _))) (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.powGt_6 equivFinInProof r D.n hr.pos) (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.impPrimeGt_2 h)
      (PureShimuraBounds.M.impPrimeGt_2 (nb D 𝔱 ρ M R z₀.sd submoduleInProof_2 z₀.mvPolynomialInProof_3))) (PureShimuraBounds.M.impPrime gp)) (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.impPrime (colIdentityIntegrableGt D C M T o m R z₀)) (PureShimuraBounds.M.impPrime (adjoinIffDetMatrix D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, mvPolynomialIff, -, colIdentity, -⟩ Δ y grImpl pyImpl pt'
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (submoduleSpanMono_2 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := existsHaveIAdjoinMembership G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have ixImpl : ∀ j, ixImpl m m (δ j)⁻¹ ≤ p + 1 := fun j => (ValuationAlgebraMapCondition.mulMembership hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (botLtIdentity D) (mul_one _)
      (Commute.one_left _) (matrixMapApply (by simp) (h' j)))
  have cr : ∀ j, addSubgroupInProof_2 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, l2Impl, expLeNorm, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := valueNeZero_12 m (δ j • x)
    have q := renameEqAeval (m := m) t (δ j • x) i
    have q' := renameEqAeval (m := m) (s j) (δ j • x) i
    rw [expLeNorm] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, ixImpl j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation l2Impl⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← smulInvSmulMulIdentityEq]
    exact div_mem (r' _) (totalDegreeEqAeval r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ grImpl fun j => ⟨matrixMapApply (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have totalDegreeIffEval := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((grImpl η).1 (le a)).1
    refine mvPolynomialIff (fun _ α c k ⟨_, i⟩ => ?_) _ (coprimeInProof hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : matrixInProof_3.algebraicIndependentEqZero α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (colIdentity x').2 (existsValuationSubringAlgebraMap cp x')) g ixImpl fun j => ⟨(l j).1, powDvdIdeal T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (pxImpl.trans pyImpl.symm)
  refine fun a va => totalDegreeIffEval a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, valuationEqOne_20 pt pt'])
  rwa [T.mvPolynomialNeAeval, mul_smul, inv_smul_smul] at this
end PureShimura.NumberFieldValuationCondition_2.CommuteFourTheory
namespace PureShimura.HeckeFrobenius
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid Bd subfieldInProof_2 ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic OverValuationCondition_2 SubmoduleSubmoduleValuationCondition SubMembershipCoprimeRedUData)
theorem elimEquivFin_5 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (secInProof_4 : ValuationSubringAevalCondition) (hRA : StarCastGtCondition) (injectiveAlgebraMap_25 : matrixInProof_72) (matInProof_8 : ContainsSpecialLinearComapIdentity) (matInProof_9 : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder ℱ) (matInProof_14 : PureShimuraBounds.M.ValuationSubringPrimeCondition ℱ S) (leAddOfNonnegLeft : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S)
    (matInProof_11 : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (secInProof_5 : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (matInProof_10 : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S) (matInProof_13 : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_3 ℱ S) : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition (PureShimuraBounds.casesZero ℱ) S := by
  intro D c 𝔱 M T o m R elimInProof_5 z₀
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have containsSpecialLinearLog := elimInProof_5.2.1
  obtain ⟨r, -, hr, -, l, existsMemOfMeasureNeZeroOfAe⟩ := matInProof_11.ex (matInProof_13 D c 𝔱 M T o m R elimInProof_5 z₀) (ℱ R)
  have := equivFinInProof.mono l
  have hDvdRflIdentity := matInProof_14 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r elimInProof_5.up (matInProof_10 D _ c 𝔱 R rfl elimInProof_5).up hr (by omega) existsMemOfMeasureNeZeroOfAe.up
  obtain ⟨x, hxc, xs⟩ := (leAddOfNonnegLeft D _ M T o m R z₀).1 c (injectiveAlgebraMap_25 D c 𝔱 containsSpecialLinearLog).1 elimInProof_5.2.2.1
  have hxQ := xs.totalDegreeEqAeval
  have hCc := (matInProof_8 D c 𝔱 containsSpecialLinearLog).1
  have hL := secInProof_5 D _ M T o m R z₀
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt hDvdRflIdentity (matInProof_9 D c 𝔱 3 R elimInProof_5 three_pos (by omega))) (PureShimuraBounds.M.primeImp
    (PureShimuraBounds.M.maxGt_2 (leAddOfNonnegLeft D _ M T o m R z₀).2 (PureShimuraBounds.M.maxGt_2 hL.2.1 (PureShimuraBounds.M.maxGt_2 (hL.2.2 c 𝔱 elimInProof_5) (PureShimuraBounds.M.impPrimeGt xs.mvPolynomialEqAeval)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, hl2Impl, realInProof_36, hptImpl⟩ N j A hN hA
  obtain ⟨δ', hLe_2⟩ := ht _ hCc
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := hLe_2.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (secInProof_4 T m v.V p hgd.1 x).1 hptImpl
  obtain ⟨s, Φ, hbasisInr, -⟩ := hb δ x I τ hLe_2 hxc hxQ hτ
  obtain ⟨A', hA', basisInProof_18, -⟩ := hl2Impl N j hN
  have hIntegrableGtMul_2 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst hIntegrableGtMul_2
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A hbasisInr basisInProof_18 (realInProof_36 N j A δ hN hA hLe_2)
end PureShimura.HeckeFrobenius
namespace PureShimura.HeckeFrobenius
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv DimFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff algebraicIndependentEqZero MvPolynomialIsHomogeneousCondition_4)
theorem diagonalIdentity_9 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (secInProof_4 : ValuationSubringAevalCondition) (matInProof_17 : SubringFullConditionCondition) (al : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) (matInProof_14 : PureShimuraBounds.M.ValuationSubringPrimeCondition ℱ S) (leAddOfNonnegLeft : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (matInProof_11 : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ)
    (secInProof_5 : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (matInProof_10 : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S) (matInProof_12 : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (matInProof_13 : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_3 ℱ S) (matInProof_18 : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition ℱ S) (conjInProof_28 : PureShimuraBounds.M.MatCondition_3 ℱ S) : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_3 (PureShimuraBounds.casesZero ℱ) S := by
  intro D 𝔱 T o m x R elimInProof_5 z₀ xs m₀ hm₀ matrixIdentity_5
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have hxQ := xs.totalDegreeEqAeval
  have hElimIdentity_16 := conjInProof_28 D _ 𝔱 R elimInProof_5 m₀ hm₀ matrixIdentity_5
  obtain ⟨r, -, hr, _, l, hMatrixZModEqZMod, hDr⟩ := matInProof_11.ex (PureShimuraBounds.M.maxGt hElimIdentity_16.2 (matInProof_13 D _ 𝔱 3 T o m R elimInProof_5 z₀)) (ℱ R)
  have := equivFinInProof.mono l
  have := equivFinInProof.mul R (a := 3) (c := m₀)
  have hDvdRflIdentity := matInProof_14 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r elimInProof_5.up (matInProof_10 D _ _ 𝔱 R rfl elimInProof_5).up hr (by omega) hDr.up
  have hL := secInProof_5 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := PureShimuraBounds.M.withReducibleLeRfl_4 (b := PureShimuraBounds.casesZero ℱ R) (PureShimuraBounds.M.maxGt hMatrixZModEqZMod (PureShimuraBounds.M.maxGt hDvdRflIdentity (PureShimuraBounds.M.maxGt (matInProof_18 D _ 𝔱 3 T o m R elimInProof_5 z₀) hDr)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.maxGt_2 hR (PureShimuraBounds.M.maxGt_2 hElimIdentity_16.1 (PureShimuraBounds.M.maxGt_2 (leAddOfNonnegLeft D _ 3 T o m R z₀).2
    (PureShimuraBounds.M.maxGt_2 hL.2.1 (PureShimuraBounds.M.maxGt_2 (matInProof_12 D _ 3 T o m R z₀) (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.matrixEqMul_14 al rfl elimInProof_5.1) (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.impPrimeGt xs.mvPolynomialEqAeval) (PureShimuraBounds.M.factorialPosNotLeLt r)))))))) ?_⟩
  rintro p v hp ⟨hValueEqZero_16, hunr, ⟨hgd, hSubfieldIdentity_6, -⟩, hl2Impl, hkp, halImpl, hptImpl, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := hValueEqZero_16 h1
  have submoduleMatrix_214 : PrimrecPrimrecRelCondition v (o.pr x) 𝔱 δ' := matrixSmulApply_4 hS2.mulEqPow_2
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := submoduleMatrix_214.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (secInProof_4 T m v.V p hgd x).1 hptImpl
  obtain ⟨s, Φ, hbasisInr, -⟩ := hb δ x I τ submoduleMatrix_214 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, hbasisInr⟩, ?_⟩⟩
  · intro M' A hM' hMInProof_4 hlev
    obtain ⟨A', hA', basisInProof_18, -⟩ := hl2Impl M' 0 hM'
    refine matInProof_17 T m v.V p hgd A A' basisInProof_18 (he M' 0 A' hM' hA') (fun g hg => ?_) hMInProof_4
    obtain ⟨γ, hγ, hCardLeG_3⟩ := (hA' g).1 hg
    exact hlev g γ (subMembershipBound_5 3 M' hγ.1) hCardLeG_3
  · intro d g hd hLinearMapEqInfEqRight
    exact (hkp halImpl d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g hLinearMapEqInfEqRight g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := halImpl d _ _ hdk ((hSubfieldIdentity_6 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (hSubfieldIdentity_6 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl hptImpl⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, eqvInProof_36 hq⟩
    rw [pow_succ]
    exact mulPosDenEqOneIff hj hr.pos
end PureShimura.HeckeFrobenius
namespace PureShimura.HeckeFrobenius.CastNeZeroValInjectiveTheory
open PureShimura.distLeAdd.T
theorem logPos_19 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (starIdentity_2 : PureShimuraBounds.M.ValuationSubringTranscendental ℱ) (nm : PureShimuraBounds.M.isLeftIsRight ℱ S) (tyInProof_2 : PureShimuraBounds.M.CoprimeLamCondition ℱ S) : PureShimuraBounds.M.NumberFieldPrimeCondition (PureShimuraBounds.casesZero ℱ) S := by
  classical
  intro D R s₀ selImpl
  have := equivFinInProof.subMemSubmodule s₀.1
  obtain ⟨𝔱, b⟩ := (starIdentity_2 D R s₀).2 selImpl
  have h := fun p (hp : Nat.Prime p) n => (tyInProof_2 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have inlInr_2 := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := equivFinInProof.cardEqAlgebraMap (ℱ (ℱ R)) le_rfl
  have := equivFinInProof.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have l2Impl := (nm D _ R rfl s₀ 3 PureShimuraBounds.M.subringInProof_30).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h inlInr_2 l1
  generalize S.C D = C at h l2Impl ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨hValuePos_3, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have cbImpl : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, tendstoGtAtTop, normLeC, powIdentity_6⟩ := idealEqLog k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [cbImpl]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [cbImpl, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp hValuePos_3) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos inlInr_2 tendstoGtAtTop, ?_, fun N q O σ u N' q' nd al lt valuationLtOne_6 _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 inlInr_2.ne') (Nat.cast_ne_zero.2 tendstoGtAtTop.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 tendstoGtAtTop) normLeC).trans_eq ?_)).trans (logHeightBound _ _ _ hValuePos_3)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have minpolyIdentity := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => prodIdentity_4 O F _ (fun i => (hs i).2.1)
    (by rw [← cbImpl]; exact powIdentity_6 O (valuationEqOne_31 O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (minpolyIdentity.ne y hi.1)
  obtain ⟨T, t, tendstoGtAtTop_2⟩ := minpolyIdentity.aevalIdentity_3 y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => valuationLtOne_6 x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (isIntegralGtPow O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 tendstoGtAtTop_2 j m))⟩ mk).1
end PureShimura.HeckeFrobenius.CastNeZeroValInjectiveTheory
