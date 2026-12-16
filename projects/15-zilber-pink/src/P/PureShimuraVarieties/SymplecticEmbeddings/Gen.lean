import P.IntegralShimuraModels.AutomorphicGradedModel.MkIffTransposeSingle

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subgroupInProof_3
open Matrix Complex PureShimura.L PureShimura.SymplecticEmbeddings W Ab PadicInt IntermediateField
open PadicPlaces.M hiding algebraMapIdentity_2 mapMatrixIdentity
open PadicPlaces (valuationSubringArithmeticAction intermediateFieldMatrix evalEqFderivGt)
open E (snocLast)

theorem gen (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : SiegelModularVarieties.FromBlocksUCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (addBound_3 : F.LieSubmoduleCondition)
    (dimInProof_2 : F.LieValuationPrimesCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (hk : AdelicGaloisAction.YPairCondition) (psImpl : AdelicGaloisAction.submoduleInProof_10) (sk : AdelicGaloisAction.SubringSpanBoundCondition) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (S : EvenAevalIdentityValuationData) : SubgroupZModDerivationCondition S := by
  intro _ _ fx logLeNatAbs pl injectiveIdentity re sp _ s0 ht rk avImpl differentiableOnIdentity D y k l hl P i U 𝔢 d
  have pairIdentity : ∀ c : ℂ, (∀ σ : valuationSubringArithmeticAction, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (injectiveIdentity D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, avImpl⟩ := avImpl D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, avImpl⟩ := avImpl y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (addBound_3 D U y d.2.1.1).1.choose_spec
  refine linearIndependentIdentity fx pairIdentity d m (kl _ _ d).1 (kl _ _ d).2.1 h (differentiableOnIdentity D y k l P i).2.1 (differentiableOnIdentity D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (comapIdentityIdentity_27 P.j x).symm (bMemV P logLeNatAbs (rk D y k 𝔢 i d.1 l x p))) (ht0Impl P logLeNatAbs pl fin ht i)
    (fun N B n1 n2Impl toNNRealSubmodule powBoundInProof_3 addLePow => ?_) _ rfl
  have mk : ∀ σ ∈ matrixInProof_61 k₁, ∃ (a : FlipCondition D.n ℤ_[l]), ∃ u v, intermediateFieldMatrix (S.C D) σ y y a ∧ (S.C D).SrcTgtCoreConditionToRData σ y y u ∧ SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧
      SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ InsertUnionCondition U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := existsNeIffModel (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := avImpl σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have powMemAddSubmonoid : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, hToNNRealIdentity, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := matrixIdentity_804 P s (C := S.C D') hk psImpl sk (p _ powMemAddSubmonoid) v1 v2 (evalEqZero_16 v1).choose_spec
      exact (map_div₀ σ _ _).trans (AdelicGaloisAction.CountGeneralPositionCondition.mulDivMulLeftMulNeZeroIffLeftEq (((S.C D').ex 3 σ three_pos dvd_rfl (p _ powMemAddSubmonoid)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').subalgebraInProof k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, hToNNRealIdentity powMemAddSubmonoid, fun a b => r₃ (a, b)⟩
  obtain ⟨E, submoduleZMod, dp⟩ := deep l fin i
  obtain ⟨E', hAdjoinIdentity, hDifferentiableOnGtMul⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := finiteDimensionalMemMatrix l1 l2Impl base a1 dbImpl c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (inlGtInr (p := l) (j := 2))
  have existsCastSubmatrix : ∀ {k k' : snocLast}, k ≤ k' → matrixInProof_61 k' ≤ matrixInProof_61 k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (integrableGtNorm h.re) ⟨inferInstance, fun σ p =>
    (op σ (existsCastSubmatrix (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (valuationPrimes_2 l1 h.re) (singleLeSumMemUniv addBound_3 h ((dimInProof_2 D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := aevalEqSpan P l1 l2Impl (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := existsCastSubmatrix (le_sup_left.trans le_sup_left) p
    have p₁ := existsCastSubmatrix (le_sup_left.trans hToNNRealIdentity) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (existsCastSubmatrix (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := evalEqZero_16 (l := l) v1
    obtain ⟨e, he⟩ := subEqPow_3 ((hb 2).trans ((SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (logLeNatAbs l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨b1Impl, -, b2Impl⟩ := (logLeNatAbs l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, measureInProof_2, mu, w1Impl, w2Impl, elimMono⟩ := mk σ p₁
    obtain ⟨x, x1, -, x2Impl⟩ := matrixMemAdjoin P logLeNatAbs measureInProof_2 (existsCastSubmatrix le p₁) (dp σ (existsCastSubmatrix (le_sup_left.trans le_sup_right) p) a measureInProof_2)
    obtain ⟨a', ma', mapDomainEqDegree⟩ := matrixIdentity_804 P s (C := S.C D') hk psImpl sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', y1Impl, -, y2⟩ := matrixMemAdjoin P logLeNatAbs ma' p₃ (hDifferentiableOnGtMul σ (existsCastSubmatrix (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, kMembership (B := B) (s := {Λ}) P.j (fun _ e => e ▸ addLePow _ (nMembership_14 s pairIdentity v1.src n1 n2Impl toNNRealSubmodule powBoundInProof_3 ((differentiableOnIdentity D' _ k₃ l P i').1.1 y2)
      (isPrimitiveRootIdentity P y1Impl b2Impl fun z _ => ⟨toCMemIntegralBound.2 fun _ => trivial, mapDomainEqDegree z⟩)) _ x2Impl (isPrimitiveRootIdentity P x1 b2Impl fun z q => ⟨mvPolynomialIffMatrix P submoduleInProof_36 d.2.1 measureInProof_2 q,
        mulEqSubringIdentity_2 P submoduleInProof_36 d.2.1 c.factorial_ne_zero int measureInProof_2 mu (subIffIdentity l1 l2Impl ⟨v, v1, v2, hb⟩ w1Impl w2Impl) elimMono z q⟩))
      (b1Impl ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (wMembership_6 (W := B.toSubmodule.comap (matrixInProof_30 ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := wMembership_6.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← comapIdentityIdentity_17, comapIdentityEqCastHom, matrixEqCast]
    exact Set.mem_of_eq_of_mem (by simpa [SiegelModularVarieties.derivationInProof] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end PureShimura.BinaryPolynomialImpl.subgroupInProof_3
