import P.SiegelThetaBounds.WronskianDivisibility.ResidualByPow

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.MvPolynomialBallCondition
open Matrix Module PureShimura.Dt
open SiegelModularVarieties.F (isHomogeneousIdentity evalDistinct)
open PureShimura.L (canonicalHeights)
open PureShimura.TorCondition (xInclusion yMemSubmoduleSubmodule matrixIdentity_28)

theorem nDivisibility {n : ℕ} {N : ℤ} (A : FlipCondition n ℤ) {w : MatrixMvPolynomialCondition n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem statement_eq_proof_type (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fkImpl : F.IsCompactRelBoundCondition) {D : Dt} {U V : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} (ht : D.valuationPrimes U y)
    (hn : D.SubSubmoduleCondition V x) (s : D.submoduleSubmodule U y ⊆ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.subMembership 3, V.map (algebraMapIffMul γ).mulVecLin = U ∧ arithmeticAction γ '' D.submoduleSubmodule V x = D.submoduleSubmodule U y := by
  obtain ⟨γ, a, h⟩ := (fkImpl D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := TorCondition.algebraicIndependentEqZero canonicalHeights mulVecLinArithmeticAction (subgroupEquiv_2 a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((dimInProof_2 D U y).2 ht).2.2 _ _ b h) ((finrankIdentity_11 γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (matrixIdentity_28 (h (yMemSubmoduleSubmodule ht.1.1)).2).symm⟩

theorem addBound_2 (base : SubringBaseCondition) (alg : CharZeroFamCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fkImpl : F.IsCompactRelBoundCondition) (c2 : F.C2Impl) (k : K)
    (m0 : modelInProof_2) (tr : ClosedEvalDistinctCondition) (ofNatCond : logHeightDistinct) (dvdRflAlg : evalNeEvalEval) : TorsionValuationSubringCondition := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : CoeffConstantZeroCondition D.n}, T.SrcTgtCoreConditionToRData σ a b u → SupportMonomialCondition u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, finrankBound_4⟩ : ∃ U', D.valuationPrimes U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.minpolyIdentity U' y' = D.minpolyIdentity U y ∧
      T.GeneralPositionArithmeticAction σ u (D.submoduleSubmodule U y) (D.submoduleSubmodule U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := pNeNatDegree_2 m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := dvdRflAlg D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := dvdRflAlg D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) ⊆ evalDistinct (flip (T.CoreConditionGeneralPosition σ u 3)) (fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (wSubsetX_2 z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := statement_eq_proof_type dimInProof_2 mulVecLinArithmeticAction fkImpl ht t₂.1 (((xInclusion _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← arithmeticActionIdentity_20 (S := D.submoduleSubmodule U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, finrankBound_4⟩ := ofNatCond D T σ y y' u U₁ x₁ _ co m t₁.1 (yMemSubmoduleSubmodule ht.1.1) (fun _ => And.left)
      (addBound_3 D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (xInclusion _ _ a)
    obtain ⟨c, e', d, -, t⟩ := mulVecLinArithmeticAction D D _ U₁ x₁ ((canonicalHeights D 3).2 δ (subgroupEquiv_2 a')) t₁.1
    rw [← TorCondition.matrixEqArithmeticAction, e'] at h finrankBound_4
    exact ⟨_, ((dimInProof_2 D _ _).2 (t t₁)).1 y' h, (finrankIdentity_11 δ U₁).trans (r₁.antisymm (e₀ ▸ (finrankIdentity_11 γ U₂).trans_le r₂)),
      ((dimInProof_3 D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), matrixIdentity_28 h.2 ▸ finrankBound_4⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := dvdRflAlg D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := statement_eq_proof_type dimInProof_2 mulVecLinArithmeticAction fkImpl ht t.1 (fun p a => let ⟨q, b, r⟩ := finrankBound_4 3 three_pos p a
      s ⟨q, xInclusion _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := finrankBound_4 N p _ (e.subset ⟨x'', yMemSubmoduleSubmodule t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, b1Impl, b2Impl⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [TorCondition.castInProof, ← s2, mulVecLin_apply, mulVec_mulVec, algebraMapIffMul, (L.idealIdentityIdentity γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, b1Impl, (TorCondition.castInProof _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (subDivisibility (expSym_2 (expSym_5 (isSymmInProof c) expSym_3) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (nDivisibility β.1 b2Impl i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := finrankBound_4 1 one_pos x a
  obtain ⟨Y, -, h⟩ := SiegelModularVarieties.colIdentityMemValuationSubring.existsCountable ((fkImpl D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.subMembership 3, arithmeticAction β⁻¹ '' D.submoduleSubmodule U' y' = Y ∧ arithmeticAction β q ∈ D.submoduleSubmodule U' y' ∧ expSym n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, expSym_2 (expSym_5 expSym_3 ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (expSym_2 (expSym_4 d c) (isSymmInProof ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := finrankBound_4 n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [TorCondition.arithmeticActionEqEval])
      exact ⟨_, ⟨⟨β⁻¹, subgroupEquiv_2 (inv_mem a'), rfl⟩, q, ⟨_, b, inlEqOne_2 β q⟩, rfl⟩, β, a', rfl, b,
        expSym_2 (isSymmInProof (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := expSym_5 (expSym_3 (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.arithmeticActionIdentity, e', arithmeticActionEqX_2 e], this⟩

end PureShimura.AdelicGaloisAction.MvPolynomialBallCondition
