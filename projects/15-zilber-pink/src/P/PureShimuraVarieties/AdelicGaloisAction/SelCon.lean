import P.PureShimuraVarieties.ShimuraDatumOperations.ApprOrd

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.A
open Matrix Complex PadicInt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)

theorem selCon (ballLtDim : PrimeMvPolynomialCondition_5) (tor : H.TorsionPointsIsOfFinAddOrder) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (good : SpecialPointFrobenius.SubMembershipValuationCondition) (detMatrixInlCondition : PrimeMvPolynomialCondition_10) (adjoinEqIntermediateField : MatrixRangeCondition) (matrixEqExp : PtsCardCarrierCondition) (S : EvenAevalIdentityValuationData)
    (cyc : G.TopFiniteDimensionalCondition S) (cycInProof : PadicFrobenius.TopSubgroupCondition S) (con : UniformBoundsGeneralPosition S) : IsAlgClosedCharZeroCondition_7 S := fun D selImpl y k hinImpl r tendstoGtAtTop => by
  obtain ⟨g, c, ζ, z, cycInProof⟩ := cycInProof D selImpl
  obtain ⟨c', ζ', z', con⟩ := con D selImpl
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D selImpl g.𝔱 _ ⟨g.factorialBound.1, fun b => (g.factorialBound.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.mulVecDotProductEq, neg_eq_zero])⟩
  have le : D.subDep D.y₀ ≤ g.𝔱 := sInf_le g.factorialBound.1.2
  have cm : D.FiniteDimensionalStarCondition D.y₀ := ⟨g.factorialBound.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.factorialBound.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, submoduleZMod_8, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, hXIdentity_3, hTopDualNumber⟩ : ∃ K : Top.dualNumber, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@hXIdentity_3 _) (@hXIdentity_3 _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, inlInr_2, valuationLtOne⟩ := (good D (S.C D)).1 k y hinImpl
  haveI := hinImpl.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := charPIsLocalRing_2 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have factorialBound : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have idealMvPolynomial : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have l2Impl : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have expLeNorm : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := cycInProof p v (by omega) one.1 (fx _ (idealMvPolynomial _ (.inl rfl)))
  obtain ⟨u, matrixInProof_113, cardMatrix⟩ := adjoinEqIntermediateField.1 p e.toLoc
  have finrankEqSubmodule : submoduleInProof_12 u e.w := fun x => by rw [matrixInProof_113]; exact e.valuationLePow_2 x
  have coeffIffRange : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    mulMemLinearMap ballLtDim u (by omega) (by rw [matrixInProof_113]; exact one.2 a ha)
  have toAffinePoint_10 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := coeffIffRange a ha; exact (u.hj b).1
  obtain ⟨AevalIffMatrixCondition, starIdentity_2⟩ := detMatrixInlCondition p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (matrixEqExp D (S.C D) p AevalIffMatrixCondition starIdentity_2).1 u y ⟨hinImpl.1, toAffinePoint_10 _ (l1 hinImpl.2.2.1), fun i j => toAffinePoint_10 _ (l1 (hinImpl.2.2.2 i j))⟩
  obtain ⟨realInProof_3, t₀, -⟩ := (matrixEqExp D (S.C D) p AevalIffMatrixCondition starIdentity_2).1 u _ ⟨h₀.1, toAffinePoint_10 _ (l2Impl h₀.2.2.1), fun i j => toAffinePoint_10 _ (l2Impl (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : FlipCondition D.n ℤ_[p]), ApprSubringCondition σ z → intermediateFieldMatrix (S.C D) σ D.y₀ D.y₀ a → (evalEqFderivGt a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.natDegreeNeEval_2 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (matrixInProof_113 ▸ one.mono (hTopDualNumber.trans expLeNorm)) σ h z a c m⟩
  have e₀ : realInProof_3 = (-ε) • I • comapIdentity D.y₀ := by
    obtain ⟨-, ρ, mk, residueEqZero, a⟩ := t₀
    obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := continuousLinearMapProj h₀.1
    have f := fun σ h => cyc σ h _ _ (aevalIdentity_207 σ) (mk σ h)
    have m1 := fun i j => coeffIffRange _ (expLeNorm (hK i j).1)
    have prodEqMul := fun i j => coeffIffRange _ (expLeNorm (hK i j).2)
    have w1Impl := wt starIdentity_2 u residueEqZero _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have w2Impl := wt starIdentity_2 u residueEqZero _ (-ε) prodEqMul fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p3Impl, primrecGtPair, mul_one]; module
    have submoduleExpSym := wt starIdentity_2 u residueEqZero (1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (prodEqMul i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, p3Impl, primrecGtPair, mul_one, one_mul, zpow_zero]; module
    apply L.injectiveLieAlgebra (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.matrixMapSmulEq, L.matrixMapSmulEq]
    rw [sub_mul, sub_mul, one_mul, w1Impl, w2Impl] at submoduleExpSym
    show _ = _ • I • D.ofRealIdentity_2 D.y₀
    rw [← primrecGt]; push_cast at submoduleExpSym ⊢
    linear_combination (norm := module) submoduleExpSym
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.oneLtLog.idealIdentity_2.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w AevalIffMatrixCondition Q _ y realInProof_3 θ (by omega) (by rw [matrixInProof_113]; exact one.1) (coeffIffRange _ (idealMvPolynomial _ (.inr rfl))) finrankEqSubmodule starIdentity_2 q ⟨i, ch⟩
      (evalEqZero_7 finrankEqSubmodule (by rw [matrixInProof_113]; exact valuationLtOne p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, residueEqZero, a⟩ := t
    obtain ⟨x, x1, x2Impl⟩ := PadicFrobenius.coeffEqOne k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact starIdentity_2.loc u {x} ρ Q ⟨vanishingIdealIff u x1, residueEqZero.2.1, fun σ h τ h' => residueEqZero.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, b1Impl, b2Impl⟩ := residueEqZero.2.2.2 η h; ⟨b, b1Impl, fun σ h => b2Impl σ (s h)⟩⟩
      fun σ h => v σ _ (x2Impl σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end PureShimura.PadicPlaces.A
