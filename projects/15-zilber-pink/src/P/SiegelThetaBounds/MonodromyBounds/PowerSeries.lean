import P.SiegelThetaBounds.MonodromyBounds.ProofCondition
import P.SiegelThetaBounds.MonodromyBounds.AddPosCard
import P.SiegelThetaBounds.MonodromyBounds.UniformPointsAut

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.R.C
open Matrix Complex PureShimura PureShimura.H PureShimura.H.U SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition natDegreeNeEval_2)
open OptimalSubvarieties.ThetaGaloisOrbits (rtImpl ht submoduleInProof_3 NotInPrimeSubalgebraCondition kroneckerMapTraceEnd NumberFieldIsAlgebraicCondition_2)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {ζ : ℂ}
theorem primeBound {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (modInProof : ContainsSpecialLinearCharZero_3) (hST : CharZeroIsAlgClosedCondition_4) (modInProof_5 : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (modInProof_4 : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2) (hW : kroneckerMapTraceEnd) (modInProof_15 : NumberFieldIsAlgebraicCondition_2) (cjImpl : CharZeroIsAlgClosedCondition_17) (uniformPoints_3 : SubringSpanBoundCondition)
    (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (ofRealIdentity : SubgroupSubalgebraStabCondition_2) (aevalIff_3 : ExpSymCharZeroCondition C) (z : IsIntegralSubgroupCondition C ζ) (m₀ m c₁ n : ℕ) (b0Impl : m₀ ≤ submoduleInProof_30) (b1Impl : m ≤ submoduleInProof_30) (b2Impl : c₁ ≤ submoduleInProof_30) (b3Impl : n ≤ submoduleInProof_30)
    (hBoundaryEqCanonicalHeights : ∃ c ≤ PureShimuraBounds.A 260 submoduleInProof_30, MixedShimuraBounds.R.canonicalHeights_34 C ζ m n c) (smImpl : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.H.submoduleMvPolynomial_6 C ζ m₀ c) : ∃ c ≤ PureShimuraBounds.A 261 submoduleInProof_30,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CardZModCondition C m) x (k : snocLast) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : valuationSubringInProof), CardSubMembershipCondition I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    PrimeValuationCondition I ζ m₀ c₁ P x y 𝒬 → MatrixDerivationCondition D (x false) (X ^ c) ∨ submoduleInProof_3 k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, q2Impl, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights
  obtain ⟨c3Impl, q3Impl, hH⟩ := existsLeRfl uniformPoints_3 aut D C ζ z m n
  obtain ⟨ofNatCond_2, q5, modInProof⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (modInProof n submoduleInProof_30 factorialBoundIdentity b3Impl)
  obtain ⟨dvdRflAlg, q6, smImpl⟩ := smImpl
  obtain ⟨dvdRflMk, hSubmoduleIdentity_4, h7⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow dvdRflAlg)).pow c₁).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow dvdRflAlg)).add
    ((SiegelOptimalBounds.addSubgroupInProof_6.const m).add ((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul ((SiegelOptimalBounds.addSubgroupInProof_6.const m₀).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow dvdRflAlg))))
  obtain ⟨c, q, hc⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 261) (PureShimuraBounds.H.langSilvermanConjectureCanonical (nLePow_9 n c2 (c3Impl + 1) 3 ofNatCond_2 dvdRflMk (PureShimuraBounds.A 260 submoduleInProof_30) (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 b3Impl) q2Impl (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by omega))
    (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) (PureShimuraBounds.ValInvImpTheory.up q5) (by
      subst hSubmoduleIdentity_4
      exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd hZImpl sumBound hpr argInProof_3 rel hQ => ?_⟩
  clear q q2Impl q3Impl q5 q6 hSubmoduleIdentity_4 b0Impl b1Impl b2Impl b3Impl
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I x _ X Z T ξ ev N U N₀ v (submoduleZMod_8 n c2 X) hd (hc2Impl.trans hZImpl) sumBound hpr with h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
  · exact .inl (natDegreeScaleRoots h (by exact_mod_cast hc2Impl))
  right
  have hSubmoduleZModEqLeAddLeft : X ≤ submoduleZMod_11 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, charpolyCarrier, naturalInProof_2, lamIdentity, ⟨Λ⟩⟩ := smImpl (submoduleZMod_11 n c2 X) mulIdentity (logLeSubmodule.trans hSubmoduleZModEqLeAddLeft) mulIdentity_1575
    (hMulIdentityEqSqrt.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (logLeSubmodule.trans hSubmoduleZModEqLeAddLeft)
  replace hc := fun N => hc X logLeSubmodule _ N le_rfl
  beta_reduce at h7
  generalize submoduleZMod_11 n c2 X ^ dvdRflAlg = Y at naturalInProof_2 Λ h7
  generalize submoduleZMod_11 n c2 X ^ dvdRflMk = b at h7 hc
  obtain ⟨w, hw, G, evalEqZero_5, O, hd', ok, hto, sep, pMemIdeal, hex, hB⟩ := hl m₀ l Y Λ lp lamIdentity (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (submoduleSpanInduction_7 C ofRealIdentity (fun σ u m => aevalIff_3 σ _ u U N₀ v m sumBound hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ submoduleZMod_11 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z evalEqZero_5 N m₀ l Y Λ G hd'.mod logLeSubmodule ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have inlInr_2 : 0 < Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Module.finrank_pos
  have submoduleInProof_24 : 0 < (X + b) ^ (c3Impl + 1) := pow_pos (by omega) _
  have uniformPointsIffValuationSubring : X + b ≤ (X + b) ^ (c3Impl + 1) := Nat.le_self_pow (by omega) _
  have IsOpenConvexCondition : (X + Y) ^ c3Impl ≤ (X + b) ^ (c3Impl + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (submoduleMatrix_5 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have constantCoeffEqAdd := IntermediateField.subset_adjoin (submoduleMatrix_5 T) (E := L)
  obtain ⟨ψ, castAddEqEval, hψ, hAlgebraMapIdentity_18⟩ := modInProof L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (c3Impl + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (constantCoeffEqAdd _ ⟨.inl i, rfl⟩), (un _ Y _).1 (constantCoeffEqAdd _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (constantCoeffEqAdd _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (constantCoeffEqAdd _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (constantCoeffEqAdd _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (constantCoeffEqAdd _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono IsOpenConvexCondition (pow_le_pow_right₀ one_le_two IsOpenConvexCondition)) hJImpl hJdImpl sep pMemIdeal sat (powStrictBound_5 inlInr_2 submoduleInProof_24 hBc)
  clear hc uniformPointsIffValuationSubring IsOpenConvexCondition
  have hdegImpl : asIdealEqP T (ψ : L) ≤ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := finrankPos _ ψ
  generalize Module.finrank (submoduleMatrix_5 T) (G.K T ξ) = N₁ at hF inlInr_2 hψ hAlgebraMapIdentity_18 hdegImpl
  generalize (X + b) ^ (c3Impl + 1) = W at hF submoduleInProof_24 hψ hAlgebraMapIdentity_18
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have mulBoundInProof_3 : N₁ * W * submoduleZMod_10 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold submoduleZMod_10; ring
  rw [eD] at hψ
  change HsImpl T (ψ : L) _ (2 ^ submoduleZMod n ofNatCond_2 X W N₁) at hψ
  rw [mulBoundInProof_3] at hAlgebraMapIdentity_18
  unfold submoduleZMod_2 at hF
  have D0Impl : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hAlgebraMapIdentity_18 D0Impl
  generalize submoduleZMod n ofNatCond_2 X W N₁ = E at hF hψ
  have x0 : val evalEqZero_5 (ψ : L) ≠ 0 := fun e => castAddEqEval (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ evalEqZero_5 ψ D E N₁ Z hd'.mod.indep hψ hdegImpl (by omega) (by omega) e))
  have B1Impl : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := modInProof_4 m _ L _ X Z T ξ evalEqZero_5 N ψ D _ hd'.mod B1Impl hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hMulEqMulPos : 0 < X * D := Nat.mul_pos (by omega) D0Impl
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 hW ((hW k).2.1 _ p0) (modInProof_15 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) (Nat.mul_pos hMulEqMulPos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro valuationSubringRatFunc_4 hp q hn
    obtain ⟨wyImpl, wz⟩ := hQ.1 valuationSubringRatFunc_4 q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = valuationSubringRatFunc_4.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← comapIffValuation_6, e, comapIffValuation_6, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have hComapIdentity_2 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ wyImpl i)
    have nIdentity_3 := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := existsIntermediateFieldSubmodule cjImpl hd'.mod ok hto nIdentity_3 (fun f a => rel f (a.mono argInProof_3 (pow_le_pow_right₀ one_le_two argInProof_3))) _
      (hM valuationSubringRatFunc_4 O' q hp (u valuationSubringRatFunc_4 rfl M (Dvd.intro_left _ rfl)) e)
    refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q F O O' ψ _ hd'.mod hT (le (constantCoeffEqAdd _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 pMemIdeal nIdentity_3 hComapIdentity_2
      fun σ h1 h2 => hAlgebraMapIdentity_18 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [mvPolynomialInProof_8] using (overInProof_2 pMemIdeal σ (MvPolynomial.X i)).1
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have differentiableOnEqExp : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2Impl
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 hMulEqMulPos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := sLeAdd (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have s3Impl := logLeA (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have s4Impl : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem normIffPrimeBoundMap (h2 : ContainsSpecialLinearCharZero_4) (modInProof : ContainsSpecialLinearCharZero_3) (hST : CharZeroIsAlgClosedCondition_4) (modInProof_2 : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (modInProof_5 : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (modInProof_4 : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2) (cjImpl : CharZeroIsAlgClosedCondition_17) (uniformPoints_3 : SubringSpanBoundCondition)
    (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (addBound_3 : F.LieSubmoduleCondition) (hW : kroneckerMapTraceEnd) (modInProof_15 : NumberFieldIsAlgebraicCondition_2) (ofRealIdentity : SubgroupSubalgebraStabCondition_2) (hBoundaryEqCanonicalHeights : MixedShimuraBounds.R.SubringContainsSpecialLinear_5) : MixedShimuraBounds.R.SubringContainsSpecialLinear_9 := by
  intro D K ζ submoduleInProof_30 m₀ m c₁ zeroLocusGt aevalIff_3 b0Impl b1Impl b2Impl smImpl
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  choose! cn hC hcnImpl using fun n (h : n < m) => primeBound K factorialBoundIdentity modInProof hST modInProof_5 modInProof_4 hW modInProof_15 cjImpl uniformPoints_3 aut ofRealIdentity aevalIff_3 zeroLocusGt.mvPolynomialInProof_7 m₀ m c₁ n b0Impl b1Impl b2Impl (h.le.trans b1Impl)
    (hBoundaryEqCanonicalHeights D K ζ submoduleInProof_30 m n zeroLocusGt b1Impl (h.le.trans b1Impl)) smImpl
  obtain ⟨c1, q1Impl, hR⟩ := existsCharZeroIsAlgClosed_5 K factorialBoundIdentity modInProof_2 m b1Impl (le_self_add.trans zeroLocusGt.zeroLocusGt.2.1)
  obtain ⟨C, q, hcomapImpl, hC⟩ : ∃ C ≤ PureShimuraBounds.A 261 submoduleInProof_30, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PureShimuraBounds.ValInvImpTheory.up q1Impl, hC⟩
  obtain ⟨C', q', h2⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 266) (PureShimuraBounds.H.langSilvermanConjectureCanonical (h2 m C _ (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 b1Impl) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun I x k _ y P 𝒬 hat his hz BinaryPolynomialImpl hQ => ?_⟩
  obtain ⟨U, N, v, sumBound, hpr⟩ := existsAddBoundPiEqSumUniv addBound_3 (hat.2 false).1
  have h0 := valueNonneg_2 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomialImpl with ⟨G, Q, EvalEvalCondition, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, argInProof_3, hMulEqZero_9, mod, hdivImpl⟩
  · right
    have submonoidInProof : 0 < G.natAbs := Int.natAbs_pos.2 EvalEvalCondition
    refine prodLeProdPowLePowLeftLe ((hW k).2.1 _ submonoidInProof) (fun O q => ?_) ?_
    · obtain ⟨wyImpl, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O wyImpl Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
    have s2 := logLeA (a := P ^ C') submonoidInProof (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have s3Impl : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have logLeSubmodule : 2 ≤ X := BinaryPolynomialImpl.trans argInProof_3
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left hMulEqZero_9 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod logLeSubmodule (up _ hcomapImpl)
  rcases hcnImpl n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨logLeSubmodule, mod, hdivImpl, hat, r2 (impGt (algebraMap k ℂ) his argInProof_3)⟩
    (up _ (hC n nm)) sumBound hpr argInProof_3 r1 hQ with h | h
  · exact .inl (natDegreeScaleRoots h top)
  · exact .inr (prodLeProdPowLePowLeftLe h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 argInProof_3)) top))
theorem powerSeries_8 (hW : kroneckerMapTraceEnd) (cls : MixedShimuraBounds.R.SubringContainsSpecialLinear_9) (s1 : MixedShimuraBounds.R.ProofCondition true) (s2 : MixedShimuraBounds.R.ProofCondition false) : MixedShimuraBounds.R.ProofCondition_4 := by
  intro S D ζ submoduleInProof_30 m₀ zeroLocusGt aevalIff_3 b0Impl smImpl
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  choose m c idealSpan_2 qc sp using fun t => (show MixedShimuraBounds.R.ProofCondition t by cases t; exacts [s2, s1]) D _ ζ zeroLocusGt.mvPolynomialInProof_7 m₀ submoduleInProof_30 zeroLocusGt.zeroLocusGt b0Impl
  choose e ofRealIdentity_5 he using fun t => PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (zeroLocusGt.up (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl)) aevalIff_3 (PureShimuraBounds.ValInvImpTheory.powIdentity_2 b0Impl) (idealSpan_2 t) (qc t) (PureShimuraBounds.ValInvImpTheory.analyticAtInProof smImpl))
  choose d fderivGt hd using fun t => SiegelOptimalBounds.addSubgroupInProof_6.ex <| ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t)).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).add
    (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t)).pow 2).mul ((((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t)).pow 3).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).pow (e t)))
  replace fderivGt : ∀ t, d t ≤ PureShimuraBounds.A 340 submoduleInProof_30 := fun t => by
    rw [fderivGt]
    have := qc t
    have := ofRealIdentity_5 t
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := fderivGt true
    have := fderivGt false
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun evalEqOne => ?_⟩
  have hValuePos_3 := valueNonneg_2 ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have BinaryPolynomialImpl : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, submoduleInProof_3 k (fun O => (notInPrime (S.C D) y O ↔ ¬ t) ∧ (t → NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y')) O ∧
      y' ∉ fixedFieldMemIcc (D.subMembership 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, f3Impl⟩ := sp t y y' k ξ P pt hy' BinaryPolynomialImpl
    have hd := hd t P BinaryPolynomialImpl
    have IsNoetherianRingIsAlgebraicCondition : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 f3Impl
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 f3Impl hd IsNoetherianRingIsAlgebraicCondition
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos IsNoetherianRingIsAlgebraicCondition 3)
    have primrecGtUnpair : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have valuationSubringInProof_4 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 IsNoetherianRingIsAlgebraicCondition
    have MatrixIntermediateFieldCondition_4 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ valuationSubringInProof_4
    have finsuppStrictBound : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 valuationSubringInProof ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := f3Impl q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 b3Impl (prodLeProdPowLePowLeftLe ((he t I x k' η _ q b1Impl (pointSubmoduleLePow _ primrecGtUnpair).1 b2Impl (BinaryPolynomialImpl.trans u1)
          (pointSubmoduleLePow _ primrecGtUnpair).2).resolve_left fun h => evalEqOne (natDegreeScaleRoots h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right MatrixIntermediateFieldCondition_4 finsuppStrictBound]) fun _ _ h => h
    refine prodLeProdPowLePowLeftLe (submoduleInProof_114 hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have e3Impl : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ notInPrime (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end MixedShimura.R.C
