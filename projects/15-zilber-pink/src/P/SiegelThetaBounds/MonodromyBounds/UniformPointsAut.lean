import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne
import P.SiegelModularVarieties.PureShimuraAssembly.OneLeTwoAut
import P.SiegelModularVarieties.PureShimuraAssembly.HcomapRange
import P.SiegelThetaBounds.ThetaNullValues.Hscalar

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
def uniformPointsAut {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : SubgroupModelCondition ∧ IsIntegralSubgroupCondition C ζ ∧ SubalgebraSubIffCondition C => h.1 D C ζ h.2.1 m n h.2.2
theorem existsLeRfl (uniformPoints_3 : SubringSpanBoundCondition) (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (z : IsIntegralSubgroupCondition C ζ) (m n : ℕ) : ∃ c ≤ 3, uniformPointsAut C ζ m n c := ⟨3, le_rfl, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G finsuppAntidiagIffDegree logLeSubmodule ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, p3Impl⟩, e⟩ := pNeNatDegree ok
    obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := monicEqNatDegree p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast finsuppAntidiagIffDegree.le
    have toNNRealSubmodule := normStrictBound_2 (Y := Y) logLeSubmodule
    refine ((ForAllDataInProof.submoduleSubgroup_3 _ L T finsuppAntidiagIffDegree.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q q1Impl q3Impl fun k h => ?_).mono (by omega) ?_
    · rw [q4Impl k h]
      refine ((hsfImpl finsuppAntidiagIffDegree (I.u j) (p3Impl k)).mul (((HsImpl.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (q2Impl.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two toNNRealSubmodule
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := finsuppAntidiagIffDegree.basis.isAlgebraic_field
  have algebraMapInProof := logLeFinrank finsuppAntidiagIffDegree.basis
  have f3Impl := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (submoduleMatrix_5 T) := by
    rw [IntermediateField.adjoin_adjoin_left, subgroupInProof_3.K, ← Set.union_assoc]
  have contDiffAtInProof : FiniteDimensional (submoduleMatrix_5 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have addSubmonoidInProof_2 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.rankLeAdjoin (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.mapDomainEqDegree (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.existsAutFieldRange aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using existsUniformPointsOverSpec uniformPoints_3 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (submoduleMatrix_5 T) E K, (Module.finrank_mul_finrank (submoduleMatrix_5 T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul finsuppAntidiagIffDegree.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩
end PureShimura.H.U
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds.A
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {ζ : ℂ}
theorem existsCharZeroIsAlgClosed_5 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (r : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (m : ℕ) (b1Impl : m ≤ submoduleInProof_30) (b2Impl : C.r 3 ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 3 submoduleInProof_30,
    ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : CardZModCondition C m), ModelInProof S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, q, H⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (r m submoduleInProof_30 factorialBoundIdentity b1Impl)
  refine ⟨(C.r 3 + 1) * c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun σ _ L _ _ _ S X Z T ξ ev N I h x2Impl hZImpl => ?_⟩
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self x2Impl).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ hZImpl⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 hRLeY
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, submoduleInProof_10 f D B → submoduleInProof_10 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).intermediateFieldGt (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := submoduleInProof_10.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (SiegelModularVarieties.GaloisOrbitLemmas.I.submoduleMemCard Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).intermediateFieldGt (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).intermediateFieldGt (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (SiegelModularVarieties.GaloisOrbitLemmas.I.submoduleMemCard Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)
theorem primeBound {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (modInProof : ContainsSpecialLinearCharZero_3) (hST : CharZeroIsAlgClosedCondition_4) (modInProof_5 : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (modInProof_4 : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2) (modInProof_14 : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldIsAlgebraicCondition) (cjImpl : CharZeroIsAlgClosedCondition_17) (uniformPoints_3 : SubringSpanBoundCondition)
    (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (z : IsIntegralSubgroupCondition C ζ) (m₀ m c₁ n : ℕ) (b0Impl : m₀ ≤ submoduleInProof_30) (b1Impl : m ≤ submoduleInProof_30) (b2Impl : c₁ ≤ submoduleInProof_30) (b3Impl : n ≤ submoduleInProof_30)
    (hBoundaryEqCanonicalHeights : ∃ c ≤ PureShimuraBounds.A 260 submoduleInProof_30, PureShimuraBounds.H.canonicalHeights_34 C ζ m n c) (smImpl : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.H.submoduleMvPolynomial_6 C ζ m₀ c) : ∃ c ≤ PureShimuraBounds.A 261 submoduleInProof_30,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CardZModCondition C m) x (k : snocLast) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, CardSubMembershipCondition I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    PrimeValuationCondition I ζ m₀ c₁ P x y v 𝒬 w → MatrixDerivationCondition D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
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
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd hZImpl hz sumBound hpr hk hN₀ argInProof_3 rel hQ => ?_⟩
  clear q q2Impl q3Impl q5 q6 hSubmoduleIdentity_4 b0Impl b1Impl b2Impl b3Impl
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I x _ X Z T ξ ev N U N₀ v (submoduleZMod_8 n c2 X) hd (hc2Impl.trans hZImpl) sumBound hpr hN₀ with h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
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
  obtain ⟨G, evalEqZero_5, O, hd', ok, hto, sep, pMemIdeal, hex, hB⟩ := hl m₀ l Y Λ lp lamIdentity (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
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
  have main := modInProof_14 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, filterIdentity⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, wyImpl, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp wyImpl
      have nIdentity_3 := valuationEqOne_16 O' (by simpa using (comapIffValuation_6 _ O' _).1 wp) pp fun h : p ∣ N => filterIdentity (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := existsIntermediateFieldSubmodule cjImpl hd'.mod ok hto nIdentity_3 (fun f a => rel f (a.mono argInProof_3 (pow_le_pow_right₀ one_le_two argInProof_3))) _
        (hM p hp (fun h => filterIdentity (h.mul_left _)) O' e)
      refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q F O O' ψ _ hd'.mod hT (le (constantCoeffEqAdd _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 pMemIdeal nIdentity_3 wyImpl
        fun σ h1 h2 => hAlgebraMapIdentity_18 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [mvPolynomialInProof_8] using (overInProof_2 pMemIdeal σ (MvPolynomial.X i)).1)
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have differentiableOnEqExp : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2Impl
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := sLeAdd (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) D0Impl)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := infinitePlaceLeC (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have s3Impl := logLeA (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have s4Impl : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith
theorem normIffPrimeBoundMap : PureShimuraBounds.H.CanonicalHeightsPowerSeriesCondition := by
  intro h2 modInProof hST modInProof_2 modInProof_5 modInProof_4 modInProof_14 cjImpl uniformPoints_3 aut hBoundaryEqCanonicalHeights D K ζ submoduleInProof_30 m₀ m c₁ zeroLocusGt b0Impl b1Impl b2Impl smImpl
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  choose! cn hC hcnImpl using fun n (h : n < m) => primeBound K factorialBoundIdentity modInProof hST modInProof_5 modInProof_4 modInProof_14 cjImpl uniformPoints_3 aut zeroLocusGt.mvPolynomialInProof_7 m₀ m c₁ n b0Impl b1Impl b2Impl (h.le.trans b1Impl)
    (hBoundaryEqCanonicalHeights D K ζ submoduleInProof_30 m n zeroLocusGt b1Impl (h.le.trans b1Impl)) smImpl
  obtain ⟨c1, q1Impl, hR⟩ := existsCharZeroIsAlgClosed_5 K factorialBoundIdentity modInProof_2 m b1Impl (le_self_add.trans zeroLocusGt.zeroLocusGt.2.1)
  obtain ⟨C, q, hcomapImpl, hC⟩ : ∃ C ≤ PureShimuraBounds.A 261 submoduleInProof_30, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PureShimuraBounds.ValInvImpTheory.up q1Impl, hC⟩
  obtain ⟨C', q', h2⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 266) (PureShimuraBounds.H.langSilvermanConjectureCanonical (h2 m C _ (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 b1Impl) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun I x k _ y U N P v 𝒬 w hat his hz sumBound hpr BinaryPolynomialImpl hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomialImpl with ⟨G, Q, EvalEvalCondition, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, argInProof_3, hMulEqZero_9, mod, hdivImpl⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have submonoidInProof : 0 < G.natAbs := Int.natAbs_pos.2 EvalEvalCondition
    have s1 := infinitePlaceLeC 𝒬 submonoidInProof fun p hp => by
      obtain ⟨pp, wp, wyImpl, wz⟩ := hQ.1 p hp
      generalize w p = w at wp wyImpl wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuationEqOne_16 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aevalMemAdjoin w wyImpl Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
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
  rcases hcnImpl n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨logLeSubmodule, mod, hdivImpl, hat, r2 (impGt (algebraMap k ℂ) his argInProof_3)⟩
    (up _ (hC n nm)) hz sumBound hpr (hk.trans argInProof_3) (hN.trans (Nat.pow_le_pow_right two_pos argInProof_3)) argInProof_3 r1 hQ with h | h
  · exact .inl (natDegreeScaleRoots h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 argInProof_3)) top))
end PureShimura.H.U
