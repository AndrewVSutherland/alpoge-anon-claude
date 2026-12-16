import P.SpecialClosureComplexity.AuxiliaryModularForms.GEqInl
import P.SpecialClosureComplexity.AuxiliaryModularForms.KTor

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction PureShimura.SpecialClosureComplexity.R
open InvariantKernel (matrixInProof_8)
open NormedSpace (exp)
variable {S : EvenAevalIdentityValuationData} {D : Dt} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {U V W : CoeffConstantZeroCondition D.n} {e : FlipCondition D.n ℂ}
theorem gMemH (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) : SubalgebraExpSymCondition := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.idealMembership_2 canonicalHeights c2 m0 univPiFinset h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.valuationLeOne_6 h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => expSym_2 ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (expSym_4 (dvd_mul_left M 3) (q σ (matrixIff_2.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : adjoinFiniteDimensional D.n K) : ∃ M : adjoinFiniteDimensional D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : MatrixMvPolynomialCondition D.n ℂ →ₛₗ[f] MatrixMvPolynomialCondition D.n K),
    fun _ => .rfl⟩
theorem transposeSubTransposeMul (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ integralBound (aevalIdentity_2 D V), ∀ b ∈ integralBound (aevalIdentity_2 D U), colIdentity D.L a b ∈ integralBound (aevalIdentity_2 D W) :=
  integralBoundMembership fun a u b v => by
    rw [mulVecDotProductEq]
    exact neg_mem (aevalIdentityMembership_12 (fun a u => by rw [mulVecDotProductEq]; exact neg_mem (aevalIdentityMembership_12 (fun b v => uLeAevalIdentity (h a u b v)) b v)) a u)
theorem integralBoundMembership_16 {X : FlipCondition D.n ℂ} (c : X ∈ prodGt D.L ℂ) : ∀ a ∈ integralBound (aevalIdentity_2 D U), X *ᵥ a ∈ integralBound (aevalIdentity_2 D U) := vMembership_11 (fun _ w => matrixMemIntegralBound w) c
theorem cellLeExp (ty : AevalIdentitySubmoduleSubmodule) (commuteRefl : ValuationConditionLieCondition) (ex : PushLamCondition D U y) (s : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U))) (h : subalgebraValuationSubring D.L (integralBound (aevalIdentity_2 D U)) e) {M : adjoinFiniteDimensional D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ integralBound (aevalIdentity_2 D U), colIdentity D.L a b ∈ integralBound (aevalIdentity_2 D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ prodGt D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (integralBound (D.subDep y) : Set _)),
      Lie.IsUnitCondition D.L g ∧ ∀ a ∈ M, colIdentity D.L (σ ∘ (g *ᵥ (-I • comapIdentity y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨matrixInProof_6, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6⟩ := commuteRefl D _ y (aevalIdentity_71 ex.1.1) matrixInProof_6
  obtain ⟨-, ε, σ, _, ν, i, -, hAddEqAddMul, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (integralBoundIff_2.2 h) v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum v6
  replace hAddEqAddMul : ε ∈ prodGt D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (prodGt D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)) hAddEqAddMul
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := t σ
  obtain ⟨Y, hMap_4, hMap_6⟩ := (hMulEqZero_9.expIdentityLieSub D V y (submoduleSpanInduction v1) x).1 v3
  obtain ⟨G, elimMono, cg, mvPolynomialInProof_10⟩ : ∃ G, Lie.IsUnitCondition D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • comapIdentity x)) = σ ∘ (g *ᵥ (-I • comapIdentity y)) := by
    have subIdentity_4 := mul_eq_one_comm.1 (expEqOne_2 (ad D.L ℝ Y))
    rw [← matrixMapNegEq] at subIdentity_4
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, lieInProof_21 σ.toRingHom ((submonoidInProof_14 D.L).mul_mem g2 (lieInProof_21 ofRealHom
      ⟨.of_mul_eq_one _ subIdentity_4, rangeEqExp _⟩)), fun X u => mulVecDotProduct σ fun v => ?_, by
        rw [← colIdentity_2, ← mulVec_mulVec, mulVec_smul _ _ (comapIdentity x), ← comapIdentityEqOfReal, hMap_6, mulVec_mulVec y, subIdentity_4, one_mulVec]⟩
    have q : ∀ a ∈ integralBound V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => integralBoundMembership_2 τ).specIdentity_2 s
          (integralBoundMembership v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact mvPolynomialIff_2.1 (coeffIdentity_19 σ.symm.toRingHom hAddEqAddMul) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (integralBoundBound_2 (subDepLeU v1) w)).mul_right
      (expIdentity_68 (comapIdentityEqOfRealHom (L := D.L) (-Y) ▸ (q _ (comapIdentityMemIntegralBound (neg_mem hMap_4))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← colIdentity_2, ← colIdentity_2, ← colIdentity_2, ← colIdentity_2,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have integrableGt := mulVec_injective_iff_isUnit.2 elimMono.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, prodEqMul⟩ := torsionPoints gLePow.1 gLePow.2.2 σ
  generalize σ ∘ (-I • comapIdentity x) = μ at d mvPolynomialInProof_10 m1 prodEqMul
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (existsEndEigenspace (W := M.comap G.mulVecLin) (fun v => ?_) (h.specIdentity_2 s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, x2Impl, powBoundInProof_2⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ x2Impl), fun z => powBoundInProof_2 (integrableGt (z.trans (mulVec_zero G).symm))⟩
  · simp only [polynomialEqCastHom hAddEqAddMul, ← mulVec_mulVec, ← polynomialIdentity_9 hAddEqAddMul, ii]
    exact congrArg _ (prodEqMul v)
  · rw [colIdentity, polynomialEqCastHom hAddEqAddMul, ← mulVec_mulVec]
    exact integralBoundMembership_16 hAddEqAddMul _ (integralBoundMembership v2 μ (integralBoundBound_2 v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, MvPolynomialIsHomogeneousCondition.colIdentity elimMono.2, cg ε (.inr rfl), mvPolynomialInProof_10, polynomialEqCastHom hAddEqAddMul, ← mulVec_mulVec]
    exact c ε hAddEqAddMul _ (continuousLinearMapInProof _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => integrableGt (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [MvPolynomialIsHomogeneousCondition.colIdentity elimMono.2, mulVecDotProductEq, mulVec_sub, ce, subIdentity, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.arithmeticActionImpl s (n _ u) ((ce a).symm.trans (congrArg _ ((linearMapIff_2 h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (mulEqLie elimMono).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), integrableGt ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem lieSubMembership_2 (dimInProof_2 : F.LieValuationPrimesCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (commuteRefl : ValuationConditionLieCondition) (X : SpecialClosureComplexity.Ext S) (ty : AevalIdentitySubmoduleSubmodule) (logLeNatAbs : EncArrCondition)
    (mulMemToSubmodule : PrimeIntermediateFieldCondition) (residueEqZero : PrimeIntermediateFieldCondition_3 S) (ikImpl : (S.C D).subalgebraInProof k y) (ex : PushLamCondition D U y) (aevalEqZero : IntermediateFieldBaseSubmoduleSum D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, subIffIdeal ℚ_[l] x ∈ lieSub l (S.C D) k y := by
  obtain ⟨D₁, φ, varLocalHeight, coeffIffRange, H⟩ := bMemV (l := l) on primeInProof univPiFinset mulMemToSubmodule residueEqZero X logLeNatAbs ex aevalEqZero ikImpl
  obtain ⟨σ₀⟩ := ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso l
  obtain ⟨𝔏, hPullToRingHom⟩ := pull σ₀.toRingHom (prodEqZero l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : MatrixMvPolynomialCondition D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = ackBound_6 l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (ackBound_6 l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := integralBoundAevalIdentity dimInProof_2 ex.1
  have am := subDep_2 ikImpl.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, colIdentity D.L a b ∈ 𝔏 := fun a u b v => (hPullToRingHom _).2 (by
    rw [mapMatrixIdentity, algebraMapIdentity_2]; exact E7.subDepIff.1 (submoduleSpanLeLe tendstoGtAtTop_2 ((hPullToRingHom a).1 u)) _ ((hPullToRingHom b).1 v))
  have dl : D.aevalEqPolynomial (D.subDep y) ≤ D.subDep y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := transposeSubTransposeMul fun a u => submoduleIffMul.1 (subDepLeU (matrixInProof_313 ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, T2Impl⟩ := s.mulEqSubring
  refine fun x u => xMemV (B := intermediateFieldInProof_12 l) (Set.mem_of_eq_of_mem ((mapRatCastCoeffIdentityEq (ackBound_6 l) x).trans (mapRatCastCoeffIdentityEq σ₀.toRingHom x).symm) ((hPullToRingHom _).1 ?_))
  rw [← ofRealRatCastPrimeEq, ← T2Impl _ (R.qParamIff (uLeAevalIdentity u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have finiteIndexInProof_14 : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ integralBound (matrixInProof_96 D (D.subDep y) (D.subDep y) ⊓ D.cenImpl (D.cenImpl (D.subDep y))) ⊓ inlEqMvPolynomial D.L (integralBound (aevalIdentity_2 D U))).map e.mulVecLin :=
    gEqInl s h varLocalHeight coeffIffRange κ (P := fun a₁ => ∃ g ∈ subfieldOneMem l (S.C D) k y, ∃ a, submoduleInProof_23 D.L g a ∧ ad D.L ℚ_[l] a * mvPolynomialInProof_5 ℚ_[l] φ = mvPolynomialInProof_5 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, algebraMapIdentity_2, mvPolynomialIdentity_44] at r'
        have z : ∀ b ∈ integralBound (aevalIdentity_2 D U), colIdentity D.L (κ ∘ a - mvPolynomialInProof_5 ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := integralBoundBound (V := ⊥) fun b v => symplecticGroupMembership
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - mvPolynomialInProof_5 ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := coeffIffRange.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← mvPolynomialIdentity_22, ← polynomialIdentity_9 (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)), ← mvPolynomialIdentity_22,
              mulVec_mulVec (subIffIdeal ℂ c), subIdentity, Matrix.sub_mul, r', varLocalHeight.ofRealIdentity_3 ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : mvPolynomialInProof_5 ℂ φ *ᵥ (κ ∘ a₁) ∈ integralBound (aevalIdentity_2 D U) := yMemV (V := (integralBound (aevalIdentity_2 D U)).comap (mvPolynomialInProof_5 ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, mvPolynomialIdentity_22, ← ofRealRatCastPrimeEq]; exact R.qParamIff (uLeAevalIdentity (coeffIffRange.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(hPullToRingHom _).2 (hκ a ▸ ackBoundMembership_2 (lie_mem' m q)), integralBoundMembership_10 t1 X.prodEqZero.2.2.2.2.1 ikImpl.1 m q κ⟩, E7.subDepIff.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.mulEqZero fun b => (h.mulBoundInProof _ b).trans (s.mapsToIdentity _ (fun c v => by
            rw [colIdentity, mulVecDotProductEq, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [colIdentity, subIdentity, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → colIdentity D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ integralBound (aevalIdentity_2 D (D.aevalEqPolynomial (D.subDep y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := finiteIndexInProof_14 b
    obtain ⟨a', p', q'⟩ := finiteIndexInProof_14 b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, integralBoundMembership (matrixMembership_18 (submoduleSpanInduction am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.subDepIff.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ integralBound (aevalIdentity_2 D (D.aevalEqPolynomial (D.subDep y)))).map e.mulVecLin := by
    obtain ⟨x, x1, x2Impl⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => x2Impl (h.xEqZero_6 s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.arithmeticActionImpl s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.colLeSpan b (p ▸ h.le b) x x1) q
  obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ : ∃ x ∈ 𝔏 ⊓ integralBound (aevalIdentity_2 D (D.aevalEqPolynomial (D.subDep y))), e *ᵥ x = x ∧ x ≠ 0 := cellLeExp ty commuteRefl ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(hPullToRingHom _).2 (by rw [mapMatrixIdentity]; exact ackBoundSubmoduleMem (coeffIdentity_19 _ c) _ ((hPullToRingHom a).1 u.1)), integralBoundMembership_16 c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, hZImpl, q, -, H⟩ := mulIdentity_19 X.prodEqZero.2.2.2.1 ikImpl (σ.trans σ₀)
      have m := ofFnMemP (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (integralBound (D.subDep y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (hZImpl i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (integralBound (D.subDep y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => comapIdentityMemIntegralBound) (hZImpl i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, ofFnMemP (P := submonoidInProof_14 D.L) (fun i => (hZImpl i).2) fun _ a => a, fun a u => ⟨(hPullToRingHom _).2 ?_, transposeSubTransposeMul (V := D.subDep y) (W := D.aevalEqPolynomial (D.subDep y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (integralBoundBound_2 uLeAevalIdentity (integralBoundMembership_2 σ (comapBound (Set.forall_mem_image.2 (integralBoundMembership am.2.1)) m _
          (Submodule.smul_mem _ _ (comapIdentityMemIntegralBound am.2.2))))) a u.2⟩⟩
      have := submoduleSpanLeMem tendstoGtAtTop_2 H ((hPullToRingHom a).1 u.1) (submoduleMembership_78 σ₀.toRingHom (submoduleIff_3.2 (toCMemIntegralBound.1 u.2)))
      rw [q] at this
      rw [mapMatrixIdentity, algebraMapIdentity_2]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z z1Impl.1 z2Impl powMemAddSubmonoid _
  obtain ⟨a', p, q⟩ := o a
  rw [h.arithmeticActionImpl s (s.sub a u) w, ← q, mulVecLin_apply, ← h.arithmeticActionImpl s (n a' p.2) w]
  exact lb a' p.1 b v
theorem finrankLePow (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (commuteRefl : ValuationConditionLieCondition) (S : EvenAevalIdentityValuationData) :
    ExtFullConditionCondition S := fun X ty logLeNatAbs mulMemToSubmodule residueEqZero D y k U ikImpl ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (lieSub l (S.C D) k y).zero_mem
  obtain ⟨V, V', aevalEqZero, t, -, e, lt⟩ := split addBound_3 dimInProof_3 dimInProof_2 ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((lieSub l (S.C D) k y).add_mem (lieSubMembership_2 dimInProof_2 on primeInProof t1 tendstoGtAtTop_2 univPiFinset commuteRefl X ty logLeNatAbs mulMemToSubmodule residueEqZero ikImpl
    (evalLeRange ex aevalEqZero.1.1 (le_sup_left.trans e.ge)) aevalEqZero l a p) (ih V' lt (evalLeRange ex t lt.le) b q))
end PureShimura.E7
