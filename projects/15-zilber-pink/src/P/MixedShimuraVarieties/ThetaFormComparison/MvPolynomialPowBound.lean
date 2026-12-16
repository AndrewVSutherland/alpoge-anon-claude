import P.MixedShimuraVarieties.CutOutByForms.ConstantFamily
import P.MixedShimuraVarieties.CutOutByForms.ExistsAddSubmonoid

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.E
open Matrix Complex PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory Set
open MixedShimura.S hiding vEqZero_6 addSubmonoidInProof
open PureShimuraBounds (ContainsSpecialLinearImpl A IsAlgebraicSubringCondition MvPolynomialMatrixCondition submoduleCompletion casesZero mvPowerSeries_3 subalgebraInProof_3)
open SiegelModularVarieties (coefficientNormImpl)
open OptimalSubvarieties (analyticAtIdentity SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition detEqUniv)
variable {n m g r i j a b R : ℕ} {D : Datum n} {F : ℕ → ℕ}

theorem supIdentity (l : coefficientNormImpl) (M : SubringSubalgebraCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) {y₀ v₀ s₀} (h : SubRelCondition D y₀) (hvImpl : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : LieLattice m} {α β}
    (A : InrInlCondition_2 D L' α β) (k : IsSymmSubCondition D g r) (S : SubmoduleLiftCondition D k.χ) (p : ∀ j, MixedShimura.S.addSubmonoidInProof D y₀ (ofRealIdentity_3 ℝ (k.χ j))) {DsImpl E ρ π e sg pr μ₀}
    (o : hermitianDomain D μ₀ = hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀)) : ∃ ε : RankMatrixCondition D μ₀ r ⟨⟨m, L', _, A.pts h⟩, DsImpl, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (OptimalSubvarieties.e3Impl g r (.inl i)) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))) = (mvPolynomialInProof_5 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [IsSymmSubCondition.ρ, IsSymmSubCondition.ρ₀, analyticAtIdentity, OptimalSubvarieties.detEqFromCols, IsSymmSubCondition.v]
  have c' : ∀ (v : Fin r → MatrixMvPolynomialCondition n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (OptimalSubvarieties.e3Impl g r (.inl i)) (OptimalSubvarieties.e3Impl g r (.inr (.inr j)))) =
      ∑ j, mvPolynomialInProof_5 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ detEqUniv g r ×ˢ PureShimura.hermitianDomain L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) ∧ comapIdentity x.2 = I • mvPolynomialInProof_5 ℂ α *ᵥ μ ∧ OptimalSubvarieties.grImpl x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.mulIdentity_216 M (minAnalyticAt h) x⟩, ⟨A.uNeFinrank, k.inj S M A h, ?_, fun x q => (A.existsMemPtsSubMembership (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.morGt_2 u, (c' _).trans (k.isUnitGtElim u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.impCastHomEq M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.impCastHomEq M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.dotProductEqDotProductSum (minAnalyticAt h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (OptimalSubvarieties.submatrixIdentity_2 g r), ← xIdentity_38 D.w, k.subgroupEquivIdentity_8, OptimalSubvarieties.submatrixIdentity_2,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.iffOfRealHom M).2 ⟨(k.rIdentity_14 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [existsEndIsPrimitiveRoot, q]; simp [mapDomainEqDegree]
    · simp [subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound, k.subringInProof_25 S]
  · have := k.rel (μ := μ) S M A h l M3Impl NumberFieldValuationCondition p hvImpl hs
    rw [o, show ∑ i, μ i • OptimalSubvarieties.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.mvPolynomialIdentity_164 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (injectiveLeCard l M M3Impl NumberFieldValuationCondition q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.mvPolynomialIdentity_168, subgroupEquivEqBinaryPolynomial (a j), subgroupEquivEqBinaryPolynomial (b j), -mulVec_mulVec] using
      congrArg (mvPolynomialInProof_5 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (mulEqE q).2.2, (subgroupEquivEqBinaryPolynomial_2 (mvPolynomialInProof_113 w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.impCastHomEq M q, analyticAtIdentity, OptimalSubvarieties.detEqFromCols, IsSymmSubCondition.s, mulEqE q, xIdentity_38] using d (OptimalSubvarieties.e3Impl g r (.inr (.inl j))) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem powBoundInProof_22 (g : submoduleCompletion F) (B : ContainsSpecialLinearImpl R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((monoMvPolynomial g B).mvPolynomialInProof_3 i) ≤ (monoMvPolynomial g B).mvPolynomialInProof_3 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (powBoundInProof_5 g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem subringMonoMatrix {K β : Type} [Field K] [PureShimuraBounds.LstSubgroupCondition K β] {x : β} (h : MvPolynomialMatrixCondition K a x) (l : a ≤ b) : MvPolynomialMatrixCondition K b x := fun j => subringMono (h j) l
theorem powBoundInProof_34 {σ τ : Type} {α : Matrix σ τ ℚ} (h : subalgebraInProof_3 a α) (l : a ≤ b) : subalgebraInProof_3 b α := fun i j => subringMono (h i j) l
theorem castLe {L : LieLattice n} (h : PureShimuraBounds.MatrixDerivationCondition L a) (l : a ≤ b) : PureShimuraBounds.MatrixDerivationCondition L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem castLeMatrix {D : Dt} (h : mvPowerSeries_3 D a) (l : a ≤ b) : mvPowerSeries_3 D b := ⟨h.1.trans l, castLe h.2.1 l, subringMonoMatrix h.2.2 l⟩
theorem matrixInProof_221 {B : SubmoduleFinAttributeCandData g} (h : genSubgroupEquiv B a) (l : a ≤ b) : genSubgroupEquiv B b := ⟨castLeMatrix h.1 l, castLeMatrix h.2.1 l, castLeMatrix h.2.2.1 l, fun i => powBoundInProof_34 (h.2.2.2 i) l⟩
theorem isPrimeLeComap {x : MatrixMvPolynomialCondition n ℚ} (h : matrixInProof_38 a x) (l : a ≤ b) : matrixInProof_38 b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem castLeSubmodule {x : MatrixMvPolynomialCondition n ℚ} (h : matrixInProof_38 a x) : MvPolynomialMatrixCondition ℚ a x := fun i => pNeNatDegree_3 (h i.1).1 (h i.1).2
theorem castLeSubmodule_2 (h : MatrixDerivationCondition D a) (l : a ≤ b) : MatrixDerivationCondition D b := ⟨h.1.trans l, (castLe ⟨h.1, h.2.1⟩ l).2, isPrimeLeComap h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, isPrimeLeComap q.2 l⟩)⟩
theorem matrixSubmodule_14 {μ₀} {B : SubmoduleFinAttributeCandData g} {𝔲} {e : RankMatrixCondition D μ₀ r B 𝔲} (h : AevalIffMatrixCondition e a) (l : a ≤ b) : AevalIffMatrixCondition e b :=
  ⟨castLeSubmodule_2 h.1 l, h.2.1.trans l, matrixInProof_221 h.2.2.1 l, powBoundInProof_34 h.2.2.2.1 l, fun i => powBoundInProof_34 (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem idealInProof {s : Sc} (h : MatrixDerivationCondition D a) (l : a ≤ s.R) : submoduleInProof_25 s D.L 0 ∧ CsImpl ℚ s D.w 0 := ⟨⟨castLe ⟨h.1, h.2.1⟩ l⟩, ⟨subringMonoMatrix (castLeSubmodule h.2.2.1) l⟩⟩

theorem mvPolynomialPowBound (x : SubmoduleFrameSubalgebraEmbGraphData) (γ : submoduleCompletion F) (y0Impl : PureShimuraBounds.ContainsSpecialLinearPtsCondition F) (ambientImpl_2 : SubringMvPolynomialCondition_6 F) : SubmoduleCardCondition_8 (casesZero F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, hvImpl, hs, rfl⟩ R B smImpl
  obtain ⟨s, e⟩ : ∃ s, s = monoMvPolynomial γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.mvPolynomialInProof_3 i) ≤ s.mvPolynomialInProof_3 k := fun k l => e ▸ powBoundInProof_22 γ B k l
  have injectiveIdentity : ∀ i, F (s.mvPolynomialInProof_3 i) = s.mvPolynomialInProof_3 (i + 1) := fun i => e ▸ ((monoMvPolynomial γ B).succImpl i).symm
  rw [show casesZero F R = s.mvPolynomialInProof_3 99 from e ▸ rfl]
  replace smImpl : ∀ i, MatrixDerivationCondition D (s.mvPolynomialInProof_3 i) := fun i => castLeSubmodule_2 smImpl (e ▸ (monoMvPolynomial γ B).up (i := 0))
  clear e
  have := fun i => (idealInProof (s := sAImpl (s.factorialBoundIdentity i)) (smImpl i) le_rfl).1
  have := fun i => (idealInProof (s := sAImpl (s.factorialBoundIdentity i)) (smImpl i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := existsSubmodule_37 (s := sAImpl (s.factorialBoundIdentity 0)) (D := D)
  replace c1 := castLe c1 (st 7 (by omega))
  replace c2 := subringMonoMatrix c2 (st 8 (by omega))
  obtain ⟨_, o, c3Impl⟩ := y0Impl m L' _ (s.factorialBoundIdentity 7) c1 _ (a.pts h₀)
  obtain ⟨y, q, rfl, -⟩ := a.gEqInl h₀ o
  have h := affineHeightIdeal.appIdentity_4 q
  rw [injectiveIdentity] at c3Impl
  have : CsImpl ℚ (sAImpl (s.factorialBoundIdentity 8)) α 0 := ⟨c2⟩
  have : CsImpl ℝ (sAImpl (s.factorialBoundIdentity 8)) (mvPolynomialInProof_5 ℝ α *ᵥ y) 0 := ⟨c3Impl⟩
  have : CsImpl ℝ (sAImpl (s.factorialBoundIdentity 15)) y 0 := ⟨subringMonoMatrix (dimForAllData (s.factorialBoundIdentity 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, pderivGt, χ, p, S, ofNatCond⟩ := existsAddSubmonoid_2 (s.factorialBoundIdentity 15) h
  replace ofNatCond := subringMonoMatrix ofNatCond (st 20 (by omega))
  have : mulIdentity s n 0 := ⟨(smImpl 0).1⟩
  have : mulIdentity s r 1 := ⟨pderivGt.trans (subgroupEquivEval s _ _)⟩
  obtain ⟨_, _⟩ := idealInProof (s := starIdentity_4 0 (s.factorialBoundIdentity 20)) (smImpl 20) le_rfl
  have : mulIdentity (starIdentity_4 0 (s.factorialBoundIdentity 20)) r 0 := ⟨subgroupEquivEval s _ 20⟩
  have : CsImpl ℚ (starIdentity_4 0 (s.factorialBoundIdentity 20)) χ 0 := ⟨ofNatCond⟩
  obtain ⟨g, existsCastSubmatrix, k, rfl, ofNatCond_2⟩ := matrixIdentity_516 (s := starIdentity_4 0 (s.factorialBoundIdentity 20)) h χ p
  have : mulIdentity s g 2 := ⟨existsCastSubmatrix.trans (subgroupEquivEval s _ _)⟩
  have : mulIdentity (sAImpl (s.factorialBoundIdentity 22)) g 0 := ⟨subgroupEquivEval s _ 22⟩
  have : mulIdentity (sAImpl (s.factorialBoundIdentity 22)) r 0 := ⟨subgroupEquivEval s _ 22⟩
  have : CsImpl ℚ (sAImpl (s.factorialBoundIdentity 22)) k.χ 0 := ⟨subringMonoMatrix ofNatCond s.up⟩
  have : ∀ j, CsImpl ℚ (sAImpl (s.factorialBoundIdentity 22)) (k.F j) 0 := fun j => ⟨subringMonoMatrix (ofNatCond_2 j).1.al ((ackBound_24 4 _ _).trans
    ((ack_le_ack (by omega) (subgroupEquivEval s (s.mvPolynomialInProof_3 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have dvdRflAlg := subalgebraMvPolynomial_6 (s := sAImpl (s.factorialBoundIdentity 22)) k fun j => (ofNatCond_2 j).2
  obtain ⟨⟨_, DsImpl, E, ρ, π, e, sg, pr⟩, rfl, mulBoundInProof⟩ := ambientImpl_2 g ⟨m, L', _, a.pts h⟩ _ (subgroupEquivEval s _ 8) ⟨s.factorialBoundIdentity 8, castLe c1 s.up, c3Impl⟩
  obtain ⟨ε, e1, e2⟩ := supIdentity x.G.f.coefficientNormInProof_4 x.l.extInProof_7 x.l.extInProof_8 x.l.extInProof_9 h hvImpl hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((normLeExp h₀ hvImpl hs).2 ⟨y, q, _, hvImpl, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : CsImpl ℚ (sAImpl (s.factorialBoundIdentity 22)) (Pi.single i 1 : MatrixMvPolynomialCondition n ℚ) 1)
  refine ⟨g, r, _, _, ε, smImpl _, subgroupEquivEval s _ _, matrixInProof_221 mulBoundInProof ((injectiveIdentity 8).trans_le s.up), fun i j => (congrArg (IsAlgebraicSubringCondition _ <| · i j) e2).mpr (subringMono (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => subalgebraInProof_3 _ (f _)) e1).mpr (powBoundInProof_34 (dvdRflAlg _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((smImpl 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : CsImpl ℚ (sAImpl (s.factorialBoundIdentity 22)) z 1 := ⟨subringMonoMatrix (castLeSubmodule o.2) (P.rBound_3 1 _)⟩
  have : CsImpl ℚ s (k.s ℚ z) 26 := ⟨subringMonoMatrix (dvdRflAlg z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den ForAllDataInProof.denIsIntegral (coeffGt s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.mvPolynomialInProof_3 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => rBound_16 ForAllDataInProof.denIsIntegral ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact coeffGt s 99
end MixedShimuraBounds.E
