import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.EffectiveWitnesses.LieCanonicalHeightsCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.RootsAndWeights.Submatrix
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Complex Finset Lie
open W (aevalIff_2 matrixInProof_6 IsStarProjectionCondition)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition MatrixRankEvalDistinctSpanData ContainsSpecialLinearImpl MatrixLieCondition_3)
open LT.A (valuationSubringArithmeticAction finsuppIdentity_13 endIdentityTorsionPointsEq)
variable {Φ Ψ : ℕ → ℕ} {submoduleInProof_30 : ℕ}
theorem rangeEqD (g : PureShimuraBounds.submoduleCompletion Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (PureShimuraBounds.ComplexityBounds.up g R _ _ h)
theorem bBound_20 {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem cardConditionCardNe {D : Dt} (a : IsStarProjectionCondition D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.lieInProof_3 _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem submoduleSubring_3 (g : PureShimuraBounds.submoduleCompletion Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : Dt} {E J m} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {K K' : PrimrecConstCondition ι}
    {β : Matrix ι (Fin m) ℂ} (h : PureShimuraBounds.ComplexityBounds.ValuationSubringOverCondition submoduleInProof_30 E D J ρ) (b : PureShimuraBounds.ComplexityBounds.subringInProof_5 submoduleInProof_30 β) (k : PureShimuraBounds.ComplexityBounds.subringInProof_5 submoduleInProof_30 K) (k' : PureShimuraBounds.ComplexityBounds.subringInProof_5 submoduleInProof_30 K') (i) :
    PureShimuraBounds.ComplexityBounds.ValuationSubringOverCondition (Φ^[2] submoduleInProof_30) E D J (![ρ, cjImpl ρ K K'] i) ∧ PureShimuraBounds.ComplexityBounds.subringInProof_5 (Φ^[2] submoduleInProof_30) (![β, K' * β] i) := by
  have l := PureShimuraBounds.ComplexityBounds.le1Impl g
  have u := h.mono (PureShimuraBounds.ComplexityBounds.up g submoduleInProof_30 0 2)
  exact Fin.forall_fin_two (p := fun i => PureShimuraBounds.ComplexityBounds.ValuationSubringOverCondition (Φ^[2] submoduleInProof_30) E D J (![ρ, cjImpl ρ K K'] i) ∧ PureShimuraBounds.ComplexityBounds.subringInProof_5 (Φ^[2] submoduleInProof_30) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (PureShimuraBounds.ComplexityBounds.up g submoduleInProof_30 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => PureShimuraBounds.ComplexityBounds.mulMemNonunits g (PureShimuraBounds.ComplexityBounds.factorialBoundIdentity g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (PureShimuraBounds.ComplexityBounds.mulMemNonunits g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (PureShimuraBounds.ComplexityBounds.mulMemNonunits g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem denLeNum (g : PureShimuraBounds.submoduleCompletion Φ) {D : Dt} (a : IsStarProjectionCondition D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → FlipCondition m ℚ} {q : ℚ} (s : PureShimuraBounds.mvPowerSeries_3 D submoduleInProof_30) (j : PureShimuraBounds.ComplexityBounds.submoduleInProof_32 submoduleInProof_30 J)
    (l : m ≤ submoduleInProof_30) (r : ∀ k, PureShimuraBounds.subalgebraInProof_3 submoduleInProof_30 (ϱ k)) (h : ((∑ k, J k • matrixInProof_6 (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ submoduleInProof_30)
    (v : N' ≤ submoduleInProof_30) : PureShimuraBounds.IsAlgebraicSubringCondition (Φ^[8] submoduleInProof_30) (q * N / N') := by
  have b := PureShimuraBounds.ComplexityBounds.containsSpecialLinear_2 g s.1
  have w := fun j => PureShimuraBounds.ComplexityBounds.up g submoduleInProof_30 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (TorCondition.posDefInProof x).dotProduct_mulVec_pos (cardConditionCardNe a x)
  rw [star_trivial, TorCondition.traceIdentity_2, L.matrixEqY, neg_pos] at z
  have X : PureShimuraBounds.ComplexityBounds.subringInProof_5 (Φ submoduleInProof_30) (∑ k, J k • matrixInProof_6 (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact PureShimuraBounds.ComplexityBounds.sumMemMul g s.1 (n 0) j fun k => PureShimuraBounds.ComplexityBounds.algebraMapIff_2 (Rat.castHom ℝ) (r k p q)
  have t := PureShimuraBounds.ComplexityBounds.subringMonoSubringCard g (b 5) (PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono (PureShimuraBounds.ComplexityBounds.sumMembership_12 g (b 2) (s := univ) (c 2) fun p _ => PureShimuraBounds.ComplexityBounds.mulMemNonunits g (b 1) (c 1) X X p p) (rangeEqD g submoduleInProof_30 2 5))
    (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (PureShimuraBounds.ComplexityBounds.sumMemMul g (b 4) (s := univ) (n 4) (j.mono (w 4)) (PureShimuraBounds.ComplexityBounds.submoduleInProof_157 g (b 3) (n 3) (PureShimuraBounds.ComplexityBounds.subringInProof_94 g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ submoduleInProof_30 → PureShimuraBounds.IsAlgebraicSubringCondition (Φ^[k] submoduleInProof_30) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (PureShimuraBounds.ComplexityBounds.b2Impl (b k))
  rw [div_eq_mul_inv]
  refine PureShimuraBounds.ComplexityBounds.subringMonoSubringCard (F := Φ) g (b 7) (PureShimuraBounds.ComplexityBounds.subringMonoSubringCard (F := Φ) g (b 6) (PureShimuraBounds.ComplexityBounds.memLiftsLiftsIffCoeffLifts (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem matrixLeSubmodule_2 (g : PureShimuraBounds.submoduleCompletion Φ) (pj : PureShimuraBounds.ComplexityBounds.MvPolynomialMulIdentityCondition Φ) (mv : PureShimuraBounds.ComplexityBounds.IsAlgClosedCharZeroCondition_3 Φ) (tb : MatrixSubmoduleZModCondition) {D : Dt} (a : IsStarProjectionCondition D) (b : PureShimuraBounds.ComplexityBounds.MatrixLieCondition_3 submoduleInProof_30 D) : ∃ J ∈ D.X,
    ∃ (E : dualNumber) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : IntermediateFieldMatrixSubmoduleData D.L J E A ⊤), FiniteDimensionalStarCondition E ∧ P.FullImpl ∧ PureShimuraBounds.ComplexityBounds.submoduleAddSubmonoid (Φ^[2] submoduleInProof_30) P ∧ r ≤ submoduleInProof_30 ∧
      MatrixInProof A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, subIsSymm, r2, sp⟩ := b
  obtain ⟨finrankIdentity_2, -, -, sj⟩ := pj D submoduleInProof_30 J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (PureShimuraBounds.ComplexityBounds.le1Impl g submoduleInProof_30)
  have x' := connectedComponentIn_subset _ _ x
  have rangeMeasure : D.X = hermitianDomain D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := mulMemOfReal cm
  have valuationSubringInProof_2 : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.cjImpl, ((hp σ _).2 fun _ _ => rfl).2 h, endIdentityTorsionPointsEq P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.valueNeZero_34 P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.lieInProof_3 _ _ J x').2.2.2.2.2.1 _ (rangeMeasure.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.aevalIff_3.1 subIsSymm r2 (Set.forall_mem_image.2 fun σ _ => pderivGtComapIdentity P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, valuationSubringInProof_2 σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m, hEqInProof_40, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (submatrixInProof P e) (Φ submoduleInProof_30) (PureShimuraBounds.ComplexityBounds.submoduleIff_6.2 ⟨.mono (PureShimuraBounds.ComplexityBounds.le1Impl g submoduleInProof_30) ⟨sd.1, sd.2.1⟩,
    sj L.yMemSubmodule⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (TwoNegCondition _ · _) (neg_neg _)).mp (Top.U.negMemMemOfEqOfMemGt (h _ (valuationSubringInProof_2 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, endIdentityTorsionPointsEq P k]
  refine ⟨J', rangeMeasure.ge y, E, r, _, P', cm, F', hEqInProof_40, finrankIdentity_2.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, valuationSubringInProof_2 σ k, (neg_neg _).symm⟩]
theorem submoduleSum (ge : PureShimuraBounds.ComplexityBounds.WithTopCondition Φ Ψ) (tb : MatrixSubmoduleZModCondition) (lv : CanonicalHeightsImpl) (cut : SubringContainsSpecialLinear) (subfieldMem : MatrixZModSubDepCondition) (submoduleCanonicalHeights : SubringSubsemiringDepCondition) (gen : SubfieldSubringCondition) (psiInProof_2 : PureShimuraBounds.ComplexityBounds.MvPolynomialMulIdentityCondition Φ) (mv : PureShimuraBounds.ComplexityBounds.IsAlgClosedCharZeroCondition_3 Φ)
    (colOfRealNeZero : PureShimuraBounds.ComplexityBounds.SubringContainsSpecialLinear_5 Φ) (aevalIdentity_12 : PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearSubmodule_7 Φ) (psi : PureShimuraBounds.ComplexityBounds.RangeAlgebraMapCondition Φ) (matrixContainsSpecialLinear : PureShimuraBounds.ComplexityBounds.LieColCondition Φ) (psiInProof : PureShimuraBounds.ComplexityBounds.SubmoduleMatrixCondition_4 Φ) (sub : PureShimuraBounds.ComplexityBounds.MatrixEncardCondition Φ) (aevalIdentity : PureShimuraBounds.ComplexityBounds.MatrixAnalyticOnNhdCondition Φ) : PureShimuraBounds.ComplexityBounds.PtsFullCondition Ψ := by
  intro D submoduleInProof_30 sD derivOfComplex pS
  classical
  have grImpl := ge.1
  have sumInProof := pS.toLexIdentity
  have bkImpl := PureShimuraBounds.ComplexityBounds.containsSpecialLinear_2 grImpl pS.1.1
  have ex := fun j (l : j < 99) => (rangeEqD grImpl submoduleInProof_30 j 99 l).trans (ge.valuationBound_10 submoduleInProof_30 99)
  obtain ⟨J, hJImpl, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := matrixLeSubmodule_2 grImpl psiInProof_2 mv tb sD pS
  replace rR := fun j => rR.trans (PureShimuraBounds.ComplexityBounds.up grImpl submoduleInProof_30 0 j)
  obtain ⟨sc, equivPerm, -⟩ := colOfRealNeZero r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (bkImpl 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (rangeEqD grImpl submoduleInProof_30 2 j l)
  obtain ⟨o, N₀, inlInr_2, ho⟩ := t.pr
  obtain ⟨p, hp⟩ := mulMemOfReal cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, n2Impl⟩ : ∃ n : valuationSubringArithmeticAction → ℤ, (∀ σ τ : valuationSubringArithmeticAction, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ mvPolynomialInProof_6 s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, finsuppIdentity_13 P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, endIdentityTorsionPointsEq P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.cjImpl, endIdentityTorsionPointsEq P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] submoduleInProof_30 : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (inlInr_2.trans_eq (ho 0).2.symm)
    have := n2Impl 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ hJImpl) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow (b := 1) (equivPerm q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (PureShimuraBounds.ValInvImpTheory.ad (bkImpl 3) (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (bkImpl 3) (j := 0) (rR 3) ((mul_one _).trans_le (rangeEqD grImpl submoduleInProof_30 2 3))) (PureShimuraBounds.ValInvImpTheory.coeffEqSupport (bkImpl 3) (a := 1) (by decide))).trans
      ((PureShimuraBounds.ComplexityBounds.monotoneSubmoduleCompletion grImpl _).trans (rangeEqD grImpl submoduleInProof_30 3 4))
    exact bBound_20 v w this
  obtain ⟨η, hη, ρ, m, matrixInProof_60, β, ϱ, ψ, a, z, M, submoduleInProof_2, sh, sβ, hContDiffAtIdentity_6, mulBoundInProof, sz⟩ := matrixContainsSpecialLinear D _ J E r A P ϖ s col n (PureShimuraBounds.ComplexityBounds.submoduleMono (PureShimuraBounds.ComplexityBounds.up grImpl submoduleInProof_30 0 4) pS.1)
    (sp.mono (PureShimuraBounds.ComplexityBounds.up grImpl submoduleInProof_30 2 4)) (sc 4 (by decide)) (fun p u i => (equivPerm p u i).trans (Int.ofNat_le.2 (rangeEqD grImpl submoduleInProof_30 2 4))) nb hJImpl cm F t.ws n1
  replace matrixInProof_60 := fun j (l : 4 < j) => matrixInProof_60.trans (rangeEqD grImpl submoduleInProof_30 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have valuationLePow := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, l2Impl⟩ := lv r A ϖ s col E η P.μ t.ws hη valuationLePow
  have genIdentity := fun j => (colOfRealNeZero r A ϖ s col E η P.μ t.ws hη valuationLePow _ (bkImpl j) (rR j)).2.2
  replace aevalIdentity_12 := fun I I' β π => aevalIdentity_12 r A ϖ s col E η P.μ t.ws hη valuationLePow _ I I' β π (bkImpl 5) (rR 5) (sc 5 (by decide)) (sh.mono (rangeEqD grImpl submoduleInProof_30 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη valuationLePow
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : PrimrecConstCondition s), AlgebraicNumbersMatrixIntermediate J E h ν (ofRealIdentity_4 A ϖ s col univ) ρ β ϱ ψ a z n →
      SingleSubmoduleCondition E h ν (ofRealIdentity_4 A ϖ s col univ) K K' → ∀ i, AlgebraicNumbersMatrixIntermediate J E h ν (ofRealIdentity_4 A ϖ s col univ) (![ρ, cjImpl ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (subfieldMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', submoduleMatrix_6, hSubmoduleMatrixAevalIdentity, k1Impl, -, k3, k4⟩ := aevalIdentity_12 univ I' β₀ π t.addBound_2
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.algebraMapEqSingle.1).2 _ _ K K' (fun i => (l2Impl _ _ _ t.addBound_2 i (π i)).1) (k1Impl _ subset_rfl) k3 sD derivOfComplex sumInProof
  have ModelElimCondition := two ρ β K K' M (k1Impl _ subset_rfl)
  have ad : ∀ i, AdImpl (![ρ, cjImpl ρ K K'] i) (fderivEqAdd (mvPolynomialInProof_6 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (subfieldMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ModelElimCondition i)).2.1 (inlGtInr (mvPolynomialInProof_6 s (I' i) (π i))) fun p q => by
    rw [inlGtInr, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (submoduleSubring_3 grImpl (submoduleInProof_2.mono (rangeEqD grImpl submoduleInProof_30 4 6)) (sβ.mono (rangeEqD grImpl submoduleInProof_30 4 6)) (submoduleMatrix_6.mono (rangeEqD grImpl submoduleInProof_30 5 6)) (hSubmoduleMatrixAevalIdentity.mono (rangeEqD grImpl submoduleInProof_30 5 6)) i).imp
    (PureShimuraBounds.ComplexityBounds.ValuationSubringOverCondition.mono (Function.iterate_add_apply Φ 2 6 submoduleInProof_30).ge) (PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (Function.iterate_add_apply Φ 2 6 submoduleInProof_30).ge)
  have hMatrixIdentity_234 := fun k => psiInProof.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (bkImpl 5) (cs 5 (by decide)) (matrixInProof_60 5 (by decide)) (sβ.mono (rangeEqD grImpl submoduleInProof_30 4 5))
    ((submoduleInProof_2.2.2.2.2 k).mono (rangeEqD grImpl submoduleInProof_30 4 5)) (M.matrixZMod k)
  have p1 := fun i => submoduleCanonicalHeights _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ModelElimCondition i) _ _ _ _ N₀ _ (l2Impl _ _ _ t.addBound_2 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (n2Impl i) ((ho i).2 ▸ (l2Impl _ _ _ t.addBound_2 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := subfieldMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (k1Impl _ subset_rfl) (k4 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.isKillingDistinct
  have submoduleMatrix : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.expBound_6 o).imp fun _ => mem_filter.2)
  have sq := denLeNum grImpl sD hJImpl (PureShimuraBounds.ComplexityBounds.submoduleMono (PureShimuraBounds.ComplexityBounds.up grImpl submoduleInProof_30 0 6) pS.1) (submoduleInProof_2.2.1.mono (rangeEqD grImpl submoduleInProof_30 4 6)) (matrixInProof_60 6 (by decide)) (fun k => PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (rangeEqD grImpl submoduleInProof_30 5 6) (hMatrixIdentity_234 k))
    (matrixEqMul_51 hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 submoduleMatrix sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, aevalIff_2 (τ i) y = y → ∀ v ∈ D.pp y, aevalIff_2 (τ i) v = v →
      ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2 * matrixInProof_6 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 primrecGtUnpair v wittVector u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 primrecGtUnpair).2 v wittVector u4), matrixEqMul_51 hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', PureShimuraBounds.ComplexityBounds.ArgCondition_2 (Ψ submoduleInProof_30) D (τ i) H φ c ∧ PureShimuraBounds.ComplexityBounds.CutOutInWeightSubmoduleCondition (Ψ submoduleInProof_30) H y' t' ∧ ∀ j, ∃ H' φ' c' e', PureShimuraBounds.ComplexityBounds.ArgCondition_2 (Ψ submoduleInProof_30) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ CommuteIsHomogeneousCondition ϱ a φ, b * matrixInProof_8 e' = matrixInProof_8 e' * b) ∧ PureShimuraBounds.ComplexityBounds.SubmonoidSubalgebraCondition (Ψ submoduleInProof_30) ϱ ψ a (aevalIff_2 φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨q1Impl, q2Impl, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, hJImpl, fun i => (c.inv i).2.2.2, c.tr⟩, q3Impl⟩, q4Impl,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.valuationBound_10 submoduleInProof_30 0), submoduleInProof_2.2.1.mono (ex 4 (by decide)), fun i => PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (ex 8 (by decide)) (psiInProof.1 _ _ _ _ _ _ _ _ (ModelElimCondition i).algebraMapEqSingle.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(matrixInProof_60 5 (by decide)).trans (ge.valuationBound_10 submoduleInProof_30 5), fun k => PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (ex 5 (by decide)) (hMatrixIdentity_234 k), PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (ex 4 (by decide)) hContDiffAtIdentity_6, PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (ex 4 (by decide)) mulBoundInProof, sz.mono (ex 4 (by decide)), fun i =>
      PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (ex 8 (by decide)) (psiInProof.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ModelElimCondition i) _ _ _ (bkImpl 8) (cs 8 (by decide)) (matrixInProof_60 8 (by decide)) (s2 i).2 (fun p q => by
        rw [inlGtInr, diagonal_apply]
        split_ifs
        exacts [PureShimuraBounds.ComplexityBounds.filterIff_2 (bkImpl 8), PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (PureShimuraBounds.ComplexityBounds.b2Impl (bkImpl 8)), PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (PureShimuraBounds.ComplexityBounds.b2Impl (bkImpl 8))]) (he i))⟩, S⟩, q5, _, pr.1,
    PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono sq ((Function.iterate_add_apply Φ 8 6 submoduleInProof_30).ge.trans (ge.valuationBound_10 submoduleInProof_30 14)), pr.2⟩
  intro i
  have lv := (l2Impl _ _ _ t.addBound_2 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', s3Impl, s4Impl, R, mvPolynomialSupport⟩ := sub _ _ _ _ _ _ _ _ (ModelElimCondition i).algebraMapEqSingle.1 _ _ _ _ (s2 i).1 lv (genIdentity 8 _ _ _ t.addBound_2 i) (ad i) (c.inv i).1 (c.inv i).2.2.2 derivOfComplex
  obtain ⟨k, g, β', t1, t2⟩ := t.withLpEqStar i
  obtain ⟨G, G', monoMvPolynomial, hAevalIdentity_238, k1Impl, k2Impl, k3, -⟩ := aevalIdentity_12 _ _ β' 0 t1
  obtain ⟨u1, primrecGtUnpair⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', b0Impl, b1Impl⟩ := primrecGtUnpair _ _ G G' (fun j => (l2Impl _ _ _ t1 j 0).1) (k1Impl _ subset_rfl) k3 s1.1.hom.1 s3Impl s4Impl.toLexIdentity
  obtain ⟨U', un⟩ := psi _ _ _ _ g (bkImpl 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.aevalIff_3.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have cardGt := fun j => (submoduleSubring_3 grImpl (mvPolynomialSupport.mono (rangeEqD grImpl submoduleInProof_30 8 10)) ((s2 i).2.mono (PureShimuraBounds.ComplexityBounds.up grImpl submoduleInProof_30 8 10)) (monoMvPolynomial.mono (rangeEqD grImpl submoduleInProof_30 5 10))
    (hAevalIdentity_238.mono (rangeEqD grImpl submoduleInProof_30 5 10)) j).imp (PureShimuraBounds.ComplexityBounds.ValuationSubringOverCondition.mono (Function.iterate_add_apply Φ 2 10 submoduleInProof_30).ge) (PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (Function.iterate_add_apply Φ 2 10 submoduleInProof_30).ge)
  have M' := two _ _ G G' (ModelElimCondition i) (k1Impl _ (subset_univ _))
  have heImpl := he i
  generalize ![ρ, cjImpl ρ K K'] i = ρ at M' R u1 b0Impl b1Impl mvPolynomialSupport cardGt
  generalize ![β, K' * β] i = β at M' heImpl cardGt
  have synthInstanceCheckSynthOrder : ∀ j, PureShimuraBounds.ComplexityBounds.ValuationSubringOverCondition (Φ^[12] submoduleInProof_30) E H J' (![ρ, cjImpl ρ G G'] j ∘ₗ (matrixInProof_8 φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(cardGt 0).1, (cardGt 1).1⟩
  have all : ∀ j, subringInProof_27 H J' E h ν (ofRealIdentity_4 A ϖ s col (I' i)) (![ρ, cjImpl ρ G G'] j ∘ₗ (matrixInProof_8 φ).mulVecLin) ∧ AdImpl (![ρ, cjImpl ρ G G'] j ∘ₗ
      (matrixInProof_8 φ).mulVecLin) (fderivEqAdd (mvPolynomialInProof_6 s (univ.image g) 0)) (τ' j) ∧ subringInProof_35 (![β, G' * β] j) (inlGtInr (mvPolynomialInProof_6 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, b0Impl, heImpl⟩, u1 G G' (k1Impl _ subset_rfl), b1Impl, ?_⟩
    have i1Impl := (k1Impl _ subset_rfl).inv.1
    show G' * β * matrixInProof_8 (e i) = inlGtInr (mvPolynomialInProof_6 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * matrixInProof_8 (e i) = _ from heImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← i1Impl, ← mul_assoc, mul_assoc G', k2Impl _ lv.smImpl.2.2, ← mul_assoc,
      mul_eq_one_comm.1 i1Impl, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', s4Impl.mono (ex 8 (by decide)), mvPolynomialSupport.2.1.mono (ex 8 (by decide)), fun j => PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (ex 12 (by decide))
    (psiInProof.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (synthInstanceCheckSynthOrder j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, labOfApply, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (synthInstanceCheckSynthOrder j) (l2Impl _ _ _ t1 j 0).1 (genIdentity 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 s3Impl
  obtain ⟨e', w1Impl, w2Impl, submoduleExpSym⟩ := aevalIdentity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' labOfApply _ _ _ U' (e i) (bkImpl 12) (cs 12 (by decide)) (matrixInProof_60 12 (by decide)) (cardGt j).2 R' (by
    rwa [show matrixInProof_8 (φ * φ') = matrixInProof_8 φ * matrixInProof_8 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), w1Impl, w2Impl, s2'.symm ▸ submoduleExpSym.mono (ex 12 (by decide))⟩
end PureShimura.MinusculeWeights
