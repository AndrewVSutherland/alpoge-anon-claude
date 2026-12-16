import P.PureShimuraVarieties.RootsAndWeights.StarLie
import P.PureShimuraVarieties.RootsAndWeights.DotProductNegCol
import P.PureShimuraVarieties.RootsAndWeights.ColEvenSum
import P.PureShimuraVarieties.RootsAndWeights.LieStarRingAut
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero
import P.PureShimuraVarieties.AdelicGaloisAction.StarRingAutCartanMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Complex Finset Lie
open W (aevalIff_2 matrixInProof_6 IsStarProjectionCondition)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition MatrixRankEvalDistinctSpanData ContainsSpecialLinearImpl MatrixLieCondition_3)
open LT.A (valuationSubringArithmeticAction finsuppIdentity_13 endIdentityTorsionPointsEq)
variable {n r : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {E : dualNumber} {A : Matrix (Fin r) (Fin r) ℤ}

theorem pderivGtComapIdentity (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (hJImpl : J ∈ pts L) (cm : FiniteDimensionalStarCondition E) (σ : valuationSubringArithmeticAction) : TwoNegCondition_2 A (P.μ σ) := by
  rintro _ ⟨i, m, o, rfl⟩
  have pderivGt := (LT.M.PullBindCondition.pderivGt P cm σ).2
  have k : ∀ (w : LT.M.G L) (c : ℂ), ad L ℂ (comapIdentity J) *ᵥ w = (I * c) • w ↔ ⁅show LT.M.G L from (2 : ℂ) • comapIdentity J, w⁆ = (c * (2 * I)) • w :=
    fun w c => (smul_right_injective (MatrixMvPolynomialCondition n ℂ) (two_ne_zero' ℂ)).eq_iff.symm.trans (Eq.congr
      ((smul_mulVec _ _ _).symm.trans (congrArg (· *ᵥ w) (PureShimura.L.matrixMapSmulEq _ _).symm)) ((smul_smul _ _ _).trans (congrArg (· • w) (by ring))))
  obtain ⟨w, z, -, e⟩ : LT.M.FiniteDimensionalLieModuleCondition (LT.M.G L) (show LT.M.G L from (2 : ℂ) • comapIdentity J) (P.μ σ i * (2 * I)) A (fun i => σ ∘ P.e i)
      (fun i => σ ∘ P.f i) (P.μ σ) (A i) m := by
    induction o with
    | z => exact ⟨_, Top.U.PullBindCondition.evalIffFilter P σ i, fun j => (pderivGt.he i j).trans (by rw [zero_vecMul, sub_zero]; exact (Int.cast_smul_eq_zsmul ℂ (A i j) (σ ∘ P.e i)).symm),
        ((k _ _).1 (P.torsionPoints σ i)).trans (by simp)⟩
    | s m j _ ih => exact ih.s pderivGt P.aevalIff_3.1.two (Top.U.PullBindCondition.evalIffFilter P σ) (fun i => ⟨(k _ _).1 (P.torsionPoints σ i),
        neg_mul (P.μ σ i : ℂ) _ ▸ (k _ _).1 (mul_neg I (P.μ σ i : ℂ) ▸ LT.M.PullBindCondition.relIndexIdentity P cm σ i)⟩) j
  rw [← sub_mul, ← k, ← Int.cast_sub] at e
  rw [sub_dotProduct, single_dotProduct, one_mul]
  generalize P.μ σ i - m ⬝ᵥ P.μ σ = t at e
  change MatrixMvPolynomialCondition n ℂ at w
  replace e : ad L ℂ (comapIdentity J) *ᵥ w = (I * t) • w := e
  have b := congrArg (· *ᵥ w) (PureShimura.L.comapIdentityIdentity hJImpl)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at b
  have d : ((t * ((t - 1) * (t + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ z b - ((t : ℂ) ^ 3 * (I * I - 1) + t) * I_mul_I
  simp only [Int.cast_eq_zero, mul_eq_zero] at d
  exact abs_le.2 (by omega)
theorem mulMemOfReal (cm : FiniteDimensionalStarCondition E) : ∃ p : valuationSubringArithmeticAction → Prop, ∀ σ τ : valuationSubringArithmeticAction, ((∀ x ∈ E, τ x = σ x) → (p τ ↔ p σ)) ∧
    ((∀ x ∈ E, τ x = star (σ x)) → (p τ ↔ ¬ p σ)) := by
  obtain ⟨a, m, z⟩ := cm.2.1
  refine ⟨fun σ => 0 < (σ a).im, fun σ τ => ⟨fun h => by simp only [h a m], fun h => ?_⟩⟩
  have : (σ a).im ≠ 0 := fun e => z (conj_eq_iff_im.1 (σ.injective ((cm.2.2 σ a m).2.trans (conj_eq_iff_im.2 e))))
  simp [h a m, this.le_iff_lt]
def submatrixInProof (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (e : Fin r ≃ Fin r) : IntermediateFieldMatrixSubmoduleData L J E (A.submatrix e e) ⊤ :=
  ⟨P.e ∘ e, P.f ∘ e, P.c ∘ e, fun σ => P.μ σ ∘ e, ⟨⟨fun i => P.aevalIff_3.1.two _, fun i j h => P.aevalIff_3.1.neg _ _ (e.injective.ne h),
    let ⟨d, a, b⟩ := P.aevalIff_3.1.pos; ⟨d ∘ e, fun i => a _, (congrArg PosDef (Matrix.ext fun i j => by simp)).mp (b.submatrix e.injective)⟩,
    fun S a b => Set.eq_univ_of_forall fun i => e.injective.mem_set_image.1 ((P.aevalIff_3.1.con (e '' S) (a.image e)
      (Set.forall_mem_image.2 fun i m => e.surjective.forall.2 fun j z => ⟨j, b i m j z, rfl⟩)).ge trivial)⟩, P.aevalIff_3.2⟩,
    fun i => P.mem _, fun i j => (P.rel _ _).imp_right fun h k => h (e.injective.ne k), fun σ i => P.torsionPoints σ _,
    fun σ i j => P.tor σ _ _, ⟨⟨P.gen.1.1, fun σ i => P.gen.1.2 σ _⟩, fun _ h => P.gen.2 ⟨h.1, fun σ =>
      e.surjective.forall.2 (h.2 σ)⟩⟩, fun W a b σ i j => P.colLeSpan W a (e.surjective.forall.2 b) σ _ _⟩
theorem existsMatrixFull (mv : IsAlgClosedCharZeroCondition_3) (tb : MatrixSubmoduleZModCondition) {D : Dt} (a : IsStarProjectionCondition D) (b : MatrixLieCondition_3 D) : ∃ J ∈ D.X, ∃ (E : dualNumber) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (P : IntermediateFieldMatrixSubmoduleData D.L J E A ⊤), FiniteDimensionalStarCondition E ∧ P.FullImpl ∧ MatrixInProof A (Set.range P.μ) := by
  classical
  obtain ⟨J, x, E, r, A, P, cm, F, subIsSymm, r2⟩ := b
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
  obtain ⟨J', y, P', F', m⟩ := mv _ _ J x' E r _ (submatrixInProof P e) cm (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (TwoNegCondition _ · _) (neg_neg _)).mp (Top.U.negMemMemOfEqOfMemGt (h _ (valuationSubringInProof_2 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, endIdentityTorsionPointsEq P k]
  refine ⟨J', rangeMeasure.ge y, E, r, _, P', cm, F', m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, valuationSubringInProof_2 σ k, (neg_neg _).symm⟩]
theorem matrixEqMul_51 {D : Dt} {m : ℕ} {ϱ : Fin D.n → FlipCondition m ℚ} {q : ℚ} (h : ∀ x, (matrixZModIdentity ϱ x * matrixZModIdentity ϱ x).trace = q * (x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ x))
    (v : MatrixMvPolynomialCondition D.n ℝ) : ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := ofReal_injective (by
  rw [ofReal_mul, LT.A.comapIdentityIdentity_13, ofReal_ratCast, ← h]
  simp [sq, trace, mul_apply, matrixZModIdentity, matrixInProof_8, matrixInProof_6, comapIdentity, Matrix.sum_apply])

theorem aevalIdentityPsi : LieCanonicalHeightsCondition := by
  intro mv tb lv aevalIdentity_12 psi matrixContainsSpecialLinear cut sub subfieldMem submoduleCanonicalHeights gen aevalIdentity D sD derivOfComplex sumInProof
  classical
  obtain ⟨J, hJImpl, E, r, A, P, cm, F, ϖ, s, col, I', β₀, π, t⟩ := existsMatrixFull mv tb sD sumInProof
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
  obtain ⟨η, hη, ρ, m, β, ϱ, ψ, a, z, M⟩ := matrixContainsSpecialLinear D J E r A P ϖ s col n hJImpl cm F t.ws n1
  have valuationLePow := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, l2Impl⟩ := lv r A ϖ s col E η P.μ t.ws hη valuationLePow
  replace aevalIdentity_12 := aevalIdentity_12 r A ϖ s col E η P.μ t.ws hη valuationLePow
  replace psi := psi r A ϖ s col E η P.μ t.ws hη valuationLePow
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : PrimrecConstCondition s), AlgebraicNumbersMatrixIntermediate J E h ν (ofRealIdentity_4 A ϖ s col univ) ρ β ϱ ψ a z n →
      SingleSubmoduleCondition E h ν (ofRealIdentity_4 A ϖ s col univ) K K' → ∀ i, AlgebraicNumbersMatrixIntermediate J E h ν (ofRealIdentity_4 A ϖ s col univ) (![ρ, cjImpl ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (subfieldMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', k1Impl, -, k3, k4⟩ := aevalIdentity_12 univ I' β₀ π t.addBound_2
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.algebraMapEqSingle.1).2 _ _ K K' (fun i => (l2Impl _ _ _ t.addBound_2 i (π i)).1) (k1Impl _ subset_rfl) k3 sD derivOfComplex sumInProof
  have ModelElimCondition := two ρ β K K' M (k1Impl _ subset_rfl)
  have ad : ∀ i, AdImpl (![ρ, cjImpl ρ K K'] i) (fderivEqAdd (mvPolynomialInProof_6 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (subfieldMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ModelElimCondition i)).2.1 (inlGtInr (mvPolynomialInProof_6 s (I' i) (π i))) fun p q => by
    rw [inlGtInr, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  obtain ⟨o, N₀, inlInr_2, ho⟩ := t.pr
  have p1 := fun i => submoduleCanonicalHeights _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ModelElimCondition i) _ _ _ _ N₀ _ (l2Impl _ _ _ t.addBound_2 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (n2Impl i) ((ho i).2 ▸ (l2Impl _ _ _ t.addBound_2 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := subfieldMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (k1Impl _ subset_rfl) (k4 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.isKillingDistinct
  have submoduleMatrix : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.expBound_6 o).imp fun _ => mem_filter.2)
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 submoduleMatrix
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, aevalIff_2 (τ i) y = y → ∀ v ∈ D.pp y, aevalIff_2 (τ i) v = v →
      ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2 * matrixInProof_6 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 primrecGtUnpair v wittVector u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 primrecGtUnpair).2 v wittVector u4), matrixEqMul_51 hq]
    push_cast
    ring⟩
  refine ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨c, ⟨⟨q1Impl, q2Impl, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, hJImpl, fun i => (c.inv i).2.2.2, c.tr⟩, q3Impl⟩, q4Impl,
    fun i => (p1 i).2.1, g2, fun i => ?_⟩, q5, _, pr⟩
  have lv := (l2Impl _ _ _ t.addBound_2 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2, s3Impl, s4Impl, R⟩ := sub _ _ _ _ _ _ _ _ (ModelElimCondition i).algebraMapEqSingle.1 _ _ _ lv (ad i) (c.inv i).1 (c.inv i).2.2.2 derivOfComplex
  obtain ⟨k, g, β', t1, t2⟩ := t.withLpEqStar i
  obtain ⟨G, G', k1Impl, k2Impl, k3, -⟩ := aevalIdentity_12 _ _ β' 0 t1
  obtain ⟨u1, primrecGtUnpair⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', b0Impl, b1Impl⟩ := primrecGtUnpair _ _ G G' (fun j => (l2Impl _ _ _ t1 j 0).1) (k1Impl _ subset_rfl) k3 s1.hom.1 s3Impl s4Impl
  obtain ⟨U', un⟩ := psi _ _ _ g t2 (t1.sub 0).2
  have M' := two _ _ G G' (ModelElimCondition i) (k1Impl _ (subset_univ _))
  have heImpl := he i
  generalize ![ρ, cjImpl ρ K K'] i = ρ at M' R u1 b0Impl b1Impl
  generalize ![β, K' * β] i = β at M' heImpl
  have all : ∀ j, subringInProof_27 H J' E h ν (ofRealIdentity_4 A ϖ s col (I' i)) (![ρ, cjImpl ρ G G'] j ∘ₗ (matrixInProof_8 φ).mulVecLin) ∧ AdImpl (![ρ, cjImpl ρ G G'] j ∘ₗ
      (matrixInProof_8 φ).mulVecLin) (fderivEqAdd (mvPolynomialInProof_6 s (univ.image g) 0)) (τ' j) ∧ subringInProof_35 (![β, G' * β] j) (inlGtInr (mvPolynomialInProof_6 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, b0Impl, heImpl⟩, u1 G G' (k1Impl _ subset_rfl), b1Impl, ?_⟩
    have i1Impl := (k1Impl _ subset_rfl).inv.1
    show G' * β * matrixInProof_8 (e i) = inlGtInr (mvPolynomialInProof_6 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * matrixInProof_8 (e i) = _ from heImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← i1Impl, ← mul_assoc, mul_assoc G', k2Impl _ lv.smImpl.2.2, ← mul_assoc,
      mul_eq_one_comm.1 i1Impl, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1, c', fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, labOfApply, v1, -, -, -, R''⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ (l2Impl _ _ _ t1 j 0).1 b (c'.inv j).1 (c'.inv j).2.2.2 s3Impl
  obtain ⟨e', w1Impl, w2Impl, submoduleExpSym⟩ := aevalIdentity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) H H' φ (φ * φ') J' labOfApply _ _ _ U' (e i) R' (by
    rwa [show matrixInProof_8 (φ * φ') = matrixInProof_8 φ * matrixInProof_8 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1, w1Impl, w2Impl, s2.symm ▸ submoduleExpSym⟩

end PureShimura.MinusculeWeights
