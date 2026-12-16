import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.Matrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.StarSingleStarOneTheory
open PureShimura Matrix PureShimuraBounds.AckLeAckLtAckRightTheory PureShimura.L PureShimura.Top.U
open PureShimura.LT.M (SchemeBranchSmoothCurveIntegralData InlCondition subInProof_64 matrixInProof_7 sumIdentity_268 ofRealEqFromRows_2 finiteDimensionalIffStar isSymmEqFromRows singleIdentity_20 aevalIdentity_31 singleIdentity_36 fromBlocksIdentity_12 fromBlocksEqZero)
open PureShimura.Lie (FiniteDimensionalStarCondition)
open PureShimura.Top (dualNumber)
open PureShimuraBounds.K.ForAllDataInProof (algebraicIndependentAlgebraic_2)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : dualNumber} {L : LieLattice n}

theorem toRingHomMatrix (s : valuationSubringArithmeticAction) {x : ℂ} (h : IsAlgebraicSubringCondition R x) : IsAlgebraicSubringCondition R (s x) := algebraMapIff_2 s.toRingHom h
theorem subringFromBlocks [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : subringInProof_5 R a) (q : subringInProof_5 R b)
    (r : subringInProof_5 R c) (s : subringInProof_5 R d) : subringInProof_5 R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem subringDiagonal_2 [CommRing K] (b : ContainsSpecialLinearImpl R) {d : ι → K} (h : submoduleInProof_32 R d) : subringInProof_5 R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, subringCard (b2Impl b)]
section
variable (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R)
include g b
theorem subringMonoCard {z : ℂ} (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition (F R) z.re := subringMono ((algebraicIndependentAlgebraic_2.2.2 R z b).1 h (0 : Fin 2)) (monotoneSubmoduleCompletion g R)
theorem subringMonoCard_2 {z : ℂ} (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition (F R) z.im := subringMono ((algebraicIndependentAlgebraic_2.2.2 R z b).1 h (1 : Fin 2)) (monotoneSubmoduleCompletion g R)
theorem subringInProof_410 [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : subringInProof_5 R M) : subringInProof_5 (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact subringMonoSubringCard (F := F) g (factorialBoundIdentity (F := F) g b) (subringFderivIdentity (submoduleDet (F := F) g b c h)) (submoduleDet (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [submoduleSingle b _ _, h p q])
theorem subalgebraInProof_221 {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : subringInProof_5 R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : subalgebraInProof_3 (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine memLiftsLiftsIffCoeffLifts (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := subringMono (h (.inr i) j) (le1Impl (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := zeroSubSubringCard (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem subalgebraInProof_171 (K : SchemeBranchSmoothCurveIntegralData E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : subringInProof_5 R β)
    (q : submoduleInProof_32 R d) (r : subringInProof_5 R N) (e : matrixInProof_7 K β d N X) : subalgebraInProof_3 (F^[6] R) X := by
  refine subalgebraInProof_221 (F := F) g (containsSpecialLinear_2 g b 5) ?_
  rw [e]
  exact fun i j => subringMonoCard (F := F) g (containsSpecialLinear_2 g b 4) (subringMembership_15 (F := F) g (containsSpecialLinear_2 g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    mulMemNonunits (F := F) g (containsSpecialLinear_2 g b 2) (c.trans (up g R 0 2)) (mulMemNonunits (F := F) g (containsSpecialLinear_2 g b 1) (c.trans (up g R 0 1))
      (fun i j => subringMono (algebraMapIff_2 (starRingEnd ℂ) (toRingHomMatrix (K.s t) (p j i))) (up g R 0 1))
      (mulMemNonunits (F := F) g b c (subringDiagonal_2 b fun i => toRingHomMatrix (K.s t) (q i)) fun i j => toRingHomMatrix (K.s t) (r i j)))
      fun i j => subringMono (toRingHomMatrix (K.s t) (p i j)) (up g R 0 2)) i j)
theorem subComap [Nonempty ι] {J : MatrixMvPolynomialCondition n ℝ} (Q : InlCondition L J E ι) (cm : FiniteDimensionalStarCondition E) {E' : dualNumber} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : SchemeBranchSmoothCurveIntegralData E')
    (k1Impl : K.d ≤ R) (k2Impl : submoduleInProof_32 R K.a) (k3 : submoduleInProof_32 R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (mulLePow : IsAlgebraicSubringCondition R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', IsAlgebraicSubringCondition R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (hJImpl : submoduleInProof_32 R J) (s : SubmoduleSystemMatrixCondition R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L J g m,
      (∀ i, subalgebraInProof_3 (F^[9] R) (c.ρ i)) ∧ (∀ i, subalgebraInProof_3 (F^[9] R) (c.z i)) ∧ submoduleInProof_32 (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, gcdInProof_2, β, hAevalEqDFunLike, hCardEqPolynomialIdentity, hCardEqPolynomialIdentity_2, u, w, w1Impl, w2Impl, submoduleExpSym⟩, a, b', c, d, e⟩ := sumIdentity_268 K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.existsNeZeroInjective
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.equivPerm_3 (Pi.single k 1)) fun σ => by
      simpa only [aevalIdentity_31 Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, comapIdentity] using Q.torsionPoints σ
  obtain ⟨τ, p, q⟩ := isSymmEqFromRows (e _ rfl).1 (e _ rfl).2
  have sd : submoduleInProof_32 (F^[2] R) fun p => δ * γ * Q.h p := fun p => subringMonoSubringCard (F := F) g (factorialBoundIdentity (F := F) g b) (subringMonoSubringCard (F := F) g b mulLePow gcdInProof_2) (subringMono (s.2.1 p) (le1Impl (F := F) g R))
  have sβ : subringInProof_5 (F^[3] R) β := fun p j => by
    rcases hAevalEqDFunLike p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact subringCard (b2Impl (containsSpecialLinear_2 g b 3))
    · exact subringMono (k2Impl k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact subringMonoSubringCard (F := F) g (containsSpecialLinear_2 g b 2) (subringMono (zeroSubSubringCard (F := F) g b (k3 k)) (up g R 1 2)) (subringFderivIdentity (sd q))
  have sz := fun N X (r : subringInProof_5 (F^[1] R) N) => subalgebraInProof_171 g (containsSpecialLinear_2 g b 3) K (k1Impl.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, k1Impl.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.cEqZero_7 ((singleIdentity_20 _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, singleIdentity_20]; simp only [singleIdentity_36, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (le1Impl (F := F) g R)) (hCardEqPolynomialIdentity i),
    fun i => sz _ _ (subringDiagonal_2 (factorialBoundIdentity (F := F) g b) fun _ => subringMonoSubringCard (F := F) g b mulLePow (k2Impl i)) (hCardEqPolynomialIdentity_2 i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 k1Impl).trans (show _ ≤ finrankEqSubmodule R by nlinarith [idealLeValuationBound R])).trans ((submoduleCompletionMonotoneIterate g b (k := 1)).trans (up g R 1 9))
  have injectiveIdentity : submoduleInProof_32 (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := w2Impl v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : IsAlgebraicSubringCondition (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := sumMemMul (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => algebraMapIff_2 Complex.ofRealHom (hJImpl k))
        fun k => toRingHomMatrix (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact subringMonoSubringCard_2 (F := F) g (factorialBoundIdentity (F := F) g b) this this
    have o : IsAlgebraicSubringCondition (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [filterIff_2 (containsSpecialLinear_2 g b 3), zeroSubSubringCard (F := F) g (containsSpecialLinear_2 g b 2) (filterIff_2 (containsSpecialLinear_2 g b 2))]
    have := subringCardSubringMono (F := F) g (containsSpecialLinear_2 g b 3) (subringMonoCard_2 (F := F) g (containsSpecialLinear_2 g b 2) l) o
    rw [y'] at this
    simpa using this
  have equivPerm : submoduleInProof_32 (F R) w := fun v => by
    have := subringMonoCard_2 (F := F) g b (toRingHomMatrix (K.s v) mulLePow)
    rw [w1Impl] at this
    simpa using this
  show IsAlgebraicSubringCondition _ (t k)
  rw [submoduleExpSym]
  exact subringMono (subringMonoCard (F := F) g (containsSpecialLinear_2 g b 7) (sumMemMul (F := F) g (containsSpecialLinear_2 g b 6) (((Finset.card_fin _).trans_le k1Impl).trans (up g R 0 6))
    (fun v => subringMono (toRingHomMatrix (K.s v) (k3 k)) (up g R 0 6)) fun v => algebraMapIff_2 Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      subringMonoSubringCard (F := F) g (containsSpecialLinear_2 g b 5) (zeroSubSubringCard (F := F) g (containsSpecialLinear_2 g b 4) (injectiveIdentity v)) (subringFderivIdentity (subringMono (equivPerm v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem existsValuationSubringAlgebraMap (l : submoduleInProof_25 R L) (h : 0 ∈ pts L) : ∃ c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L 0 n 1,
    (∀ i, subalgebraInProof_3 (F^[7] R) (c.ρ i)) ∧ (∀ i, subalgebraInProof_3 (F^[7] R) (c.z i)) ∧ submoduleInProof_32 (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := ofRealEqFromRows_2 (Q := -isKillingDistinct L ℚ) (by
    have := h.2
    rw [valueEqZero, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [isKillingDistinct])
  have s : ∀ x : MatrixMvPolynomialCondition n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [sumIdentity_2, matrixMapSmulEq]
  have o : subringInProof_5 (F^[7] R) (0 : FlipCondition n ℚ) := fun _ _ => subringCard (b2Impl (containsSpecialLinear_2 g l.1 7))
  have k : subringInProof_5 (F^[4] R) (-isKillingDistinct L ℚ) := fun i j => zeroSubSubringCard (F := F) g (containsSpecialLinear_2 g l.1 3) (subringInProof_94 g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (xEqZero_2 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => fromBlocksIdentity_12 (by rw [← mulIdentity_3, s]; simp only [singleIdentity_36]), fun i => fromBlocksEqZero _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, addEqZero, neg_zero]), fun _ => rfl⟩, c, by simpa [SiegelModularVarieties.OfRealFromRowsCondition] using d⟩, fun i =>
    subringFromBlocks ((subringInProof_73 (F := F) g l (submoduleSingle l.1 i)).mono (up g R 1 7)) o o fun p q =>
      subringMono (zeroSubSubringCard (F := F) g (factorialBoundIdentity (F := F) g l.1) (subringInProof_73 (F := F) g l (submoduleSingle l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => filterIff_2 (containsSpecialLinear_2 g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show subringInProof_5 _ z
    rw [e]
    exact subringFromBlocks o (fun p q => zeroSubSubringCard (F := F) g (containsSpecialLinear_2 g l.1 6) (subringInProof_410 (F := F) g (containsSpecialLinear_2 g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem evalEqFderiv (h : WithTopCondition F G) (evalEqPow : ProConditionCharPCondition F) (residueEqZero : LieRangeCondition F) : SubringCharZeroCondition G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := submoduleIff_6.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ pts D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := existsValuationSubringAlgebraMap g l m
    exact ⟨_, l.2.1.trans (h.valuationBound_10 R 0), _, (b2Impl b).trans (h.valuationBound_10 R 0), c, fun i => subringInProof_5.mono (h.valuationBound_10 R 7) (p i), fun i => subringInProof_5.mono (h.valuationBound_10 R 7) (q i),
      s.mono (h.valuationBound_10 R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := residueEqZero D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := finiteDimensionalIffStar E
  obtain ⟨sF, ⟨α, hOneBound_38, hOutIdentity_2, hArbitrary, hArbitrary_2⟩, -⟩ := (evalEqPow R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, k1Impl, k2Impl, k3⟩, sg, -⟩ := evalEqPow (F R) E' (factorialBoundIdentity (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, prodEqMul, c, p1, p2, p3Impl⟩ := subComap g (containsSpecialLinear_2 g b 2) Q cm hF K k1Impl k2Impl k3 hOneBound_38 hArbitrary (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (hArbitrary_2 starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (subringMono hOutIdentity_2 u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.valuationBound_10 R 11
  exact ⟨m, m1.trans v, k, prodEqMul.trans v, c, fun i => subringInProof_5.mono v (p1 i), fun i => subringInProof_5.mono v (p2 i), p3Impl.mono v⟩
end PureShimuraBounds.ComplexityBounds.StarSingleStarOneTheory
