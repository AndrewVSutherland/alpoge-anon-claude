import P.SpecialClosureComplexity.Eigenspaces.MulEqOneCommIsNilpotent

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition

theorem subsemiringDep_8 {D : Dt} {r M : ℕ} {τ : FlipCondition D.n ℚ} (h : τ ∈ subfieldInProof_2 D r M) : D.subsemiringDep D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def ValuationSubmonoidCondition {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure SpanBoundArithmeticActionCondition (D : Dt) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → MatrixMvPolynomialCondition D.n K) : Prop where
  rel : ValuationSubmonoidCondition (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (MatrixMvPolynomialCondition D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem SpanBoundArithmeticActionCondition.aevalEqZero_2 {D : Dt} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → MatrixMvPolynomialCondition D.n K} (h : SpanBoundArithmeticActionCondition D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := isNilpotentInProof_10 (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (addLeN.2 (by
  rw [mulVecDotProductEq, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem subMembershipSubsetClosure (tau : PrimeCoprimeCondition_2) (denseInProof_3 : SubmoduleMeasureCondition) (D : Dt) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.IsStarProjectionCondition D)
    (addBound : 3 < r) (s3Impl : SpanBoundArithmeticActionCondition D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, mulEqOneCommIsNilpotent (s3Impl.aevalEqZero_2 d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * mulEqOneCommIsNilpotent n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → mulEqOneCommIsNilpotent n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.subMembership (3 * r ^ j), ∃ g ∈ S, g.1 = canonicalHeights_3 (isAlgebraicIff γ)) ∧ W.subgroupInProof_4 D ⊆ closure (W.matrixInProof_6 '' {α ∈ subfieldInProof_2 D r 3 | ∃ g ∈ S, g.1 = canonicalHeights_3 α}) := by
  have e2 := (s3Impl.rel 0 1 (by decide)).1
  have f2 := (s3Impl.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (mulIdentity_3 (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [mulVecDotProductEq (Z 1 0) (Z 0 1), mulVec_neg, ← mulVecDotProductEq] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [mulVecDotProductEq, neg_inj] at e2
  obtain ⟨t, hA⟩ := (isNilpotentExpIdentity ℚ_[r] D.n _ _ _ (s3Impl.aevalEqZero_2 (by decide)) (s3Impl.aevalEqZero_2 (by decide)) hh).2 (by rw [← mulIdentity_3, e2, matrixMapSmulEq]) (by rw [← mulIdentity_3, f2, matrixMapNegEq, matrixMapSmulEq])
  have hasStrictFDerivAtInProof : Z 0 1 ∈ submoduleInProof_3 (ad D.L _ h) 2 := addLeN.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, MvPolynomialIsHomogeneousCondition D.L s.1 ∧ ∀ k, ∀ w ∈ submoduleInProof_3 (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := submoduleEqPow t u0
    have key : ∀ g : FlipCondition D.n ℚ_[r], (∀ k, ∀ w ∈ submoduleInProof_3 (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        MvPolynomialIsHomogeneousCondition D.L g ∧ ∀ k, ∀ w ∈ submoduleInProof_3 (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(bEqC t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, mulEqOneCommIsNilpotent, totalDegreeGt, matrixMapSmulEq, neg_one_smul, one_smul, matrixMapNegEq] using hA u k w u0 (addLeN.1 m)⟩
  have finrankEqSubmodule : ∀ {s : FlipCondition D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ submoduleInProof_3 (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], totalDegreeGt D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨isNilpotentInProof_10 m0 w, fun c => by
    have n := isNilpotentInProof_2 (isNilpotentInProof_10 m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ analyticAtInProof)
    refine ⟨mulEqOneCommIsNilpotent n 1, h2 s s0 _ n ((continuousEqOne n).2 ▸ (((continuousEqOne n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ tendstoGtAtTop residueIffSub (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (heightConjectureIffRoot ?_ (isNilpotentInProof_2 n 1) (isNilpotentInProof_2 n _)).symm)), congrArg (totalDegreeGt D) (one_smul _ _)⟩
    rw [one_smul, ← finrankEqSubmodule (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact succPowSucc s1 i _⟩
  obtain ⟨ε, e0, hMatrixEqBy_8⟩ := idealMembership_2 D r _ _ hN (wEqTop t hasStrictFDerivAtInProof s3Impl.all)
  have finrankEqProd : ∀ g, Lie.IsUnitCondition D.L g → subringInProof_13 ε g 1 → ∃ u ∈ S, u.1 = g := fun g elimMono d => ⟨elimMono.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (hMatrixEqBy_8 g elimMono d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.subMembership (3 * r ^ j), ∃ g ∈ S, g.1 = canonicalHeights_3 (isAlgebraicIff γ) := (evalEqZero_8 (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((canonicalHeights D _).1 γ).1 m
    rw [show canonicalHeights_3 (isAlgebraicIff γ) = idealIdentity ℚ_[r] γ from ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ]
    refine finrankEqProd _ ⟨IsUnit.of_mul_eq_one _ (idealIdentityIdentity γ).1, idealIdentityIdentity_3 b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (idealIdentity ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r analyticAtInProof
  obtain ⟨a, c1, c3Impl⟩ := idealMemAdjoin (K := ℚ_[r]) D.mem h
  obtain ⟨τ, extRat, i, v, v', i0, fx, avImpl, hMvPolynomialTau, natDegreeBound, mvPolynomialInProof_181, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 addBound.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(c3Impl b m).1.elim fun k e => by simpa using s2 0 b (bMemSubmodule t k e), (c3Impl b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := finrankEqProd v avImpl fun p q => (natDegreeBound p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, normedFieldEqNorm, -⟩ := unfoldInl ((normIff_3 one_pos).2 fun p q => (mvPolynomialInProof_181 p q).trans_le (min_le_right _ _))
  obtain ⟨v', hCardEqBy_5, rfl⟩ := finrankEqProd v' hMvPolynomialTau fun p q => (mvPolynomialInProof_181 p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = canonicalHeights_3 τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (denseInProof_3 D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (subsemiringDep_8 extRat) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, inlInr_2, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : FlipCondition D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : FlipCondition D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (finrankEqSubmodule (s2 2 _ hasStrictFDerivAtInProof) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (nlImpl (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ inlInr_2).trans (pow_le_one₀ (norm_nonneg _) normedFieldEqNorm)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ tendstoGtAtTop residueIffSub two_pos) (mul_pos i0 inlInr_2).ne'
    have z0 : (of fun p _ => Z 0 1 p : FlipCondition D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := s3Impl.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (detNeAlgebraMap r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (idealEqFinrank ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, extRat, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) hCardEqBy_5)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, subfieldMembership hr.1.pos (subMembershipLePow (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end PureShimura.InvariantKernel.M
