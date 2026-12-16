module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.IdealSheafHeights.Adjoin

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

private theorem bStrictBound {G : ℕ → ℕ} (h : ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem powBoundInProof_132 {G : ℕ → ℕ} (h : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (bStrictBound h b).le hij

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem isIntegralInProof_26 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem isIntegralInProof_3 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem mulEqAdd_10 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem powEqMul_22 {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem mapNegNegDivNegEqEq (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem mulIdentity_364 {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem mulIdentity_866 {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem bGtFactor : LiftCondition_70 := by
  classical
  intro G G' hL bGt hcardToFinset factor E _ O g γ ι _ c ξ R hQ hfam htrImpl hR
  obtain ⟨algOfSizeNatAbs, -⟩ := bGt
  have hgood := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (powBoundInProof_132 hgood hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, AlgOfSize k E.y a → AlgOfSize k E.y b →
      AlgOfSize (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (algOfSizeNatAbs E (G k) a (-b) (algOfSize (bStrictBound hgood k).le ha)
      (algOfSizeNatAbs E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | AlgOfSize (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have hCardinalIdentity : B.Finite :=
    (hcardToFinset E (G g) (hfam.1.trans (bStrictBound hgood g).le)).1.subset fun b hb => hb.1
  have hBallEqMemBallSelf : (0 : E.K) ∈ B :=
    ⟨algOfSize_2 _ (Nat.one_le_of_lt (bStrictBound hgood g)), isAlgebraic_zero⟩
  obtain ⟨α, realInProof_99, tupleInProof⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) hCardinalIdentity ⟨0, hBallEqMemBallSelf⟩
  have hNeInProof : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    htrImpl (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := hNeInProof α realInProof_99.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with maxInProof_116
  have hIsIntegralEqPolynomial : ∀ b, r b ∈ O := fun b => by
    simp only [maxInProof_116]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have hb0Impl := hNeInProof b hb.2
    simp only [maxInProof_116]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero hb0Impl hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (tupleInProof b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have hvImpl := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at hvImpl; exact zero_ne_one hvImpl, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, hvImpl, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ AlgOfSize g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have hSfinImpl : S.Finite :=
    (((hcardToFinset E g hfam.1).1.subset fun s hs => hs.2.1).union (hCardinalIdentity.image _)).union (hCardinalIdentity.image _)
  have hSO : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact hIsIntegralEqPolynomial b
    · exact (hunit b hb).2.1
  obtain ⟨succAboveInProof_3, hAintInProof, -, hRD⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, realInProof_99.2,
    algOfSize (hG 3 (by norm_num))
      (hsub (algOfSize (bStrictBound hgood g).le (hfam.2.2 none)) realInProof_99.1),
    succAboveInProof_3.sup (Subalgebra.fg_def.2 ⟨S, hSfinImpl, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => hAintInProof x hx) (Algebra.adjoin_le hSO)
    exact fun x hx => hle hx
  · exact fun s hs heightLeFinrank hSMemO => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, heightLeFinrank, hSMemO⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨castIdentity, hqz⟩ := hD none
  obtain ⟨hIsIntegralEqAdjoinLeIntegral, integerInProof_27⟩ := hRD D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have hAevalEqHmono : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    isIntegralInProof_3 (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have MatrixRootCondition : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact hAevalEqHmono castIdentity
  have AevalIsDomainCondition : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    isIntegralInProof_26 hle (integerInProof_27 (b - α) (hb.2.isIntegral.sub realInProof_99.2.isIntegral).isAlgebraic
      (algOfSize (hG 3 (by norm_num)) (hsub hb.1 realInProof_99.1)))
  have hDr : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [maxInProof_116]
      split_ifs with h
      · exact Or.inl (mulIdentity_364 D hz)
      · exact Or.inr (mulIdentity_364 D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (isIntegralInProof_3 hrR).mul ((AevalIsDomainCondition b hb).sub MatrixRootCondition)
    · exact (isIntegralInProof_3 hrR).mul (MatrixRootCondition.sub (AevalIsDomainCondition b hb))
  have ComapIdentityIsGaloisCondition : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (hDr b hb).neg.mul (isIntegralInProof_3 (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have Pt : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, mulEqAdd_10 D hz hu0]
      exact MatrixRootCondition.add (ComapIdentityIsGaloisCondition b hb)
    · rw [hfac, mulEqAdd_10 D (neg_ne_zero.mpr hde) hu0, mapNegNegDivNegEqEq]
      exact (AevalIsDomainCondition b hb).add (ComapIdentityIsGaloisCondition b hb)
  have key : ∀ f ∈ gen c, AlgOfSize g E.y f → IsIntegral R' (D f / f) := by
    intro f hf hfsImpl
    by_cases rEqZero : f = 0
    · rw [rEqZero, div_zero]
      exact isIntegral_zero
    obtain ⟨a, ValuationSubringOverCondition, n, hfeq, valuationCondition_94, hasImpl, hHrootsFactor, hroots⟩ := factor E g γ c f hfam hf rEqZero hfsImpl
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact rEqZero (by rw [hfeq, zero_mul])
    have hprodImpl : ∀ s ⊆ ValuationSubringOverCondition, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have hStepEqLeISup : b ∈ B := ⟨valuationCondition_94.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (hNeInProof b hStepEqLeISup.2)
        rw [Finset.prod_insert hbs, mulEqAdd_10 D hx0 hP0, powEqMul_22 D (hNeInProof b hStepEqLeISup.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (Pt b hStepEqLeISup)) hP⟩
        simpa using hAevalEqHmono (n b)
    obtain ⟨hP0, hP⟩ := hprodImpl ValuationSubringOverCondition subset_rfl
    rw [hfeq, mulEqAdd_10 D ha0 hP0]
    exact (isIntegralInProof_26 hle (integerInProof_27 a hHrootsFactor (algOfSize (hG 1 (by norm_num)) hasImpl))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (adjoinIsIntegral R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨isIntegralInProof_3 (hle hs), isIntegralInProof_26 hle (hIsIntegralEqAdjoinLeIntegral s hs)⟩
  refine ⟨isIntegralInProof_3 (hSR s hs), ?_⟩
  rcases hs with (⟨hscImpl, heightLeFinrank, hSMemO⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (isIntegralInProof_3 (hSR s (Or.inl (Or.inl ⟨hscImpl, heightLeFinrank, hSMemO⟩)))).mul (key s hscImpl heightLeFinrank)
  · exact hDr b hb
  · rw [mulIdentity_866 D (hunit b hb).1]
    exact (isIntegralInProof_3 (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (ComapIdentityIsGaloisCondition b hb)

end Arithmetic.CharZeroIntermediateFieldCondition_4
