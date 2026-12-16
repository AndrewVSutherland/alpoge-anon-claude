module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.BombieriLangHeights.IdealSheafHeights.Adjoin

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.CharZeroIntermediateFieldCondition_4

private theorem algOfSize_6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem isIntegralInProof_3 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegree_18 (h : g ≤ g') (hP : Bounded g P) : Bounded g' P := (boundedDegree_2 σ σ g g' P 0).1 h hP

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

private theorem boundedDegree_5 (hP : Bounded g P) : Bounded g (-P) := (boundedDegree_2 σ σ g g P 0).2.2.2.2.1 hP

private theorem boundedDegree_6 (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeRename (f : σ → τ) (hP : Bounded g P) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem optionEquivLeftInProof {R : MvPolynomial (Option σ) ℤ} (hR : Bounded g R) :
    NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem algOfSizeAeval (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded g p) :
    AlgOfSize (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact boundedDegree_6 (boundedDegree_18 (by omega) (boundedDegreeMvPolynomial none))
      (boundedDegree_5 (boundedDegree_18 (by omega) (boundedDegreeRename some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem algOfSize_34 {w : σ → K} {g : ℕ} {x : K} (hx : QuotOfSize g w x) :
    AlgOfSize (g + 2) w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => hb0Impl ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact boundedDegree_18 (by omega) (boundedDegree_6 (boundedDegree_3 (boundedDegreeMvPolynomial none) (boundedDegreeRename some hb))
      (boundedDegree_5 (boundedDegree_18 (by omega) (boundedDegreeRename some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem aevalEqOptionEquivLeft_6 {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem mvPolynomialNeZero [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem mulEqAdd_10 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem mulIdentity_364 {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem subIdentity_84 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [mulIdentity_364 D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem polynomialNeAlgebraMap (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, mulEqAdd_10 D hx h0, h]

private theorem subEqAdd_10 {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem hstepPowBound_2 : TowerFactorials.LiftCondition_70 := by
  classical
  intro hcardToFinset a G G' hstepImpl M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := hstepImpl
  have hLe_48 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.powBoundInProof_6 hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.addLeMax 1 g).trans (hLe_48 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.addLeMax 2 g).trans (hLe_48 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.powBoundInProof_4 (hT.powBoundInProof_4 (hT.addLeMax 1 g))).trans (hLe_48 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have hNeInProof : ∀ {k : ℕ} {b : M}, AlgOfSize k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, hH0, -, boundedDegree_138⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at boundedDegree_138
    exact mvPolynomialNeZero hc hH0 boundedDegree_138
  set B : Set M := {b | AlgOfSize (g + 1) y b}
  have hCardinalIdentity : B.Finite := (hcardToFinset M γ (g + 1) y hy).1
  have hBallEqMemBallSelf : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, boundedDegree_18 (by omega) (boundedDegreeMvPolynomial none), by simp⟩
  obtain ⟨α, realInProof_99, tupleInProof⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) hCardinalIdentity ⟨0, hBallEqMemBallSelf⟩
  have hα0 : τ - α ≠ 0 := hNeInProof realInProof_99
  have hUMemO : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (tupleInProof b hb) zero_le'
  have hsub : ∀ b ∈ B, AlgOfSize (G' g) y (α - b) := by
    intro b hb
    have am := hT.algOfSizeNatAbs ⟨M, γ, y, hy⟩
    have hα' : AlgOfSize (G (g + 1)) y α := algOfSize_6 (by have := hT.add_memInProof (g + 1); omega) realInProof_99
    have hnb : AlgOfSize (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact algOfSize_6 hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | QuotOfSize g c s ∧ s ∈ O}
  have hFiniteOfEncardLeCoeIdentity : Q.Finite :=
    (hcardToFinset M (Option γ) (g + 2) c hc).1.subset fun s hs => algOfSize_34 hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (hCardinalIdentity.image _).union hFiniteOfEncardLeCoeIdentity
  have hTO : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact hUMemO b hb
    · exact hs.2
  obtain ⟨succAboveInProof_3, hAintInProof, -, hRD⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', algOfSize_6 hg1 realInProof_99, succAboveInProof_3.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs hSMemO => hTR s (Or.inr ⟨hs, hSMemO⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => hAintInProof _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => hAintInProof r hr) (Algebra.adjoin_le hTO)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨hIsIntegralEqAdjoinLeIntegral, integerInProof_27⟩ := hRD D fun j => hD (some j)
  have hAevalEqHmono : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    isIntegralInProof_3 (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have differentiableOnEqExp : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [subEqAdd_10 D hq (hNeInProof hb)]
    have hu := isIntegralInProof_3 (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((hAevalEqHmono q).mul hu).add
      ((isIntegralInProof_57 hle (integerInProof_27 _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have hValuationEqOne : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [mulIdentity_364 D (hNeInProof hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (isIntegralInProof_3 (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((hAevalEqHmono q).sub (differentiableOnEqExp b hb))
  have aevalEqEvalEval : ∀ p : MvPolynomial (Option γ) ℤ, Bounded g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have logHeightLeFinrank : aeval c p = P.eval τ := aevalEqOptionEquivLeft_6 c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [logHeightLeFinrank, h, Polynomial.eval_zero])
    have oneLeExpExp : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      algOfSize_6 (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [aevalEqOptionEquivLeft_6]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [logHeightLeFinrank]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have hMvPolynomialDistinct_3 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : AlgOfSize (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact algOfSize_6 hg2 (algOfSizeAeval y ((optionEquivLeftInProof hp).2 _))
    obtain ⟨hGenNeMulNeZero, hprodImpl⟩ := polynomialNeAlgebraMap D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact hNeInProof (oneLeExpExp β hβ))
    rw [hfac, mulEqAdd_10 D hMvPolynomialDistinct_3 hGenNeMulNeZero, hprodImpl, Multiset.map_map]
    refine (isIntegralInProof_57 hle (integerInProof_27 _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact differentiableOnEqExp β (oneLeExpExp β hβ)
  have hquot : ∀ s, QuotOfSize g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', hHpDistinct, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero hHpDistinct hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, subIdentity_84 D hp0 hHpDistinct]
    exact (aevalEqEvalEval p hp hp0).sub (aevalEqEvalEval p' hp' hHpDistinct)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (adjoinIsIntegral R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨isIntegralInProof_3 (hle hs), isIntegralInProof_57 hle (hIsIntegralEqAdjoinLeIntegral s hs)⟩
  refine ⟨isIntegralInProof_3 (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, hSMemO⟩
  · exact hValuationEqOne b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (isIntegralInProof_3 (hTR s (Or.inr ⟨hsq, hSMemO⟩))).mul (hquot s hsq)

end Arithmetic.TowerFactorials
