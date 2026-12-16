import P.MumfordTateHeights.EffectiveLieBounds.MvPolynomialGt
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def SubmoduleUnivCondition (M : ℕ) (T : Pt (g + r)) (O : ValuationSubring ℂ) (c : Ox r → toLexInProof g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def isIntegrallyClosedMvPolynomial {M : ℕ} (c : Ox r → toLexInProof g M) (m : PrimrecConstCondition r) : elimAddCases g r M × elimAddCases g r M := ((some m, c (some m)), (none, c none))
def subalgebraInProof_7 (M : ℕ) (T : Pt (g + r)) (k : snocLast) (c : Ox r → toLexInProof g M) (a : PrimrecConstCondition r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ ValuationCondition_3 M T O ∧ SubmoduleUnivCondition M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (rtImpl (co M T) (isIntegrallyClosedMvPolynomial c m)) = O.valuation (π : ℂ) ^ a m
def kkImpl (a : PrimrecConstCondition r → ℤ) : subalgebraInProof_3 r ℚ := (subalgebraInProof_77 a).map Int.cast

theorem mvPolynomialInProof_381 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem sumEqProd_6 {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem notValuationLeAntisymm {M : ℕ} {T : Pt (g + r)} {O : ValuationSubring ℂ} {c : Ox r → toLexInProof g M} (b : SubmoduleUnivCondition M T O c) {a : PrimrecConstCondition r → ℤ}
    {γ : O.ValueGroup} (hValuePos_30 : γ ≠ 0) (h : ∀ m, O.valuation (rtImpl (co M T) (isIntegrallyClosedMvPolynomial c m)) = γ ^ a m) {𝔲 : Sub r} {κ : subalgebraInProof_3 r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, idealSpan_2 κ m = a m) : ¬ DimFinrankCondition M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← sumEqProd_6 hValuePos_30]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem valuationIdentity_110 (k : snocLast) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := GaloisOrbitLemmas.CardBallCondition.valuationIdentity_2 (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((GaloisOrbitLemmas.CardBallCondition.comapIffValuation_6 _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((GaloisOrbitLemmas.CardBallCondition.finrankLeDegree _ O _ _).1 e.le) ((GaloisOrbitLemmas.CardBallCondition.finrankLeDegree _ O _ _).1 e.ge)
  refine ⟨π, (GaloisOrbitLemmas.CardBallCondition.comapIffValuation_6 _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem idealSpanIdentity_22 (a : PrimrecConstCondition r → ℤ) (m : PrimrecConstCondition r) : idealSpan_2 ((2 : ℚ)⁻¹ • kkImpl a) m = a m := by
  have : kkImpl a = subalgebraInProof_77 fun m => (a m : ℚ) := by ext i j; simp [kkImpl, subalgebraInProof_77, apply_ite (Int.cast : ℤ → ℚ)]
  rw [idealSpan_2, smul_mulVec, dotProduct_smul, this, subalgebraEqMul_2, smul_eq_mul]
  ring
theorem submoduleSpanInProof_23 (a : PrimrecConstCondition r → ℤ) : IsSymmSubCondition (Submodule.span ℚ {kkImpl a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((subalgebraIsSymm a).map _).smul c
theorem submoduleSpanInProof_22 {a : PrimrecConstCondition r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : SubmoduleSpanCondition (Submodule.span ℚ {kkImpl a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, subalgebraInProof_77 a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [subalgebraInProof_77, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem subringEqSupport {𝔩 : Lie (g + r)} {N : ℕ} (h : SubmoduleSpanCondition 𝔩.toSubmodule N) : TotalDegreeCondition 𝔩 N := ⟨1, ThetaGaloisOrbits.G.baseVarInProof_6, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [derivationInProof])⟩⟩)⟩
theorem elimIdentity_117 (E : Ext) (M : ℕ) (a : PrimrecConstCondition r → ℤ) {X : Pt (g + r)} (hX : X ∈ detEqUniv g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, rtImpl (co M X₁) i = rtImpl (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := xIdentity_121 h
  have e : matrixInProof_23 ℂ (kkImpl a) = subalgebraInProof_77 fun m => (a m : ℂ) := by ext i j; simp [kkImpl, subalgebraInProof_77, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + distBound_6 g (w • matrixInProof_23 ℂ (kkImpl a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, distBoundEqMul E M hX ((subalgebraIsSymm _).smul w), mulIdentity_196, ← powEqMul_4]
    congr 2
    cases o
    · simp [valueEqZero_247]
    · rw [subalgebraEqMul_3]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [rtImpl, rtImpl, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (submoduleSpanInProof_23 a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (submoduleMatrixMembership (Submodule.mem_span_singleton_self _)), rfl⟩

theorem submoduleGtSubalgebra (E : Ext) (h0 : submoduleField) (wt : kroneckerMapTraceEnd) {M n q : ℕ} {A W : ℝ} (A0Impl : 0 < A) (submoduleInProof_24 : 0 ≤ W)
    (hq : Fintype.card (elimAddCases g r M) ^ 2 ≤ q) {T T' : Pt (g + r)} {k : snocLast} [NumberField k] {y y'} (hT : MvPolynomialAevalCondition M T k y)
    (hT' : MvPolynomialAevalCondition M T' k y') (c : Ox r → toLexInProof g M) {a : PrimrecConstCondition r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) T, ∀ T₁' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) T',
      ∀ (K : snocLast) [NumberField K] z z', MvPolynomialAevalCondition M T₁ K z → MvPolynomialAevalCondition M T₁' K z' →
      submoduleInProof_3 K (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T₁)) (rtImpl (co M T₁')) O ∧ ValuationCondition_3 M T₁' O ∧ ¬ DimFinrankCondition M ⊥ T₁' O) (ht z / A + W)) :
    submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ subalgebraInProof_7 M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have y0Impl := valueNonneg_2 y
  refine submoduleInProof_181 (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, hAlgebraMapNeZero_2, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have analyticAtGtPolynomial : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : rtImpl (co M T') (isIntegrallyClosedMvPolynomial c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => hAlgebraMapNeZero_2 (Subtype.ext x)) this.symm
  obtain ⟨η, hValuePos_3, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (rtImpl (co M T') (isIntegrallyClosedMvPolynomial c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := xIdentity_121 (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), valueNeZero _, by rw [← powEqMul_4, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := elimIdentity_117 E M a hT'.1 hValuePos_3
  obtain ⟨S, cS, idealMvPowerSeries_4⟩ := aevalIdentity_13 a1 (rtImpl (co M T) (isIntegrallyClosedMvPolynomial c m₁))⁻¹
  have mulIdentityNBound : ∀ (σ : ℂ ≃+* ℂ) x, (rtImpl (co M T') = fun i => σ (rtImpl (co M T) i)) → σ x = η →
      x ^ a m₁ = (rtImpl (co M T) (isIntegrallyClosedMvPolynomial c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine prodLeProdPowLePowLeftLe (submoduleCard_10 wt S (fun x O => subalgebraInProof_7 M T' k c a O ∧ ∃ σ, IsAlgebraicValuationCondition O σ ∧
    (rtImpl (co M T') = fun i => σ (rtImpl (co M T) i)) ∧ σ x = η) (fun x _ => submoduleInProof_181 (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, idealMvPowerSeries_4 _ (mulIdentityNBound σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (analyticAtGtPolynomial m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := mulIdentityNBound σ₂ x e₂ x₂
  have mk : ∀ i, rtImpl (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, rtImpl (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := finiteDimensionalLeFinrank_4 k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := finiteDimensionalLeFinrank_4 K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := existsNumberFieldFinrank K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := elimIdentity_117 E M a hT.1 (η := x) fun e => hValuePos_3 (by rw [← x₂, e, map_zero])
  have w1Impl := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine prodLeProdPowLePowLeftLe (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (analyticAtGtPolynomial m₁))) (analyticAtGtPolynomial m₁)).trans_eq (by ring))) w1Impl) ?_ ?_
  · rintro O ⟨⟨-, valuationLtOne, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := mvPolynomialInProof_381 a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using valuationLtOne s,
      notValuationLeAntisymm (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [idealSpan_2]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [isIntegrallyClosedMvPolynomial, ← mul_zpow, one]
  · have hx' : aevalIdentity_26 x ≤ ht y := (natAbsInProof_3 h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, aevalIdentityEqNatAbs h0 k (mk _), ← hT.2.2]; simpa using aevalIdentityBound_3 h0 y _)
    have differentiableOnIdentity : ∀ o : Ox r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, analyticAtGtPolynomial m]
    have s : ∑ i : elimAddCases g r M × elimAddCases g r M, aevalIdentity_26 (rtImpl (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (aevalIdentity_26 (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (monoLeRfl_2 h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [aevalIdentityEqNatAbs h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (aevalIdentityNonneg_2 h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (differentiableOnIdentity _) (differentiableOnIdentity _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← logIdentity_2 h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [logIdentity_2 h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) A0Impl.le)
      (le_mul_of_one_le_left submoduleInProof_24 (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem addBound_387 {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (A0Impl : 0 < A) (SubmoduleMatrixCondition_2 : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 A0Impl.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem supportedBoundInl (E : Ext) (h0 : submoduleField) : ThetaGaloisOrbits.LieConditionCondition_2 := by
  intro lw wt zilberPinkHeightsIdentity _ submoduleInProof_8 _ _ _ hCardBound_3 _ rc g
  refine supportedBound (dvdMulRightDvdMulLeftGt (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, valuationLtOne, -⟩ := l.2.1 g (.inl rfl)
  replace submoduleInProof_8 := submoduleInProof_8 g r M _ _ valuationLtOne
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have morGt_2 := (((PrImpl.const 3).mul ((PrImpl.const q).pow 2)).mul PrImpl.idImpl).add PrImpl.starIdentity
  have completionInProof_5 := (((PrImpl.const (Fintype.card (Ox r → toLexInProof g M))).mul (((PrImpl.starIdentity.mul morGt_2).add PrImpl.ackMembership).pow (Fintype.card (PrimrecConstCondition r)))).mul
    (morGt_2.mul ((morGt_2.mul morGt_2).mul (PrImpl.ackMembership.add ((PrImpl.const q).mul (PrImpl.starIdentity.mul morGt_2)))))).add PrImpl.ackMembership
  have pW := (((PrImpl.const 3).mul PrImpl.idImpl).mul completionInProof_5).pow cc
  obtain ⟨c, hc⟩ := ((pW.add (completionInProof_5.mul pW)).add (PrImpl.const M)).add ((PrImpl.const 3).mul morGt_2)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, n2Impl⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc n2Impl
  have subfieldInProof_4 : 0 ≤ F := (Nat.cast_nonneg n).trans n2Impl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℝ, Fintype.card (Ox r → toLexInProof g M) * (2 * F + 1) ^ Fintype.card (PrimrecConstCondition r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [hZImpl] at hc
  have SubmoduleMatrixCondition_2 : 1 ≤ Z := hZImpl ▸ le_add_of_nonneg_left (by positivity)
  have BallEncardCondition : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ BallEncardCondition
  have submoduleInProof_24 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc submoduleInProof_24
  have insertUniv : 0 ≤ Z * W := by positivity
  have hCastNonnegIdentity_6 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have y0Impl := valueNonneg_2 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧
      (ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : PrimrecConstCondition r → ℤ) O, (∀ m, |a m| ≤ n) → subalgebraInProof_7 M T' k c a O → Q O → detNeAlgebraMap g (Submodule.span ℚ {kkImpl a}) ≤ lieInProof_2 𝔲 T' →
        ∀ T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) T, ∀ T₁' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (Submodule.span ℚ {kkImpl a})) T',
        ∀ (K : snocLast) [NumberField K] z z', MvPolynomialAevalCondition M T₁ K z → MvPolynomialAevalCondition M T₁' K z' → submoduleInProof_3 K (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T₁))
          (rtImpl (co M T₁')) O ∧ ValuationCondition_3 M T₁' O ∧ ¬ DimFinrankCondition M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ ValuationCondition_3 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q w1Impl H
    refine submoduleInProof_181 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := heightIdentity_5 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have w2Impl := submoduleCard_10 (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => prodLeProdPowLePowLeftLe ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (aevalIdentityEqHeight h0 k (y' i) ▸ aevalIdentityBound_3 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have submoduleExpSym := submoduleCard_10 (Q := fun O => ∃ c, ∃ a : PrimrecConstCondition r → ℤ, (∀ m, |a m| ≤ n) ∧ NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ subalgebraInProof_7 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : PrimrecConstCondition r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => NotInPrimeSubalgebraCondition (rtImpl (co M T)) (rtImpl (co M T')) O ∧ subalgebraInProof_7 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => submoduleInProof_181 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine prodLeProdPowLePowLeftLe (submoduleGtSubalgebra E h0 wt (by linarith) submoduleInProof_24 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨b1Impl, b2Impl, b3Impl, -, π, b4Impl, pointSubmoduleLePow, phiInProof⟩ := b
        obtain ⟨_, s, rfl⟩ := (isUnitIff E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (OptimalSubvarieties.subDep T').smul_mem (t * 2) (zilberPinkHeightsIdentity g M l r T' k y' O π p.1 _ p.2 hT' b1Impl b2Impl b4Impl pointSubmoduleLePow
          (((subalgebraIsSymm p.2).map _).smul _) b3Impl fun o => ⟨idealSpanIdentity_22 p.2 o, phiInProof o⟩)
        rw [mulIdentity_42 _ _ _ _ _ E.matrixIdentity_5.1, smul_smul] at this
        exact le_sup_left (b := detNeAlgebraMap g 𝔲) (by simpa [kkImpl] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine prodLeProdPowLePowLeftLe (submoduleInProof_236 wt M0 (submoduleInProof_114 wt w1Impl (submoduleInProof_114 wt (prodLeProdPowLePowLeftLe w2Impl (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (valueNonneg_2 y') (Nat.cast_nonneg n)))) submoduleExpSym fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (addBound_387 y0Impl (by linarith) SubmoduleMatrixCondition_2 q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, genIdentity, hQ⟩, valuationInProof_88⟩
      refine or_iff_not_imp_left.2 fun oneLtValuation => or_iff_not_imp_left.2 fun closedBallMembership => ?_
      obtain ⟨π, isUnitInProof_122, hAlgebraMapNeZero_2, primrecSucc⟩ := valuationIdentity_110 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => hAlgebraMapNeZero_2 (Subtype.ext x)
      have toAffinePoint : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (submoduleInProof_8.off T' hT'.1).2 o
          have : Nonempty (toLexInProof g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using toAffinePoint
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => primrecSucc (y' (isIntegrallyClosedMvPolynomial s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => closedBallMembership ⟨_, ne none (some m), π, isUnitInProof_122, ?_⟩,
        le_of_not_gt fun x => closedBallMembership ⟨_, ne (some m) none, π, isUnitInProof_122, ?_⟩⟩, mv, ⟨valuationInProof_88, genIdentity, hs, fun z => oneLtValuation ⟨mv, ⟨genIdentity,
          notValuationLeAntisymm hs v0 ha' (zero_mem _) fun m => by simp [idealSpan_2, z]⟩, hQ⟩, π, isUnitInProof_122, hAlgebraMapNeZero_2, ha'⟩, hQ⟩
      · rw [hT'.2.2, rtImpl, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) isUnitInProof_122.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) isUnitInProof_122.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← hZImpl]
      push_cast
      calc _ ≤ Fintype.card (Ox r → toLexInProof g M) * (2 * F + 1) ^ Fintype.card (PrimrecConstCondition r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => prodLeProdPowLePowLeftLe (key (fun _ => True) (prodLeProdPowLePowLeftLe (r1.resolve_right fun x => nb
      (candLe x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun subringInProof_24 => key _ (r2.resolve_right fun x => subringInProof_24
      (subInProof_107 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (submoduleMemSup hu (submoduleSpanInProof_23 a)) p p').1.resolve_right fun x => nb (candLe
      (lieTCondition E hCardBound_3 hu (submoduleSpanInProof_23 a) (submoduleSpanInProof_22 ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : kkImpl a ∈ 𝔲 := by_contra fun mulIdentity_16 => subringInProof_24 ⟨_, (((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (submoduleSpanInProof_23 a)).2.1,
    fun X x => ⟨x.1, integralBoundBound_2 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := polynomialEqEval E hT'.1 (S := matrixInProof_23 ℂ (kkImpl a)) (((subalgebraIsSymm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (integralBoundIffSubmoduleMatrix E).1 (sub ⟨x, (integralBoundIffSubmoduleMatrix E).2 ⟨_, submoduleMatrixMembership (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, bIdentity_2 _ _ _ _ _ _ _ _ E.matrixIdentity_5.1] at e'
      exact mulIdentity_16 (aMemU (e'.2.2.2 ▸ s)),
    subringEqSupport ((toSubmoduleInProof_4 E (submoduleSpanInProof_23 a)).2 _ (wordInProof (submoduleSpanInProof_22 ha) (Nat.le_add_right _ _)))⟩
  have l2Impl := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, b3Impl, -, π, -, pointSubmoduleLePow, phiInProof⟩ := b
  have no := hQ.resolve_right (notValuationLeAntisymm b3Impl ((map_ne_zero _).2 fun x => pointSubmoduleLePow (Subtype.ext x)) phiInProof (𝔲.smul_mem _ hk) (idealSpanIdentity_22 a))
  exact prodLeProdPowLePowLeftLe ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => subringInProof_24 (nilToSubmodule E hu l2Impl (submoduleSpanInProof_22 ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (submoduleSubmoduleMembership_2 E (fun γ h => ((submoduleInProof_8.mem γ).1 h).1) hT'.1
      ⟨w.1, integralBoundBound_2 (matrixBound_15 E l2Impl) w.2⟩ ⟨w'.1, integralBoundBound_2 (matrixBound_15 E l2Impl) w'.2⟩ o)⟩) le_rfl
end OptimalSubvarieties.EffectiveLieBounds
