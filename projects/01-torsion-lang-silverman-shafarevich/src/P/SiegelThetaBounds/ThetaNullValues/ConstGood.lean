import P.SiegelThetaBounds.ThetaNullValues.OrdLogHeight
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open Matrix Complex NumberField
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
variable {g M : ℕ}

def SubmoduleEvalCondition (k : snocLast) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem existsHcExistsMax (M0 : 0 < M) (k : snocLast) [NumberField k] (c₀ : toLexInProof g M) (y : toLexInProof g M → k) (y1Impl : y c₀ = 1)
    (T₀ : Finset (toLexInProof g M)) (hT₀ : CardSubalgebraCondition T₀) (powerSeries : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (A0Impl : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (valuationLtOne_6 : IsAlgebraicValuationCondition O σ)
    (c₂ : toLexInProof g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, R1Impl k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : toLexInProof g M → Fin A) (c₁ : toLexInProof g M), R2Impl k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, SubmoduleEvalCondition k (y c / y c') A p) := by
  classical
  have : Nonempty (toLexInProof g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have y0Impl : y c' ≠ 0 := fun e => by simpa [e, y1Impl] using hc' c₀
  refine ⟨c', y0Impl, ?_⟩
  have hLogBound_4 : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [y1Impl]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (powerSeries c hc) y0Impl
  obtain ⟨u, hu⟩ : ∃ u : toLexInProof g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at hLogBound_4 mem u0 ⊢
  by_cases good : ∀ b : LtImpl g, ∃ c, MvPolynomialSubringCondition b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := existsInjInjective_3 M0 _ good
    obtain ⟨c₁, valuationBound⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, valuationLtOne_6, fun _ => rfl, un,
      mem, valuationBound⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := valuationBound c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [hLogBound_4]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (comapIffValuation_6 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, hAlgebraMapNeZero_2, isUnitInProof_122, valuationBound, ord⟩ := valuationIdentity_2 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases factorialBound : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := factorialBound
    exact .inr ⟨c, c0, pp, _, π, wp, isUnitInProof_122, (ha c c0).le.trans (pow_le_pow_right_of_le_one' isUnitInProof_122.le hc)⟩
  left
  push Not at factorialBound
  have pos : ∀ c, MvPolynomialSubringCondition b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (comapIffValuation_6 (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have singleIdentity : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, A0Impl⟩ else ⟨a c, factorialBound c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, A0Impl⟩ else ⟨a c, factorialBound c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, hAlgebraMapNeZero_2, isUnitInProof_122, valuationBound, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (singleIdentity c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (singleIdentity c c0).symm
  · exact (ha c c0).trans (congrArg _ (singleIdentity c c0).symm)

def gAImpl (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def constInProof (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (gAImpl q P ^ q * q)
def constInProof_2 (q P : ℕ) : ℕ := 3 * P * constInProof q P + gAImpl q P + P

theorem analyticAtEqEval {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (LatticeSubmoduleCondition : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ LatticeSubmoduleCondition (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem addPosCard : PowerSeriesSubIffCondition := by
  intro hC h1 h2 hJImpl hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, existsNumberFieldSubalgebra⟩ := existsNumberFieldSubalgebra hC hH h1 hJImpl hT lv
  obtain ⟨c2, addPos⟩ := addPos hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (toLexInProof g M) = q := ⟨_, rfl⟩
  have pAImpl : PbImpl (gAImpl q) := (((PbImpl.const 3).mul PbImpl.idImpl).mul (PbImpl.const _)).add (PbImpl.const 1)
  have filterIdentity : PbImpl (constInProof q) := ((PbImpl.const q).mul ((PbImpl.const _).mul (PbImpl.idImpl.mul (PbImpl.const q)))).add
    ((PbImpl.const q).mul ((pAImpl.pow q).mul (PbImpl.const q)))
  have pPImpl : PbImpl (constInProof_2 q) := ((((PbImpl.const 3).mul PbImpl.idImpl).mul filterIdentity).add pAImpl).add PbImpl.idImpl
  obtain ⟨c, hc⟩ := (filterIdentity.add (PbImpl.const 1)).mul (pPImpl.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 hinImpl n0 hy sumBound hden BinaryPolynomialImpl A0Impl AP hk hN hQ => or_iff_not_imp_left.2 fun evalEqOne => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (submoduleSpanInduction sumBound.1)).2.2.2.1 N).1 hden
  have hc' : ((constInProof q P : ℝ) + 1) * (constInProof_2 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomialImpl
  have PQ : P ≤ constInProof_2 q P := Nat.le_add_left _ _
  have subringInProof_12 : gAImpl q P ≤ constInProof_2 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ constInProof_2 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < gAImpl q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have submoduleInProof_24 : (0 : ℝ) ≤ (constInProof_2 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (constInProof_2 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ constInProof q P * (constInProof_2 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (constInProof_2 q P : ℝ) ^ c1 ≤ (constInProof_2 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ IsNoetherianRingIsAlgebraicCondition (Nat.le_add_right _ _)
  have t2 : (constInProof_2 q P : ℝ) ^ c2 ≤ (constInProof_2 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ IsNoetherianRingIsAlgebraicCondition (Nat.le_add_left _ _)
  have dimForAllData : ∀ c, y c ≠ 0 ↔ spanBound M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, matrixIdentity_3, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = matrixIdentity_3 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, matrixIdentity_3, matrixIdentity_3, matrixIdentity_3, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, powerSeries⟩ : ∃ T₀, CardSubalgebraCondition T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, degreeEqSum_2⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.aevalIdentity_3 τ hinImpl.1
    exact ⟨T, (degreeEqSum_2 T).1 hT, fun c hc => (dimForAllData c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := valuationIdentity_6 (ι := (toLexInProof g M × Finset (toLexInProof g M) × (k →+* ℂ) × toLexInProof g M) ⊕
      (toLexInProof g M × (toLexInProof g M → Fin (gAImpl q P)) × toLexInProof g M) ⊕ toLexInProof g M × toLexInProof g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R1Impl k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R2Impl k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => SubmoduleEvalCondition k (y i.2 / y i.1) (gAImpl q P) p))
    (Sum.elim (fun _ => Height.logHeight y / constInProof_2 q P + (constInProof_2 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / constInProof_2 q P + (constInProof_2 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / gAImpl q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, valuationLtOne_6, c₂, mv⟩ := hQ p hp
      obtain ⟨c', y0Impl, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := existsHcExistsMax (mPos_2 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ powerSeries _ p A1 pp pM O σ vp valuationLtOne_6 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), y0Impl, h⟩, ⟨.inr (.inl (c', a, c₁)), y0Impl, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((existsNumberFieldSubalgebra τ k c' _ 𝔥 N (constInProof_2 q P) v T φ c₁ s _ hinImpl ((dimForAllData c').1 (hs p hp).1) (yr c') sumBound hpr (BinaryPolynomialImpl.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => evalEqOne (sizeInProof_2 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((addPos τ k c' _ 𝔥 N (constInProof_2 q P) v (fun c => a c) c₁ s _ hinImpl ((dimForAllData c').1 (hs p hp).1) (yr c') sumBound hpr
          (BinaryPolynomialImpl.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (powerSeries c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans subringInProof_12) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => evalEqOne (sizeInProof_2 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (gAImpl q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have b1Impl : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (gAImpl q P ^ q * q) : ℕ) : ℝ) ≤ constInProof q P :=
    Nat.cast_le.2 (by unfold constInProof; gcongr)
  have b2Impl := mul_le_mul_of_nonneg_right b1Impl (add_nonneg (div_nonneg h0 (zero_le_one.trans IsNoetherianRingIsAlgebraicCondition)) submoduleInProof_24)
  have b3Impl := analyticAtEqEval (n := constInProof q P) h0 P0 (zero_lt_one.trans_le IsNoetherianRingIsAlgebraicCondition)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have b4Impl := analyticAtEqEval (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have pointSubmoduleLePow : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 A0Impl) (Nat.cast_le.2 AP)
  have phiInProof := div_nonneg h0 P0.le
  linarith
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
