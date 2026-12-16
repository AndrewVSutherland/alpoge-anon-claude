import P.SiegelThetaBounds.ThetaMapImages.LogHeightValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U.addCasesSym
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (IsAlgebraicValuationCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (ht submoduleInProof_3)
open MixedShimura.R (valuationSubringInProof)
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Height Module Classical
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ : ℕ}

theorem mapPowValuationSubring {k : snocLast} {x π : k} {A : ℕ} {O : ValuationSubring ℂ} (a : (O.comap (algebraMap k ℂ)).valuation π < 1)
    (b : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation π ^ A) : MatrixMvPolynomialCondition_3 k x A O :=
  ⟨π, (comapIffValuation_6 _ _ _).1 a, by rwa [← map_pow, finrankLeDegree, map_pow, map_pow] at b⟩
def valuationSubringInProof_4 {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) : valuationSubringInProof := fun O =>
  ∃ π : ℂ, O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
section
variable (loc : MixedShimura.R.FrameConditionCondition) (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (z : IsIntegralSubgroupCondition C ζ) (G : subalgebraInProof_8 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (inlInr_2 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ subringInProof_15 G.x) (constantCoeffEqAdd : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p₀))
  (E : submoduleSubmoduleZMod (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc wt z inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E
theorem addPos (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, DepCondition Ψ N e a t → ∀ y (k₀ k : snocLast) [NumberField k₀] [NumberField k] (η : ℝ) (s : valuationSubringInProof)
    (pt : subringInProof_12 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : snocLast) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → PostCarrier k₀ (submoduleResidueField C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 inlInr_2 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨constantCoeffEqAdd o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k₀ k _ _ η s pt g d A A' B hy hValuePos_3 l₀ n0 hp h0 hb hd A0Impl hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π valuationInProof_88 isUnitInProof_122 mem supportLeLog ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y) := fun o => by
    rw [algebraMapInProof_2 pt (natCast_mem _ _) (G.aMembership o), padicValNatIdentity, hp]
  obtain ⟨T, hT, powerSeries⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 y hy
  replace powerSeries : ∀ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 powerSeries c h) n0
  have hMulEqMemInsert : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (constantCoeffEqAdd _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (powerSeries c h) ((vb (some c)).symm.trans (by rw [q, valueEqZero_2]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, S2Impl⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (hMulEqMemInsert c b), vb, map_mul, valuationInProof_88 p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((supportLeLog p₁ h₁ T hT).trans_lt (isUnitInProof_122 p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (hMulEqMemInsert c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, hMulEqMemInsert c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, valuationSubringInProof_3, rk⟩ := kLeFinrank_2 k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [mvPolynomialInProof_8, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using valuationSubringInProof_3 ()
  have finsuppStrictBound : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have valuationLePow_2 : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have hSubmoduleMatrixEqPos : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have submoduleInProof_51 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c := fun T => by simp [hSubmoduleMatrixEqPos]
  obtain ⟨H, logInProof_5⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [logInProof_5]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    logInProof_5 ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have hPowEqPolynomial_2 : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := heightLeMul (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine PostCarrier.instLogDetMax_2 wt (factorialBound wt (l₀.trans le) rk A0Impl finsuppStrictBound (logInProof_5 ▸ hz)) (.ackMembership wt ?_)
  obtain ⟨y', yz, hOrd_3, hOrd_4, hLogBound_4, -, hTow_2, hTow, hallImpl⟩ := imLmEqReLm E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : RelativeInequalityAt (elimCond E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [hOrd_3, hSubmoduleMatrixEqPos]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [hLogBound_4, hSubmoduleMatrixEqPos]; rfl⟩⟩
  obtain ⟨σ, spanUniv_3⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, hTow]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have addBound := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨elimCond E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    heightLogHeight (hallImpl (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (heightBound_4 _ _).trans (by linarith [hPowEqPolynomial_2 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(heightBound_4 _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (heightBound_4 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), hPowEqPolynomial_2 (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P MvPolynomialBallCondition => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [hLogBound_4, yz, hTow_2, if_pos h, mul_div_cancel₀ _ finsuppStrictBound]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [spanUniv_3 _ (i₁ (tow.2.1 i)), yz, hTow, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ finsuppStrictBound)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) finrankStrictBound_2.le)
    rw [logInProof_5]; push_cast; ring
  · simp only [hOrd_4, hLogBound_4, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 powerSeries ((submoduleInProof_51 T).symm.trans (congrArg Subtype.val q))
  · have := mvPolynomialIdentity_3 pt (fun ψ : ↥(insert 0 Ψ) => aMembership_6 (hΨ _ ψ.2)) F
    rw [q, valueEqZero_2] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (spanUniv_3 _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [spanUniv_3 _ (constantCoeffEqAdd o), hf _ (.inl (constantCoeffEqAdd o)), vb]
    cases o <;> simp [hOrd_3, hLogBound_4, hSubmoduleMatrixEqPos]
  have w1Impl := (valuationLePow_2 p b).ge.trans_lt (isUnitInProof_122 p b)
  have mvPolynomialEqEval_2 : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuationLePow_2 p b]
  obtain ⟨ϖ, -, hPowDistinctFinrankBound, valuationBound, primrecSucc⟩ := valuationIdentity_2 _ finsuppStrictBound ((comapIffValuation_6 (algebraMap k' ℂ) p w).2 w1Impl)
  obtain ⟨i, hi⟩ := primrecSucc w ((p.valuation_le_one_iff _).1 w1Impl.le) finsuppStrictBound
  refine ⟨hallImpl (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 w1Impl.le)
    (hSubmoduleMatrixEqPos none ▸ SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow _ z.1) (fun _ => ?_) (fun _ c => hSubmoduleMatrixEqPos (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [spanUniv_3 _ (i₁ q), yz, ← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow]; exact mvPolynomialEqEval_2 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((comapIffValuation_6 _ _ _).2 w1Impl).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (mapPowValuationSubring hPowDistinctFinrankBound
      (hi.trans_le (pow_le_pow_right_of_le_one' hPowDistinctFinrankBound.le (by omega)))), hPowDistinctFinrankBound, valuationBound, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, submoduleInProof_51, IntermediateField.coe_pow, map_div₀, map_pow, S2Impl p b, valuationLePow_2 p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, submoduleInProof_51, map_div₀]
      exact div_le_one_of_le₀ ((supportLeLog p b T q).trans_eq (valuationLePow_2 p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, valueEqZero_2, map_zero]; exact zero_le
    · exact (mvPolynomialEqEval_2 _ q).trans_le (pow_le_one' w1Impl.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, mvPolynomialEqEval_2 _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

theorem valuationLtPow (tow : ∀ a, ∃ t : Fin G.n → G.K, DepCondition Ψ N e a t) : ∃ c : ℕ, ∀ y (k : snocLast) [NumberField k] η (P : ℕ) (s : valuationSubringInProof) (pt : subringInProof_12 G.x →+* ℂ),
    C.subalgebraInProof k y → 0 ≤ η → (∀ c, CoeffWeightedHomogeneousComponent η (totalDegreeEqAeval (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1) →
    PostCarrier k (submoduleResidueField C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl hclImpl using addPos (m₀ := m₀) loc wt z G inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E
  obtain ⟨a, a0, ho, -, detIdentity_2⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have totalDegreeGt : ∀ i, G.x i ∈ subringInProof_12 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.mNePolynomial i
    have := mul_mem (subringMembership_4 G.ξ (G.M : ℚ)⁻¹) (h ▸ aevalMemAdjoin (subringInProof_12 G.ξ) (aMembershipSubringMembershipMem _) f : (G.M : G.K) * G.x i ∈ subringInProof_12 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have IsAlgebraicCoeffCondition : ∀ b : F, b.1 ∈ subringInProof_12 G.x ∧ b.1 ∈ subringInProof_12 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨aMembership_6 (hΨ _ h), subringBound_11 totalDegreeGt (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.aMembership o, aMembershipSubringMembershipMem _ o⟩
  obtain ⟨M, M0, hM⟩ := mulPos_2 (ι := F) Finset.univ (subringInProof_15 G.ξ) fun b => subringPos_2 (IsAlgebraicCoeffCondition b).2
  obtain ⟨q, Y, hq, rtImpl⟩ := evalEqZero_16 fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g₁, hg₁⟩ := hrtImpl hq.1
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  have pd := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const d
  have subringInProof_22 : ∀ {n d}, SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl n → SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl d → SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl fun P => gAImpl (n P) (d P) P := fun n d =>
    (((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const 2).mul .idImpl).mul (n.mul d)).add (.const 1)
  have pAImpl := subringInProof_22 (.const Ψ.card) (pd.mul (.const g))
  have pr := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const m).mul ((pr.mul (pAImpl.add (.const 1))).mul (.const g))).add (pd.mul pAImpl)).add
    (pr.mul pAImpl)).add (subringInProof_22 (pAImpl.pow Ψ.card) ((pd.mul pAImpl).mul (.const g)))).add ((pAImpl.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k _ η P s pt hinImpl hValuePos_3 hs BinaryPolynomialImpl n0 hp h0 hQ => ?_⟩
  replace hc := (hc P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace rtImpl : ∀ b : F, q.eval₂ (mvPolynomialInProof_8 fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := SubringClassBasTheory.valuationEqOne_18 pt G.aMembership (mul_mem (natCast_mem _ M) (IsAlgebraicCoeffCondition b).1) (rtImpl b)
    rwa [funext hp, algebraMapInProof_2 pt (natCast_mem _ M) (IsAlgebraicCoeffCondition b).1, padicValNatIdentity] at this
  obtain ⟨k₀, _, l₀, aevalIdentity_14, r₀⟩ := detIdentity_2 k
  have hPowIdentity_18 : ∀ o : Option _, o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨aevalIdentity_14, fun c => l₀ (hinImpl.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := kLeFinrank_2 k₀ hq.1 hPowIdentity_18 rtImpl
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : snocLast) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ coreInProof_2] at i
    have wittVector : IsOpenAnalyticOnNhdCondition M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (finrankStrictBound_2 (k := k')).le
    have d1 := mul_nonneg d0 hValuePos_3
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 hValuePos_3
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (hPowIdentity_18 o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(heightLeFinrank_5 _ (one_mem _) one_ne_zero (isIntegralOneNumberField.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((evalIdentity_102 (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact rtImpl ⟨b, (hF b).2 h⟩)))
    have primrecGtUnpair := heightLeFinrank_5 (M : k') (one_mem _) one_ne_zero (isIntegralOneNumberField.mono M.cast_nonneg) (by simpa using wittVector)
    have u4 := heightBound_4 (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have pairIdentity : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have b1Impl := mulMemOfReal (n := Ψ.card) (d := d * g) hValuePos_3 BinaryPolynomialImpl (A := gAImpl _ _ P) rfl
  have A0Impl : 0 < gAImpl Ψ.card (d * g) P := Nat.succ_pos _
  generalize gAImpl Ψ.card (d * g) P = A at hc b1Impl A0Impl
  have b2Impl := mulMemOfReal (n := A ^ Ψ.card) (d := d * A * g) hValuePos_3 BinaryPolynomialImpl (A := gAImpl _ _ P) rfl
  have A1 : 0 < gAImpl (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize gAImpl (A ^ Ψ.card) (d * A * g) P = A' at hc b2Impl A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (PostCarrier.instLogDetMax_2 wt (submoduleGtValuation wt (Nat.mul_pos M0 G.pos)) (PostCarrier.instLogDetMax_2 wt (R := fun O => ∃ ψ, MatrixMvPolynomialCondition_3 k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (prodLeProdPowLePowLeftLe ((wt k).1 Ψ Finset.univ (fun ψ => MatrixMvPolynomialCondition_3 k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => factorialBound wt (l₀.trans l₁) r₁ A0Impl (pairIdentity ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using b1Impl))
    ((PostCarrier.mvPolynomialNeAeval_2 wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using b2Impl)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, supportLeLog⟩ := hQ O b
    have wp := (comapIffValuation_6 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, isUnitInProof_122, valuationBound, primrecSucc⟩ := valuationIdentity_2 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => primrecSucc (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (aMemO.1 (subringIffIsIntegralElem.2 ⟨q, hq.1, rtImpl ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow O z.1, mem⟩))
      rwa [map_mul, SubringClassBasTheory.isUnitInProof_7 (dvd_mul_right _ _) (mvPolynomialIdentity nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (pairIdentity ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, mapPowValuationSubring isUnitInProof_122 ((hj ψ).trans_le (pow_le_pow_right_of_le_one' isUnitInProof_122.le c))⟩⟩,
      π, SubringClassBasTheory.isUnitInProof_7 (dvd_mul_left _ _) (mvPolynomialIdentity nd), (comapIffValuation_6 _ O π).1 isUnitInProof_122, mem, fun T h => (finrankLeDegree _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (hinImpl.2.2.2 c c₀))⟩ π).1 (valuationBound _ ((comapIffValuation_6 _ O _).2 (supportLeLog T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, mapDomainEqDegree⟩ := tow (ex a)
    have := hc₁ t mapDomainEqDegree.2.1
    exact (hclImpl t _ mapDomainEqDegree y k k₁ η _ pt g _ A A' B hinImpl.1 hValuePos_3 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono hValuePos_3 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.MixedShimura.R.spanBound_4 (mvPolynomialMemP : CardAlgebraicIndependentCondition) (eqn : SubringMvPolynomialCondition_3) (mono : CharZeroIsAlgClosedCondition_32) : MixedShimura.R.SubmoduleConditionTorsionPoints := by
  intro wt hh loc D C ζ z m₀
  choose Ψ N e h inlInr_2 e0 hΨ constantCoeffEqAdd tow h0 nz using existsMvPolynomialIdeal mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen evalEqFderiv using fun c₀ => mvPolynomialEqRange mvPolynomialMemP z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → subalgebraMvPolynomial C (totalDegreeEqAeval (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × subalgebraInProof_8 (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ subalgebraMvPolynomial C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, p3Impl⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun p3Impl c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (submoduleSubmoduleZMod (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => valuationLtPow (m := m) (m₀ := m₀) loc wt z i.1.2 (inlInr_2 _) (e0 _) (hΨ _) (constantCoeffEqAdd _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3 + 1)).mul (((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3 + 1)).mul .idImpl).pow c)
  refine ⟨m, d + c, fun y y' k _ ξ P pxImpl _ BinaryPolynomialImpl => ?_⟩
  have hinImpl := pxImpl.1
  have hs := fun c₀ c => factorialInProof_85 hh pxImpl c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hValuePos_3 := valueNonneg_97 ξ
  generalize ht ξ = η at hs hValuePos_3 ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : PostCarrier k (submoduleResidueField C ζ m₀ m (d + c) B η k y) B (η / P + B) (notInPrime C y) from
    let ⟨F, f1, f2, f3Impl⟩ := key; ⟨F, f1, prodLeProdPowLePowLeftLe f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, f3Impl⟩
  refine (PostCarrier.mvPolynomialNeAeval_2 wt (W := submoduleResidueField C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, a1, a2, pt, a3⟩ := evalEqFderiv c₀ _ ⟨y, hinImpl.1, n0, rfl⟩
    have o : subalgebraMvPolynomial C fun c => G.j (G.ξ (some c)) := (off c₀ y hinImpl.1 n0).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, valueEqZero_2]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η _ _ pt hinImpl hValuePos_3 (hs c₀) (BinaryPolynomialImpl.trans PP) n0 a3
      (nz G pt (by rwa [funext a3])) fun p b => b.2).mono (fun _ h => h.mono hValuePos_3 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg hValuePos_3 P0.le]

end PureShimura.H.U.addCasesSym
