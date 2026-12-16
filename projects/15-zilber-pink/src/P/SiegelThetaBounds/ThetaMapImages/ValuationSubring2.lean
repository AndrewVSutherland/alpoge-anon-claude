import P.SiegelThetaBounds.ThetaMapImages.IsNoetherianRingIsAlgebraicCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Classical
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ : ℕ}

theorem logLePow_3 (hB : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2) {k : snocLast} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (A0Impl : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, SubmoduleEvalCondition k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 A0Impl)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def valuationSubringInProof_4 {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : FrameConditionCondition) (hB : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2) (hH : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) (z : IsIntegralSubgroupCondition C ζ) (aevalIff_3 : ExpSymCharZeroCondition C) (G : subalgebraInProof_8 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (inlInr_2 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ subringInProof_15 G.x) (constantCoeffEqAdd : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p₀))
  (E : submoduleSubmoduleZMod (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z aevalIff_3 inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E
theorem addPos (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, DepCondition Ψ N e a t → ∀ y (k : snocLast) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : subringInProof_12 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : snocLast) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → PostCarrier (submoduleResidueField C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 aevalIff_3 inlInr_2 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨constantCoeffEqAdd o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy hValuePos_3 sumBound hpr n0 hp h0 hb hd A0Impl hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp valuationInProof_88 isUnitInProof_122 mem supportLeLog ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y) := fun o => by
    rw [algebraMapInProof_2 pt (natCast_mem _ _) (G.aMembership o), padicValNatIdentity, hp]
  obtain ⟨T, hT, powerSeries⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 y hy
  replace powerSeries : ∀ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 powerSeries c h) n0
  have hMulEqMemInsert : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (constantCoeffEqAdd _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (powerSeries c h) ((vb (some c)).symm.trans (by rw [q, valueEqZero_2]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, S2Impl⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have valuationLePow_2 : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have hSubmoduleMatrixEqPos : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have submoduleInProof_51 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c := fun T => by simp [hSubmoduleMatrixEqPos]
  obtain ⟨H, logInProof_5⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [logInProof_5]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [logInProof_5, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have hPowEqPolynomial_2 : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := heightLeMul (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine PostCarrier.instLogDetMax_2 (SubmoduleEvalCondition k' w A') (by positivity) le_rfl (fun s h => logLePow_3 hB A0Impl (logInProof_5 ▸ hz) finsuppStrictBound s fun p b => (h p b).2) fun s' _ h => .ackMembership ?_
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
  refine ⟨elimCond E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (heightLeMul_2 hH (hallImpl (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (heightBound_4 _ _).trans (by linarith [hPowEqPolynomial_2 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(heightBound_4 _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (heightBound_4 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), hPowEqPolynomial_2 (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P MvPolynomialBallCondition => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [hLogBound_4, yz, hTow_2, if_pos h, mul_div_cancel₀ _ finsuppStrictBound]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      sumBound hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [spanUniv_3 _ (i₁ (tow.2.1 i)), yz, hTow, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ finsuppStrictBound)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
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
  obtain ⟨b, nb⟩ := h p b
  have wp := (comapIffValuation_6 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have w1Impl := (valuationLePow_2 p b).ge.trans_lt (isUnitInProof_122 p b)
  have mvPolynomialEqEval_2 : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, valuationLePow_2 p b]
  obtain ⟨ϖ, -, hPowDistinctFinrankBound, valuationBound, primrecSucc⟩ := valuationIdentity_2 _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := primrecSucc w (((O p).valuation_le_one_iff _).1 w1Impl.le) finsuppStrictBound
  refine ⟨pp p b, wp, hallImpl (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 w1Impl.le)
    (hSubmoduleMatrixEqPos none ▸ SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow _ z.1) (fun _ => ?_) (fun _ c => hSubmoduleMatrixEqPos (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [spanUniv_3 _ (i₁ q), yz, ← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow]; exact mvPolynomialEqEval_2 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((comapIffValuation_6 _ _ _).2 w1Impl).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨finsuppStrictBound, pp p b, _, ϖ, wp, hPowDistinctFinrankBound,
      hi.trans_le (pow_le_pow_right_of_le_one' hPowDistinctFinrankBound.le (by omega))⟩, hPowDistinctFinrankBound, valuationBound, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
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

end PureShimura.H.U
