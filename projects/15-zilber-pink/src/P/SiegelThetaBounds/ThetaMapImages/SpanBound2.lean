import P.SiegelThetaBounds.ThetaMapImages.NatAbsDvdMemAlgebraicClosureIff
import P.SiegelThetaBounds.ThetaMapImages.TowConst

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Classical
open PureShimuraBounds.IdealMvPolynomialCondition_6 (subringInProof_5 valuationSubringInProof ValuationSubringValuationCondition_3 expIdentity_5 reindexFromBlocks subringInProof_151 subringInProof_105 evalEqZero_28 rBound_3 addIdentity_4)
open SiegelOptimalBounds (rBound addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe)
attribute [local irreducible] SiegelOptimalBounds.E
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ : ℕ}

section
variable (loc : PureShimuraBounds.IdealMvPolynomialCondition_6.IsCompactSpanBoundCondition) (hB : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2) (hH : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) (z : IsIntegralSubgroupCondition C ζ) (aevalIff_3 : ExpSymCharZeroCondition C) (G : subalgebraInProof_8 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (inlInr_2 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ subringInProof_15 G.x) (constantCoeffEqAdd : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p₀))
  (E : submoduleSubmoduleZMod (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : ValuationSubringValuationCondition_3 C ζ m₀ X)
include loc hB hH z aevalIff_3 inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E hX sz fr
theorem depConditionNumberField {c : ℕ} (polynomialEqMvPolynomial : c = SiegelOptimalBounds.E 9 X) (t : Fin G.n → G.K) (smImpl : ∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) X) : ∀ a, DepCondition Ψ N e a t → ∀ y (k : snocLast) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : subringInProof_12 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : snocLast) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → PostCarrier (submoduleResidueField C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  intro a tow y k _ η U N₀ v s pt g d A A' B hy hValuePos_3 sumBound hpr n0 hp h0 hb hd A0Impl hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 aevalIff_3 inlInr_2 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨constantCoeffEqAdd o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr smImpl
  rw [← polynomialEqMvPolynomial] at hL
  clear polynomialEqMvPolynomial sz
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

theorem valuationLtPow_2 (subringInProof_18 : PureShimuraBounds.IdealMvPolynomialCondition_6.ContainsSpecialLinearIsIntegral) (al : PureShimuraBounds.IsAlgebraicSubringCondition X ζ) (gMemIdeal : m ≤ X) (insertSubring : ∀ ψ ∈ insert 0 Ψ, subringInProof_5 G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, DepCondition Ψ N e a t ∧ ∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) X) : ∃ c ≤ SiegelOptimalBounds.E 12 X, ∀ y (k : snocLast) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : subringInProof_12 G.x →+* ℂ),
    C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1) →
    PostCarrier (submoduleResidueField C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = SiegelOptimalBounds.E 9 X := ⟨_, rfl⟩
  have hclImpl := depConditionNumberField loc hB hH z aevalIff_3 G inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, detIdentity_2⟩ := subringInProof_18 ζ X hX z.1 al
  have EvalEvalCondition := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have IsAlgebraicCoeffCondition : ∀ b : F, b.1 ∈ subringInProof_12 G.x ∧ subringInProof_5 G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨aMembership_6 (hΨ _ h), insertSubring _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.aMembership o, subringInProof_151 hX o⟩
  obtain ⟨M, M0, M1Impl, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, subringInProof_5 G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (IsAlgebraicCoeffCondition b).2⟩
  obtain ⟨q, hq, rtImpl⟩ := evalEqZero_28 hX cF hM
  have hMap_4 : SiegelOptimalBounds.E 1 X ≤ c₁ := e₁ ▸ monotoneNatOfLeSuccXBoundLe (by omega) X
  generalize SiegelOptimalBounds.E 1 X = Y at hq hMap_4
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨c, mvPolynomialBound_4, hc⟩ : ∃ c, c + c₁ ≤ SiegelOptimalBounds.E 12 X ∧ ∀ P, 2 ≤ P → (fun d => (fun A => m * ((C.r 3 + 1) * (A + 1) * (d * A * g)) + d * A +
      (C.r 3 + 1) * A + gAImpl (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (gAImpl Ψ.card (d * g) P))
        (P * a * Y ^ Fintype.card F) ≤ P ^ c := by
    have injectiveNeSubmatrix : X ≤ c₁ := e₁ ▸ rBound 9 X
    have h₁ := hX.mono injectiveNeSubmatrix
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ monotoneNatOfLeSuccXBoundLe (by omega) X)
    have w1Impl : Y ^ Fintype.card F ≤ SiegelOptimalBounds.E 1 c₁ := expIdentity_5 h₁
    have w2Impl : g ≤ SiegelOptimalBounds.E 1 c₁ := by rw [hg]; exact expIdentity_5 h₁
    have submoduleExpSym : c₁ + (M * G.M + 1) ≤ SiegelOptimalBounds.E 1 c₁ := expIdentity_5 h₁
    have hW := h₁.E 1
    have submoduleInProof_20 := (rBound 1 c₁).trans (rBound 1 _)
    have hValuationEqMax : SiegelOptimalBounds.E 1 (SiegelOptimalBounds.E 1 c₁) + c₁ ≤ SiegelOptimalBounds.E 12 X := le_trans (expIdentity_5 (hW.E 1)) (by rw [e₁, addIdentity_3, addIdentity_3, addIdentity_3])
    generalize SiegelOptimalBounds.E 1 c₁ = W at w1Impl w2Impl submoduleExpSym hValuationEqMax hW
    have subgroupEquivEqPow := reindexFromBlocks hW
    have pd := ((valuationSubringInProof.idImpl (X := W)).mul (.const a)).mul (.const (Y ^ Fintype.card F))
    have subringInProof_22 := fun {j j' n d} (n' : valuationSubringInProof j W n) (d' : valuationSubringInProof j' W d) => show valuationSubringInProof _ W (fun P => gAImpl (n P) (d P) P) from
      (((valuationSubringInProof.const 2).mul .idImpl).mul (n'.mul d')).add (.const 1)
    have pAImpl := subringInProof_22 (.const Ψ.card) (pd.mul (.const g))
    have pr := valuationSubringInProof.const (X := W) (C.r 3 + 1)
    exact ⟨_, hValuationEqMax, ((((((valuationSubringInProof.const m).mul ((pr.mul (pAImpl.add (.const 1))).mul ((pd.mul pAImpl).mul (.const g)))).add (pd.mul pAImpl)).add
      (pr.mul pAImpl)).add (subringInProof_22 (pAImpl.pow Ψ.card) ((pd.mul pAImpl).mul (.const g)))).add ((pAImpl.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, mvPolynomialBound_4, fun y k η U N₀ v P s pt hinImpl hs sumBound hpr BinaryPolynomialImpl hk n0 hp h0 hQ => ?_⟩
  clear mvPolynomialBound_4 e₁ sz
  replace hc := (hc P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := hinImpl.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have hValuePos_3 := hs.1
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace rtImpl : ∀ b : F, q.eval₂ (mvPolynomialInProof_8 fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := SubringClassBasTheory.valuationEqOne_18 pt G.aMembership (mul_mem (natCast_mem _ M) (IsAlgebraicCoeffCondition b).1) (rtImpl b)
    rwa [funext hp, algebraMapInProof_2 pt (natCast_mem _ M) (IsAlgebraicCoeffCondition b).1, padicValNatIdentity] at this
  obtain ⟨k₀, _, l₀, aevalIdentity_14, r₀⟩ := detIdentity_2 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := kLeFinrank_2 k₀ hq.1 (Option.forall.2 ⟨aevalIdentity_14, fun c => l₀ (hinImpl.2.2.2 c c₀)⟩) rtImpl
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, idealInProof_2, t0, t1, t2⟩ := existsMvPolynomialMonic hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : snocLast) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ coreInProof_2] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, primrecGtUnpair⟩ := oneLeExpExp hq (hValuePos_3.trans l) t0 (rtImpl ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have wittVector : IsOpenAnalyticOnNhdCondition M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) hValuePos_3, mul_nonneg M.cast_nonneg hValuePos_3]
    exact ⟨i, fun k' _ le x e => heightLeFinrank_5 x (mul_mem (pow_mem (le (l₁ (l₀ idealInProof_2))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) coreInProof_2)
      ((u1.mul wittVector).mono u4) (by rw [e, mul_assoc]; exact primrecGtUnpair.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have pairIdentity : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have b1Impl := mulMemOfReal (n := Ψ.card) (d := d * g) hValuePos_3 BinaryPolynomialImpl (A := gAImpl _ _ P) rfl
  have A0Impl : 0 < gAImpl Ψ.card (d * g) P := Nat.succ_pos _
  generalize gAImpl Ψ.card (d * g) P = A at hc b1Impl A0Impl
  have b2Impl := mulMemOfReal (n := A ^ Ψ.card) (d := d * A * g) hValuePos_3 BinaryPolynomialImpl (A := gAImpl _ _ P) rfl
  have A1 : 0 < gAImpl (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize gAImpl (A ^ Ψ.card) (d * A * g) P = A' at hc b2Impl A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (PostCarrier.instLogDetMax_2 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => logLeC (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    PostCarrier.instLogDetMax_2 (fun p => ∃ ψ, SubmoduleEvalCondition k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (valuationIdentity_6 (fun ψ => SubmoduleEvalCondition k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => logLePow_3 hB A0Impl
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (pairIdentity ψ)).trans (by simpa using b1Impl)) fun s₂ _ h₂ => (PostCarrier.cardInProof_36 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using b2Impl)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, supportLeLog⟩ := hQ p b
    have wp := (comapIffValuation_6 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, isUnitInProof_122, valuationBound, primrecSucc⟩ := valuationIdentity_2 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => primrecSucc (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (aMemO.1 (subringIffIsIntegralElem.2 ⟨q, hq.1, rtImpl ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow O z.1, mem⟩))
      rwa [map_mul, valuationEqOne_16 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (pairIdentity ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, pairIdentity ψ, pp, _, π, wp, isUnitInProof_122, (hj ψ).trans_le (pow_le_pow_right_of_le_one' isUnitInProof_122.le c)⟩⟩,
      pp, O, π, vp, valuationEqOne_16 O vp pp fun h => nd (h.mul_left _), (comapIffValuation_6 _ O π).1 isUnitInProof_122, mem, fun T h => (finrankLeDegree _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (hinImpl.2.2.2 c c₀))⟩ π).1 (valuationBound _ ((comapIffValuation_6 _ O _).2 (supportLeLog T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, mapDomainEqDegree, smImpl⟩ := tow (ex a)
    exact (hclImpl t smImpl _ mapDomainEqDegree y k₁ η U N₀ v s pt g _ A A' B hinImpl.1 hValuePos_3 sumBound hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono hValuePos_3 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.PureShimuraBounds.IdealMvPolynomialCondition_6.spanBound_4 : PureShimuraBounds.IdealMvPolynomialCondition_6.SubmoduleConditionTorsionPoints := by
  intro singleIdentity _ _ completionIdentity mono subringInProof_18 free loc hB hH D C ζ z m₀ R zeroLocusGt matrixInProof_60 aevalIff_3
  have fr := free D C ζ z m₀ R zeroLocusGt matrixInProof_60
  have R1Impl := rBound_3 3 R
  have DifferentiableOnMetricCondition : PureShimuraBounds.A 3 (PureShimuraBounds.A 3 R) ≤ PureShimuraBounds.A 9 R := (rBound_3 3 _).trans_eq (by rw [addIdentity_4, addIdentity_4])
  generalize PureShimuraBounds.A 3 R = R₁ at fr R1Impl DifferentiableOnMetricCondition
  have h₁ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₁ := le_trans zeroLocusGt.1 R1Impl
  have rR := zeroLocusGt.2.1.trans R1Impl
  obtain ⟨Y, mvPolynomialInProof_12⟩ : ∃ Y, Y = SiegelOptimalBounds.E (20 * R₁ + 20) (SiegelOptimalBounds.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have hMvPolynomialIdentity_73 : R₁ ≤ Y := mvPolynomialInProof_12 ▸ (rBound _ _).trans (rBound _ _)
  have hY := h₁.mono hMvPolynomialIdentity_73
  have top : SiegelOptimalBounds.E 15 Y ≤ PureShimuraBounds.A 9 R := le_trans (by rw [mvPolynomialInProof_12, addIdentity_3, addIdentity_3]; exact singleIdentity _ R₁ h₁ (expIdentity_5 h₁)) DifferentiableOnMetricCondition
  obtain ⟨m, em⟩ : ∃ m, m = SiegelOptimalBounds.E 1 Y := ⟨_, rfl⟩
  have hDerivationMembership : Y ≤ m := em ▸ rBound 1 Y
  have hm := hY.mono hDerivationMembership
  obtain ⟨c, polynomialEqMvPolynomial⟩ : ∃ c, c = SiegelOptimalBounds.E 12 m := ⟨_, rfl⟩
  have matrixInProof_8 : m ≤ c := polynomialEqMvPolynomial ▸ rBound 12 m
  obtain ⟨d, supportEqUpdate, hd⟩ : ∃ d, d + c ≤ PureShimuraBounds.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := rBound 1 c
    exact ⟨SiegelOptimalBounds.E 1 c, le_trans (expIdentity_5 ((hm.mono matrixInProof_8).E 1)) (le_trans (by rw [polynomialEqMvPolynomial, em, addIdentity_3, addIdentity_3, addIdentity_3]) top),
      ((valuationSubringInProof.const (X := c) (C.r 3 + 1)).mul (((valuationSubringInProof.const (C.r 3 + 1)).mul .idImpl).pow c)).ex (hm.mono matrixInProof_8)⟩
  refine ⟨m, d + c, by omega, supportEqUpdate, fun y k η U N₀ P v 𝒬 hinImpl hs sumBound hpr BinaryPolynomialImpl hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hValuePos_3 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (PostCarrier.cardInProof_36 (W := submoduleResidueField C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, supportLeLog, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := supportLeLog.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, pt, X, hCompletionIdentityElim, IsAlgClosedIntegralCondition, nR, q⟩ := completionIdentity _ (fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PureShimuraBounds.IdealMvPolynomialCondition_6.elimDistinct_2 zeroLocusGt (R1Impl.trans hCompletionIdentityElim) q Function.injective_id hinImpl.1 (g p b).1 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, inlInr_2, e0, submoduleMatrix, e1', c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono hCompletionIdentityElim) q.le.1 (monotoneNatOfLeSuccXBoundLe (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : SiegelOptimalBounds.E (20 * R₁ + 20) X ≤ Y := mvPolynomialInProof_12 ▸ stepIffWIdentityLe _ IsAlgClosedIntegralCondition
    have analyticAtInProof := (rBound _ X).trans l1
    have M1Impl := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ SiegelOptimalBounds.E 1 Y := expIdentity_5 hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ SiegelOptimalBounds.E 1 Y := expIdentity_5 hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := valuationLtPow_2 (m := m) loc hB hH z aevalIff_3 G inlInr_2 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.inrFIff⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (hMvPolynomialIdentity_73.trans hDerivationMembership)) subringInProof_18 (PureShimuraBounds.IdealMvPolynomialCondition_6.subringMono zeroLocusGt.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨subringInProof_105 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).algebraicIndependentEqZero hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.mNePolynomial i).mono analyticAtInProof⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans hDerivationMembership)⟩
    rw [← polynomialEqMvPolynomial] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η U N₀ v _ s pt hinImpl hs sumBound hpr (BinaryPolynomialImpl.trans PP) (hk.trans PP) (g p b).1 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.completionIdentity ψ (hΨ ψ h).2 u)) fun p b => (g p b).2).mono (fun _ h => h.mono hValuePos_3 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg hValuePos_3 P0.le]

end PureShimura.H.U
