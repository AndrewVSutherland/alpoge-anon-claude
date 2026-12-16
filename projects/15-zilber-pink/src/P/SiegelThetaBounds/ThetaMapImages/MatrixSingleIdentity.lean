import P.SiegelThetaBounds.ThetaMapImages.IsLocalizationAwayCondition
import P.SiegelThetaBounds.ThetaMapImages.ValuationSubring
import P.SiegelThetaBounds.ThetaMapImages.NatAbsDvdMemAlgebraicClosureIff

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U.addCasesSym
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (IsAlgebraicValuationCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (ht submoduleInProof_3)
open MixedShimura.R (valuationSubringInProof)
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Height Module Classical
open PureShimuraBounds.IdealMvPolynomialCondition_6 (subringInProof_5 ValuationSubringValuationCondition_3 expIdentity_5 reindexFromBlocks subringInProof_151 subringInProof_105 evalEqZero_28 rBound_3 addIdentity_4)
open SiegelOptimalBounds (rBound addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe)
attribute [local irreducible] SiegelOptimalBounds.E
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ : ℕ}
theorem logHeightLeCard_10 {κ : Type} [Fintype κ] {f : MvPolynomial κ ℤ} {Y : ℕ} (p : submoduleInProof_10 f Y (2 ^ Y)) (k : snocLast) [NumberField k] (u : κ → k) (H : ℝ)
    (d : (finrank ℚ k : ℝ) ≤ H) (h : ∀ c, logHeight₁ (u c) ≤ H) :
    logHeight₁ (aeval u f) ≤ ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) : ℕ) * H := by
  obtain ⟨p1, p2⟩ := SiegelModularVarieties.IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 κ f Y _ p
  have H0 := (finrankStrictBound_2.trans_le d).le
  have smImpl : ∀ {ι : Type} (x : ι → k) (g : ℝ) (s : Finset ι), (∀ i ∈ s, logHeight₁ (x i) ≤ g) →
      logHeight₁ (∑ i ∈ s, x i) ≤ s.card * (g + H) ∧ logHeight₁ (∏ i ∈ s, x i) ≤ s.card * g := fun x g s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s m ih =>
      intro w
      obtain ⟨i1Impl, i2Impl⟩ := ih fun i c => w i (Finset.mem_cons_of_mem c)
      have := w a (Finset.mem_cons_self a s)
      rw [Finset.sum_cons, Finset.prod_cons, Finset.card_cons]
      push_cast
      exact ⟨by linarith [haddImpl d (x a) (∑ i ∈ s, x i)], by linarith [logHeight₁_mul_le (x a) (∏ i ∈ s, x i)]⟩
  have dg : ∀ μ ∈ f.support, ∀ i, μ i ≤ Y := fun μ m i =>
    (MvPolynomial.monomial_le_degreeOf i m).trans ((MvPolynomial.degreeOf_le_totalDegree f i).trans p1)
  have cd : f.support.card ≤ (Y + 1) ^ Fintype.card κ := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (Y + 1))
    (fun μ : κ →₀ ℕ => ⇑μ) (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (dg μ m i)))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (smImpl _ (2 * 2 ^ Y * H + Fintype.card κ * (Y * H)) _ fun μ m => (logHeight₁_mul_le _ _).trans (add_le_add ?_
    (smImpl _ _ _ fun i _ => ?_).2)).1.trans ?_
  · have a := (smImpl (fun _ => 1) H (Finset.range (f.coeff μ).natAbs) fun _ _ => by simpa using H0).1
    have b : ((f.coeff μ).natAbs : ℝ) ≤ 2 ^ Y := by rw [Nat.cast_natAbs, Int.cast_abs]; exact p2 μ
    rw [Finset.sum_const, Finset.card_range, nsmul_one] at a
    have c : logHeight₁ (algebraMap ℤ k (f.coeff μ)) = logHeight₁ ((f.coeff μ).natAbs : k) := by
      rcases Int.natAbs_eq (f.coeff μ) with e | e <;> conv_lhs => rw [e]
      · rw [map_natCast]
      · rw [map_neg, map_natCast, logHeight₁_neg]
    nlinarith
  · rw [logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (dg μ m i)) (h i) (by rw [logHeight₁_eq_logHeight]; exact logHeight_nonneg _) Y.cast_nonneg
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
    push_cast
    ring
theorem logHeightLeMul_3 {κ : Type} [Fintype κ] {Y : ℕ} {q : Polynomial (MvPolynomial κ ℤ)} (hs : MonicNatDegreeCondition_2 q Y) :
    ∃ g ≤ (2 * Y + 1) * ((Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) + 1), ∀ (k : snocLast) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (mvPolynomialInProof_8 u) b = 0 → logHeight₁ b ≤ g * H := by
  have hq := hs.1
  have hg := fun i => logHeightLeCard_10 (hs.2.2 i)
  generalize (Y + 1) ^ Fintype.card κ * (2 * 2 ^ Y + Fintype.card κ * Y + 1) = G at hg ⊢
  have hG : ∀ i < q.natDegree, G ≤ G := fun _ _ => le_rfl
  refine ⟨(2 * q.natDegree + 1) * (G + 1), Nat.mul_le_mul_right _ (by have := hs.2.1; omega), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (finrankStrictBound_2.trans_le d).le
  have EvalEvalCondition := mul_nonneg G.cast_nonneg H0
  have := logHeightLeFinrank_8 (H := (G + 1) * H) (by linarith) b n (fun i => mvPolynomialInProof_8 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith
section
variable (loc : MixedShimura.R.IsLocalizationAwayCondition) (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (z : IsIntegralSubgroupCondition C ζ) (G : subalgebraInProof_8 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (inlInr_2 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ subringInProof_15 G.x) (constantCoeffEqAdd : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p₀))
  (E : submoduleSubmoduleZMod (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : ValuationSubringValuationCondition_3 C ζ m₀ X)
include loc wt z inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E hX sz fr
theorem depConditionNumberField {c : ℕ} (polynomialEqMvPolynomial : c = SiegelOptimalBounds.E 9 X) (t : Fin G.n → G.K) (smImpl : ∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) X) :
    ∀ a, DepCondition Ψ N e a t → ∀ y (k₀ k : snocLast) [NumberField k₀] [NumberField k] (η : ℝ) (s : valuationSubringInProof)
    (pt : subringInProof_12 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : snocLast) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → PostCarrier k₀ (submoduleResidueField C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  intro a tow y k₀ k _ _ η s pt g d A A' B hy hValuePos_3 l₀ n0 hp h0 hb hd A0Impl hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 inlInr_2 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨constantCoeffEqAdd o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr smImpl
  rw [← polynomialEqMvPolynomial] at hL
  clear polynomialEqMvPolynomial sz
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
theorem valuationLtPow_2 (subringInProof_18 : PureShimuraBounds.IdealMvPolynomialCondition_6.ContainsSpecialLinearIsIntegral) (al : PureShimuraBounds.IsAlgebraicSubringCondition X ζ) (gMemIdeal : m ≤ X) (insertSubring : ∀ ψ ∈ insert 0 Ψ, subringInProof_5 G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, DepCondition Ψ N e a t ∧ ∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) X) : ∃ c ≤ SiegelOptimalBounds.E 12 X,
    ∀ y (k : snocLast) [NumberField k] η (P : ℕ) (s : valuationSubringInProof) (pt : subringInProof_12 G.x →+* ℂ),
    C.subalgebraInProof k y → 0 ≤ η → (∀ c, CoeffWeightedHomogeneousComponent η (totalDegreeEqAeval (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1) →
    PostCarrier k (submoduleResidueField C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = SiegelOptimalBounds.E 9 X := ⟨_, rfl⟩
  have hclImpl := depConditionNumberField loc wt z G inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E hX sz fr e₁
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
  obtain ⟨g₁, q₁, hg₁⟩ := logHeightLeMul_3 hq
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  obtain ⟨c, mvPolynomialBound_4, hc⟩ : ∃ c, c + c₁ ≤ SiegelOptimalBounds.E 12 X ∧ ∀ P, 2 ≤ P → (fun A => m * ((C.r 3 + 1) * (A + 1) * g) + d * A +
      (C.r 3 + 1) * A + gAImpl (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (gAImpl Ψ.card (d * g) P) ≤ P ^ c := by
    have injectiveNeSubmatrix : X ≤ c₁ := e₁ ▸ rBound 9 X
    have h₁ := hX.mono injectiveNeSubmatrix
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ monotoneNatOfLeSuccXBoundLe (by omega) X)
    have w1Impl : d ≤ SiegelOptimalBounds.E 1 c₁ := by rw [hd]; exact expIdentity_5 h₁
    have w2Impl : g ≤ SiegelOptimalBounds.E 1 c₁ := by
      rw [Fintype.card_option, Fintype.card_fin] at q₁
      exact hg.trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_right _ q₁) _).trans (expIdentity_5 h₁))
    have submoduleExpSym : c₁ + (M * G.M + 1) ≤ SiegelOptimalBounds.E 1 c₁ := expIdentity_5 h₁
    have hW := h₁.E 1
    have submoduleInProof_20 := (rBound 1 c₁).trans (rBound 1 _)
    have hValuationEqMax : SiegelOptimalBounds.E 1 (SiegelOptimalBounds.E 1 c₁) + c₁ ≤ SiegelOptimalBounds.E 12 X := le_trans (expIdentity_5 (hW.E 1)) (by rw [e₁, addIdentity_3, addIdentity_3, addIdentity_3])
    generalize SiegelOptimalBounds.E 1 c₁ = W at w1Impl w2Impl submoduleExpSym hValuationEqMax hW
    have subgroupEquivEqPow := reindexFromBlocks hW
    have pd := PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) d
    have subringInProof_22 := fun {j j' n d} (n' : PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof j W n) (d' : PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof j' W d) => show PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof _ W (fun P => gAImpl (n P) (d P) P) from
      (((PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const 2).mul .idImpl).mul (n'.mul d')).add (.const 1)
    have pAImpl := subringInProof_22 (.const Ψ.card) (pd.mul (.const g))
    have pr := PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) (C.r 3 + 1)
    exact ⟨_, hValuationEqMax, ((((((PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const m).mul ((pr.mul (pAImpl.add (.const 1))).mul (.const g))).add (pd.mul pAImpl)).add
      (pr.mul pAImpl)).add (subringInProof_22 (pAImpl.pow Ψ.card) ((pd.mul pAImpl).mul (.const g)))).add ((pAImpl.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, mvPolynomialBound_4, fun y k _ η P s pt hinImpl hValuePos_3 hs BinaryPolynomialImpl n0 hp h0 hQ => ?_⟩
  clear mvPolynomialBound_4 e₁ sz q₁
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
  · obtain ⟨t, mapDomainEqDegree, smImpl⟩ := tow (ex a)
    exact (hclImpl t smImpl _ mapDomainEqDegree y k k₁ η _ pt g _ A A' B hinImpl.1 hValuePos_3 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono hValuePos_3 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end
theorem matrixSingleIdentity (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (hh : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (completionIdentity : PureShimuraBounds.IdealMvPolynomialCondition_6.OrderIntermediateFieldCondition) (mono : PureShimuraBounds.IdealMvPolynomialCondition_6.CharZeroIsAlgClosedCondition_44) (subringInProof_18 : PureShimuraBounds.IdealMvPolynomialCondition_6.ContainsSpecialLinearIsIntegral) (free : PureShimuraBounds.IdealMvPolynomialCondition_6.RangeGenCondition)
    (loc : MixedShimura.R.IsLocalizationAwayCondition) : MixedShimuraBounds.R.ProofCondition false := by
  intro D C ζ z m₀ R zeroLocusGt matrixInProof_60
  have singleIdentity := PureShimuraBounds.IdealMvPolynomialCondition_6.singleIdentity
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
      ((PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := c) (C.r 3 + 1)).mul (((PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (C.r 3 + 1)).mul .idImpl).pow c)).ex (hm.mono matrixInProof_8)⟩
  refine ⟨m, d + c, by omega, supportEqUpdate, fun y y' k _ ξ P pxImpl _ BinaryPolynomialImpl => ?_⟩
  have hinImpl := pxImpl.1
  have hs := fun c₀ c => factorialInProof_85 hh pxImpl c₀ c (.refl ℂ)
  replace hd := (hd P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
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
  · obtain ⟨G, pt, X, hCompletionIdentityElim, IsAlgClosedIntegralCondition, nR, q⟩ := completionIdentity _ (fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := PureShimuraBounds.IdealMvPolynomialCondition_6.elimDistinct_2 zeroLocusGt (R1Impl.trans hCompletionIdentityElim) q Function.injective_id hinImpl.1 n0 fun _ => rfl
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
    obtain ⟨c', l, hcc⟩ := valuationLtPow_2 (m := m) loc wt z G inlInr_2 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.inrFIff⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (hMvPolynomialIdentity_73.trans hDerivationMembership)) subringInProof_18 (PureShimuraBounds.IdealMvPolynomialCondition_6.subringMono zeroLocusGt.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨subringInProof_105 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).algebraicIndependentEqZero hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.mNePolynomial i).mono analyticAtInProof⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans hDerivationMembership)⟩
    rw [← polynomialEqMvPolynomial] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η _ _ pt hinImpl hValuePos_3 (hs c₀) (BinaryPolynomialImpl.trans PP) n0 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.completionIdentity ψ (hΨ ψ h).2 u)) fun p b => b.2).mono (fun _ h => h.mono hValuePos_3 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg hValuePos_3 P0.le]
end PureShimura.H.U.addCasesSym
