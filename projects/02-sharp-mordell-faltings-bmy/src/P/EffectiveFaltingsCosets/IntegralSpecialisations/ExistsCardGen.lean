module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamGtSizeZMod
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FramesBound
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.InfinitePlaceLeC
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open NumberField Height Module MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

open Classical in
theorem existsCardGen {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k)
    (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (hlam : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t)
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i))
    (aevalEqPolynomial : Basis (Fin T₀.card) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (hSpanGtWithLp : HeightBounds.ArithmeticEffectiveFormCondition (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial) (cardInProof_19 T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (finsuppMembership θ lam y))) (𝒢 : Finset (gen (finsuppMembership θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, QuotOfSize 2 (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x (β i)) ∧
        (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).matrixDet β ≠ 0) ∧
      Field.FormsNcardCondition (G^[20] m) ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x ∘ cardInProof_19 T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl (gen (finsuppMembership θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).x b ∈ z.A) →
        (∃ s, z.val (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, GCondition_3 S.ω.Λ v fun l => z.val (valuationIdentity_4 S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s))) ≤
            infinitePlaceMult (fun β : B => z.val ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).matrixDet (β : Fin T₀.card → gen (finsuppMembership θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (finsuppMembership θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have hLe_66 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨hBcard, hQExpansionIdentity, naturalInProof_44⟩ := framesBound hL hG S g θ hS hθ C N p n o y lam hlam
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind heightLeFinrank aevalEqPolynomial hSpanGtWithLp
  refine ⟨frames S θ lam y aevalEqPolynomial, finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial, hBcard,
    fun β hβ => ⟨hQExpansionIdentity β hβ, (Finset.mem_filter.1 hβ).2⟩, naturalInProof_44, ?_⟩
  intro F _ _ z hzAImpl hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have hLamMembership_3 : genFinsuppMembership_4 S θ lam y hθ ∈ z.A := hzAImpl _ (by simp [finrankEqLogHeight])
  have hzo : z.val (valuationIdentity_4 S θ lam y j₀ (o j₀)) = 1 := by
    rw [show valuationIdentity_4 S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, valuationEqOne]
  set stepSub : Fin e → F := fun s => z.val (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s))
  set PB : (F → ℝ) → ℝ := fun f => maxInProof_44 f g (elimLam_2 S θ lam y hθ z)
  have logHeightInProof_8 : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have hMulEqAlgebraMap : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      sizeZMod S θ lam y j b (τ i) (ε (τ i)) ∈ encodeBound S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y aevalEqPolynomial := fun j b τ ε h =>
    (framesMembership S θ lam y hθ n aevalEqPolynomial _ (hMulEqAlgebraMap j b τ ε)
      fun h0 => h (by rw [h0, valueEqZero_2])).1
  have hLDistinct_3 : ∀ (f : F → ℝ) (K L : ℝ), f (stepSub s₀) ≤ K * L → 0 < f (stepSub s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set finiteIndexInProof_37 : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (valuationIdentity_4 S θ lam y j₀ l) = 0 then 1 else 0 with hPowEqPowPos_5
  have hHbmax_2 : ∀ b, ∀ l ∈ S.ω.Λ b, finiteIndexInProof_37 b l = 0 := fun b l hl => by simp [hPowEqPowPos_5, hl]
  have hValuationIdentityLam_2 : ∀ b, z.val (valuationIdentity_4 S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (sizeZMod S θ lam y j₀ b l (finiteIndexInProof_37 b l)) ≠ 0 := by
    intro b hb l
    rw [sizeZModEqValuationIdentity S θ lam y hθ n aevalEqPolynomial z hzAImpl hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [hHbmax_2 b l hl]
      simpa using div_ne_zero (valuationIdentityNeZero_3 S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z hLamMembership_3
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (valuationIdentity_4 S θ lam y j₀ l) = 0
      · simp [hPowEqPowPos_5, hl, h0]
      · simpa [hPowEqPowPos_5, hl, h0] using div_ne_zero h0 hb
  have hValuationIdentityLam : ∀ b, z.val (valuationIdentity_4 S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (sizeZMod S θ lam y j₀ b l (finiteIndexInProof_37 b l)) ≠ 0 := fun b hb l _ => hValuationIdentityLam_2 b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (valuationIdentity_4 S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (valuationIdentity_4 S θ lam y j₀ l)) ≤ f (z.val (valuationIdentity_4 S θ lam y j₀ b)) := by
    intro f h1 h00Impl
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (valuationIdentity_4 S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [hzo, h1, h0, h00Impl] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with hAEqAdd
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y aevalEqPolynomial, ∀ s,
      v (stepSub s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (genFinsuppMembership S θ lam y aevalEqPolynomial β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (valuationIdentity_4 S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have logHeightLeNum : ∀ l, v (z.val (valuationIdentity_4 S θ lam y j₀ l) / z.val (valuationIdentity_4 S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => lamBound_46 S θ lam y g hS hθ n aevalEqPolynomial z hzAImpl hx j₀ b hb v logHeightLeNum i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j₀ b l (finiteIndexInProof_37 b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [sizeZModEqValuationIdentity S θ lam y hθ n aevalEqPolynomial z hzAImpl hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((finiteIndexInProof_37 b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (finiteIndexInProof_37 b l).isLt
        linarith [logHeightLeNum l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := logHeightInProof_8 (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j₀ b (τ i) (finiteIndexInProof_37 b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have hprodImpl : ∏ i, v (z.val (genFinsuppMembership_3 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j₀ b (τ i) (finiteIndexInProof_37 b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := logHeightInProof_8 (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 hprodImpl (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, stepSub s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j₀ b (τ i) (finiteIndexInProof_37 b (τ i))))) *
        z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j₀ b (τ i) (finiteIndexInProof_37 b (τ i))) := fun s => by
      have h0 := lamGtSizeZMod_2 S θ lam y hθ n o w hy' j₀ aevalEqPolynomial (J s) z
      have h1 := h0 hzAImpl j₀ b hb
      have h2 := h1 (finiteIndexInProof_37 b) (hHbmax_2 b)
      have h := h2 (hValuationIdentityLam b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := CorollariesLogCotangentCondition.cardBound_66 (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v stepSub
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j₀ b (τ i) (finiteIndexInProof_37 b (τ i)))))
      (fun τ => z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j₀ b (τ i) (finiteIndexInProof_37 b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := logHeightInProof_8 (fun x => v x)
      simp only [hAEqAdd, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (finiteIndexInProof_37 b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have hnatImpl : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    CorollariesLogCotangentCondition.oneBound_25 ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set subfieldInProof : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have hValuationIdentityEqInvAnti : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (hnatImpl ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact hValuationIdentityEqInvAnti ν j'
  have hSubfieldEqPowNonneg : ∀ ν, 0 ≤ subfieldInProof ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (logHeightInProof_8 _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (valuationIdentity_4 S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (sizeZMod S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y aevalEqPolynomial ∧
        ∀ s, ν (stepSub s) ≤ subfieldInProof ν *
          ν (z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb logHeightLeNum ε hε0 hValuationEqValuationUnit
    have hloc : ∀ s, stepSub s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := lamGtSizeZMod_2 S θ lam y hθ n o w hy' j₀ aevalEqPolynomial (J s) z
      have h := h0 hzAImpl j b hb ε hε0 (fun l _ => hValuationEqValuationUnit l)
      convert h using 4
    have hl1Impl : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [sizeZModEqValuationIdentity S θ lam y hθ n aevalEqPolynomial z hzAImpl hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (logHeightLeNum l) (hnatImpl ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j b (τ i) (ε (τ i))))) ≤ subfieldInProof ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (lamBound_40 S θ lam y g hS hθ n aevalEqPolynomial z hzAImpl hx j b hb ν logHeightLeNum _ _) (hl1Impl _)
              (apply_nonneg _ _) (logHeightInProof_8 _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := mulBoundInProof_169 (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν stepSub
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))))
      (subfieldInProof ν) (hSubfieldEqPowNonneg ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y aevalEqPolynomial,
      (∀ s, ν (stepSub s) ≤ subfieldInProof ν * ν (z.val (genFinsuppMembership S θ lam y aevalEqPolynomial β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases hTMembership_5 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have zMod_272 : 0 < ν (z.val (valuationIdentity_4 S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have logHeightLeNum : ∀ l, ν (z.val (valuationIdentity_4 S θ lam y j₀ l) / z.val (valuationIdentity_4 S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one zMod_272]; exact hbmax l
      obtain ⟨τ, hInrIdentity_2, hτ⟩ := hgen ν j₀ b hb logHeightLeNum (finiteIndexInProof_37 b) (hHbmax_2 b) (hValuationIdentityLam_2 b hb)
      exact ⟨_, hInrIdentity_2, hτ, fun i => hValuationIdentityLam_2 b hb _, fun h => absurd hTMembership_5 h⟩
    · obtain ⟨j, b, hΛ, hb, hjmax⟩ := hT ν hTMembership_5
      have zMod_272 : 0 < ν (z.val (valuationIdentity_4 S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have logHeightLeNum : ∀ l, ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one zMod_272]; exact hjmax l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (logHeightLeNum l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b) + 1)
            (-(z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b) + 1 +
            -(z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have hValuationEqValuationUnit : ∀ l, z.val (sizeZMod S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← sizeZModEqValuationIdentity S θ lam y hθ n aevalEqPolynomial z hzAImpl hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, hInrIdentity_2, hτ⟩ := hgen ν j b hb logHeightLeNum ε (fun l hl => by rw [hΛ] at hl; simp at hl) hValuationEqValuationUnit
      refine ⟨_, hInrIdentity_2, hτ, fun i => hValuationEqValuationUnit _, fun _ i => ?_⟩
      show ν (z.val (sizeZMod S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [sizeZModEqValuationIdentity S θ lam y hθ n aevalEqPolynomial z hzAImpl hx j b _ _ hb]
      exact hunit _
  choose finBasisIntermediateField_3 hABound_5 infinitePlaceInProof_44 using hinf
  choose hPowEqPowDvdPow hLogEqBy_3 aevalPderiv_5 hNeInProof hunit using hfin
  refine ⟨fun v => ⟨finBasisIntermediateField_3 v, hABound_5 v⟩, fun ν => ⟨hPowEqPowDvdPow ν, hLogEqBy_3 ν⟩, ?_⟩
  have hcardImpl := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcardImpl
  have hm2Impl : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have hLamLeA : ∀ ia, genFinsuppMembership_2 S θ lam y ia ∈ z.A := fun ia => hzAImpl _ (by simp [finrankEqLogHeight])
  obtain ⟨hOneLeAdjugateMatrix, hOneLeSubfield, mulSupportSubfield, hbound⟩ := infinitePlaceLeC hL hG (elimLam_2 S θ lam y hθ z) g m T₀.card N A n
    (boundedDegreeDistinct S θ lam y g hS hθ hlam z hLamMembership_3 hLamLeA) hm2Impl hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have errInProof_14 := AevalMvPowerSeriesTheory.logHeightNeLog stepSub s₀ hs₀
    (fun β : frames S θ lam y aevalEqPolynomial =>
      z.val ((rootSharpMordellConjecture_2 (finsuppMembership θ lam y) aevalEqPolynomial).matrixDet (β : Fin T₀.card → gen (finsuppMembership θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (finsuppMembership θ lam y)) i))
    (fun v => ⟨finBasisIntermediateField_3 v, hABound_5 v⟩) (fun ν => ⟨hPowEqPowDvdPow ν, hLogEqBy_3 ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := infinitePlaceInProof_44 v s₀; rw [show z.val (genFinsuppMembership S θ lam y aevalEqPolynomial (finBasisIntermediateField_3 v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := aevalPderiv_5 ν s₀; rw [show z.val (genFinsuppMembership S θ lam y aevalEqPolynomial (hPowEqPowDvdPow ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => hNeInProof ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) hOneLeAdjugateMatrix infinitePlaceInProof_44 subfieldInProof hOneLeSubfield mulSupportSubfield aevalPderiv_5
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (subfieldInProof ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans errInProof_14 (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra hTMembership_5
    exact hν (if_neg (by push_neg; exact hunit ν hTMembership_5))

end Corollaries.LogCotangent.GPointConditionCondition
