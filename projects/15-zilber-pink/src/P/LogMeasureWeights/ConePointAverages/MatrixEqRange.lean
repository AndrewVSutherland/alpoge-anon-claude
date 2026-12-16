module
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.ResidueConePoints.ProfileSpans.XEqZMod
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.LogMeasureWeights.ConePointAverages.AddOneNeZeroHj
public import P.LogMeasureWeights.ConePointAverages.RangeIdentity
public import P.LogMeasureWeights.ConePointAverages.AddIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane.MinDefSumProductTheory ZeroFreeHalfPlane.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

private theorem zModIdentity_204 (hn : 0 < n) (x y : ZMod (p ^ n)) : digitAt p 0 (x * y) = digitAt p 0 x * digitAt p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [zModIdentity_8, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem zModIdentity_180 (hn : 0 < n) (x y : ZMod (p ^ n)) : digitAt p 0 (x + y) = digitAt p 0 x + digitAt p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [zModIdentity_8, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem zModIdentity_205 (hn : 0 < n) (x y : ZMod (p ^ n)) : digitAt p 0 (x - y) = digitAt p 0 x - digitAt p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [zModIdentity_8, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem zModNeZero_20 (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : digitAt p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := zModIdentity_204 hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, zModIdentity_8, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem zModGt_12 {X Y : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    IsUniformLocal (pairVariables (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine IsUniformLocal.surjectiveHasRightInverse h fun ω ω' => ?_
  simp only [pairVariables, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem matrixZModZModGt {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    IsUniformLocal (pairVariables (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', hdetImpl⟩ := isUnitIdentity_2 g hg E₁ E₂ (0 : ZMod p)
  have h := zModGt_12 (zModInfty (p := p) hE (0 : ZMod p)).1 hdetImpl
  rw [show natDegreeNeEval (g 0) ![E₁, E₂] = _ from funext hL, show natDegreeNeEval (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem iteratedPreimageEqStep (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) (hy : MeasurableCondition n y)
    (hyx : ∀ i, ∀ μ ∈ windowRange p, y i μ ≤ x i μ) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ MatrixCondition_2 E₁ E₂ w (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂])) :
    conePairing (spanRange S n x (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ spanRange S n y (natDegreeNeEval (g 1) ![E₁, E₂])) (labSpanRange S n b e E₁ E₂ w) =
      cardEqT p n x e + cardEqT p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', hdetImpl⟩ := isUnitIdentity_2 g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply isUnitInProof_10
    intro h0
    apply hw
    have hα : digitAt p 0 α ≠ 0 := by
      intro hα0
      apply zModNeZero_20 hn hdetImpl
      rw [zModIdentity_205 hn, zModIdentity_204 hn, zModIdentity_204 hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, zModIdentity_180 hn, zModIdentity_204 hn, zModIdentity_204 hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := onePointZMod E₁ E₂ w with hX
  set Y := onePointZMod_2 E₁ E₂ w with hY
  have hXY : IsUniformLocal (pairVariables X Y) := (zModInfty hE w).1
  obtain ⟨Δ, hΔ⟩ := hdetImpl
  rw [show natDegreeNeEval (g 0) ![E₁, E₂] = _ from funext hL, show natDegreeNeEval (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : MixedSampleSpace → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : MixedSampleSpace → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with hValueNonneg_27
  have hCardEqMulLeMulLeft_2 : IsUniformLocal (pairVariables X Λ) := by
    have h := zModGt_12 hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have hByIdentity_163 : IsUniformLocal (pairVariables Λ' Λ) := by
    refine zModGt_12 hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have hUnitGt : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have hZModEqInvMul : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * hZModEqInvMul
  have s1 := spanRangeIdentity_4 S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) hByIdentity_163
  rw [hUnitGt] at s1
  have hUnitIdentity_2 : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := spanRangeIdentity_4 S he hb 0 (fun m μ hμ => by simpa using getDInProof_2 m μ hμ) hβ.unit α hXY.swap
  rw [hUnitIdentity_2] at s2
  have hlinImpl : labSpanRange S n b e E₁ E₂ w = spanRange S n e Λ ⊞₂ spanRange S n b X := by
    show spanRange S n b X ⊞₂ spanRange S n e Y = _
    rw [boxMidIdentityEq, s2]
  rw [hlinImpl, boxMidIdentityEq (spanRange S n x Λ) (spanRange S n y Λ'), ← s1, boxMidIdentityEq (spanRange S n y X)]
  have hU : IsUniformLocal (pairVariables Λ X) := hCardEqMulLeMulLeft_2.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : MixedSampleSpace → ZMod (p ^ n)}, MeasurableCondition n d → IsUniformLocal Z →
      IsPolarToInvariants (spanRange S n d Z) ∧ IsFixedByStabilizer Z (spanRange S n d Z) := fun hd hZImpl => (S.coneMatrixCondition hZImpl).2 _ (coneSpanRange S hd)
  have hxe : IsPolarToInvariants (spanRange S n x Λ ⊞₂ spanRange S n e Λ) :=
    ((S.coneMatrixCondition hU.computableGt).2 _ (Cone.box (coneSpanRange S hx) (coneSpanRange S he))).1
  rw [(distIdentity_2 hU.pEqZero (fix hx hU.computableGt).1 (fix he hU.computableGt).1 hxe (fix hx hU.computableGt).2 (fix he hU.computableGt).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, matrixIdentity_47 S hx he hU.computableGt, matrixIdentity_47 S hy hb hU.snd]

omit [W.IsDense] in
private theorem spanRangeEqZero_2 (d : ℕ → ℝ → ℝ≥0) (F : MixedSampleSpace → ZMod (p ^ 0)) : spanRange S 0 d F = 0 := by
  simp [spanRange, boxSum]

private theorem rangeIdentity_102 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (cardEqT p n (coneInProof_2 (max j j') (maxInProof_34 p a c j j')) e + cardEqT p n (coneInProof_2 (min j j') (maxInProof_34 p a c j j')) b) =
      cardEqT p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (b m - e m)) := by
  exact rangeIdentity_58 ha hc hb he getDInProof_2 (fun i μ => rangeIdentity_69 ha hc i μ) (fun i μ => rangeIdentity_65 ha hc i μ)
    (fun i μ => rangeEqMin ha hc i μ)

private theorem cardLeMatrix_2 {x y : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) (hy : MeasurableCondition n y)
    (hyx : ∀ i, ∀ μ ∈ windowRange p, y i μ ≤ x i μ) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    cardEqT p n x e + cardEqT p n y b ≤
      conePairing (spanRange S n x (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ spanRange S n y (natDegreeNeEval (g 1) ![E₁, E₂])) (labSpanRange S n b e E₁ E₂ w) := by
  have getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [cardEqT, Finset.range_zero, Finset.sum_empty, add_zero, labSpanRange, lab]
    rw [spanRangeEqZero_2 S, spanRangeEqZero_2 S, spanRangeEqZero_2 S, spanRangeEqZero_2 S, xIdentity]
    simp
  by_cases hF : MatrixCondition_2 E₁ E₂ w (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂])
  · rw [spanRangeIdentity_6 S hb he hint hE hF]
    have hU := matrixZModZModGt hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : MixedSampleSpace → ZMod (p ^ n)}, MeasurableCondition n d → IsUniformLocal Z →
        IsPolarToInvariants (spanRange S n d Z) ∧ IsFixedByStabilizer Z (spanRange S n d Z) := fun hd hZImpl => (S.coneMatrixCondition hZImpl).2 _ (coneSpanRange S hd)
    have hxb : IsPolarToInvariants (spanRange S n x (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ spanRange S n b (natDegreeNeEval (g 0) ![E₁, E₂])) :=
      ((S.coneMatrixCondition hU.computableGt).2 _ (Cone.box (coneSpanRange S hx) (coneSpanRange S hb))).1
    rw [(distIdentity_2 hU.pEqZero (fix hx hU.computableGt).1 (fix hb hU.computableGt).1 hxb (fix hx hU.computableGt).2 (fix hb hU.computableGt).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, matrixIdentity_47 S hx hb hU.computableGt, matrixIdentity_47 S hy he hU.snd]
    exact addBound_199 hx hy hb he hyx getDInProof_2
  · exact (iteratedPreimageEqStep S hn hx hy hyx hb he getDInProof_2 hE g hg hF).ge

private theorem spanEqSpanRange_3 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    (boxSum (Finset.range (n + 1)) fun j => boxSum (Finset.range (n + 1)) fun j' => S.G (maxInProof_34 p a c j j') n j E) =
      spanRange S n a E := by
  have hγ : ∀ j j', IsWindowRangeWeight p (maxInProof_34 p a c j j') := filterMax ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), IsWindowRangeWeight p γ → l ≤ n → ∀ E : MixedSampleSpace → ZMod (p ^ n),
      Cone (S.rangeEqTop n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.coneMatrixCondition hE).1
  rw [spanIdentity_25 hK (g := fun j => boxSum (Finset.range (n + 1)) fun j' => S.G (maxInProof_34 p a c j j') n j E) n
    fun j hj => spanMemK hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [LevelLift.spanEqZero_4 (s := Finset.range (n + 1)) (u := fun j' => S.G (maxInProof_34 p a c 0 j') n 0 E)
    fun j' _ => S.valueEqZero_21 (hγ _ _) hE, xIdentity]
  unfold spanRange
  refine ResidueGeometry.spanIdentity fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [addEqRange_4 ha hc m, S.sumEqSpan (fun j' _ => hγ _ _) (by omega) hE]

private theorem spanEqSpanRange_2 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    (boxSum (Finset.range (n + 1)) fun j => boxSum (Finset.range (n + 1)) fun j' => S.G (maxInProof_34 p a c j j') n j' E) =
      spanRange S n c E := by
  have hγ : ∀ j j', IsWindowRangeWeight p (maxInProof_34 p a c j j') := filterMax ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), IsWindowRangeWeight p γ → l ≤ n → ∀ E : MixedSampleSpace → ZMod (p ^ n),
      Cone (S.rangeEqTop n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.coneMatrixCondition hE).1
  rw [spanIdentity_48 hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (maxInProof_34 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [spanIdentity_25 hK (g := fun j' => boxSum (Finset.range (n + 1)) fun j => S.G (maxInProof_34 p a c j j') n j' E) n
    fun j' hj' => spanMemK hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [LevelLift.spanEqZero_4 (s := Finset.range (n + 1)) (u := fun j => S.G (maxInProof_34 p a c j 0) n 0 E)
    fun j _ => S.valueEqZero_21 (hγ _ _) hE, xIdentity]
  unfold spanRange
  refine ResidueGeometry.spanIdentity fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [addEqRange_6 ha hc m, S.sumEqSpan (fun j _ => hγ _ _) (by omega) hE]

private theorem spanRangeEqSpan_3 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (hU : IsUniformLocal (pairVariables L L')) :
    spanRange S n a L ⊞₂ spanRange S n c L' = boxSum (Finset.range (n + 1)) fun j => boxSum (Finset.range (n + 1))
      fun j' => S.G (maxInProof_34 p a c j j') n j L ⊞₂ S.G (maxInProof_34 p a c j j') n j' L' := by
  obtain ⟨ℒ, coneInProof_45, h₁, h₂⟩ := xMembership_7 S hU
  have hγ : ∀ j j', IsWindowRangeWeight p (maxInProof_34 p a c j j') := filterMax ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (maxInProof_34 p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (maxInProof_34 p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← spanEqSpanRange_3 S ha hc hU.computableGt, ← spanEqSpanRange_2 S ha hc hU.snd,
    ← SmulBoxMatrixInfixlData.spanIdentity_5 coneInProof_45 (fun j hj => spanMemK coneInProof_45 fun j' _ => m₁ j hj j')
      (fun j _ => spanMemK coneInProof_45 fun j' hj' => m₂ j' hj' j)]
  refine ResidueGeometry.spanIdentity fun j hj => ?_
  exact (SmulBoxMatrixInfixlData.spanIdentity_5 coneInProof_45 (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem maxIdentity_41 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (j j' : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (maxInProof_34 p a c j j') = maxInProof_34 p a c j j' := by
  funext μ
  rw [mulIdentity_65]
  split_ifs with hμ
  · rfl
  · exact ((filterMax ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem measurableConditionCone {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : MeasurableCondition n (coneInProof_2 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact hm
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact hB μ
    · simp
  · unfold coneInProof_2; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold coneInProof_2; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem distLeE {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    coneInProof_2 j' γ i μ ≤ coneInProof_2 j γ i μ := by
  unfold coneInProof_2; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem rangeLeMatrix_2 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    cardEqT p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (b m - e m)) ≤
      conePairing (spanRange S n a L ⊞₂ spanRange S n c L') (labSpanRange S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := matrixZModZModGt hE g hg
  have getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [spanRangeEqSpan_3 S ha hc hU, matrixIdentity, ← rangeIdentity_102 ha hc hb he getDInProof_2]
  refine le_trans ?_ (matrixBound_2 _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (matrixBound_2 _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have measurableInProof_42 : Measurable (maxInProof_34 p a c j j') := (filterMax (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have hbdImpl : ∀ μ, maxInProof_34 p a c j j' μ ≤ B := fun μ =>
    calc maxInProof_34 p a c j j' μ ≤ maxInProof_29 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ maxInProof_29 p a c 0 μ := antitoneGtMax ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [maxInProof_29, ↓reduceIte]
        exact max_le_max ((leRflZeroMulLe _ μ).trans (hA 0 μ)) ((leRflZeroMulLe _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : MixedSampleSpace → ZMod (p ^ n)}, k ≤ n → IsUniformLocal F →
      S.G (maxInProof_34 p a c j j') n k F = spanRange S n (coneInProof_2 k (maxInProof_34 p a c j j')) F := fun hk hF => by
    rw [spanRangeIdentity_9 S measurableInProof_42 ⟨B, hbdImpl⟩ hk hF, maxIdentity_41 ha hc]
  rw [matrixIdentity, hbl (by omega) hU.computableGt, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact cardLeMatrix_2 S (measurableConditionCone measurableInProof_42 hbdImpl (by omega)) (measurableConditionCone measurableInProof_42 hbdImpl (by omega))
      (fun i μ _ => distLeE h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, boxMidIdentityEq]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact cardLeMatrix_2 S (measurableConditionCone measurableInProof_42 hbdImpl (by omega)) (measurableConditionCone measurableInProof_42 hbdImpl (by omega))
      (fun i μ _ => distLeE h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem matrixEqRange_4 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hca : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (hF : MatrixCondition_2 E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    conePairing (spanRange S n a L ⊞₂ spanRange S n c L') (labSpanRange S n b e E₁ E₂ w) =
      cardEqT p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have getDInProof_2 : ∀ i, ∀ μ ∈ windowRange p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [cardEqT, Finset.range_zero, Finset.sum_empty, add_zero, labSpanRange, lab]
    rw [spanRangeEqZero_2 S, spanRangeEqZero_2 S, spanRangeEqZero_2 S, spanRangeEqZero_2 S, xIdentity]
    simp
  have hnot : ¬ MatrixCondition_2 E₁ E₂ w (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, valuationInProof_86⟩ := addIdentity_134 (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := existsSurjectiveInjEq (zModInfty (p := p) hE v).1 0 1
    have k1Impl := hu ω
    have k2Impl := hu' ω
    have hz : digitAt p 0 (0 : ZMod (p ^ n)) = 0 := by simp [zModIdentity_8]
    rw [h1, hz, mul_zero] at k1Impl
    rw [valuationInProof_86] at k2Impl
    simp only [h1, h2, mul_one, mul_zero, add_zero] at k2Impl
    rw [k1Impl] at k2Impl
    exact (mul_ne_zero u'.ne_zero (zModNeZero_20 hn β.isUnit)) k2Impl.symm
  rw [iteratedPreimageEqStep S hn ha hc hca hb he getDInProof_2 hE g hg hnot]
  exact addEqRange_5 ha hc hb he hca getDInProof_2

end ZeroFreeHalfPlane.Cone
