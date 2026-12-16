import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.FieldPrimcodable
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.ExistsComputableNumberField
import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicNumbersCondition2

namespace ExplicitAbelianVarieties

open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

def MatrixCondition_70 (b n h : ℕ) : Prop := NumberFieldDimCondition_5 b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  MatrixAddSubgroupCondition Λ Ω ∧ NumberFieldExpCondition_3 h Ω ∧ BijectiveCondition (matrixInProof_84 Ω) j ∧ SubringMatrixAddSubgroupCondition j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem existsComputableFactorial : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, ComputableCondition_2 M C → (∀ g, factorialInProof_6 g ∣ M g) →
    ∀ b m D n, factorialInProof_4 (factorialInProof_21 b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → MatrixCondition_70 b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := existsIsIntegralFunctionField
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      towerConstImpl D * (towerConstFactorial_2 b n * (towerConstFactorial_2 b n).factorial + towerConstFactorial_2 b n + 1) := by
    have addBound_2 := computableTowerConst
    have cp : Computable factorialInProof_21 := by
      unfold factorialInProof_21
      fun_prop
    obtain ⟨P, countablePolynomial, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, towerConstFactorial_2 b n = P (n, b) := by
      unfold towerConstFactorial_2
      generalize towerConstImpl = τ, factorialInProof_21 = d at addBound_2 cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize towerConstImpl = τ at addBound_2 ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ 32 * b := by omega
  have g₄ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrixNumberField b n K A σ U t u hb hA hK good x
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal factor.1
  refine ⟨Ω, j, factor, ?_, mapsToIdentity, ?_⟩
  · obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)
    obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := own _ (factorialInProof_21 b + m) M₀ h8Impl
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg metricStrictBound
    have le : n ≤ towerConstFactorial_2 b n := le_add_right le_add_self
    exact (z.ltPowSelf M₀ h8Impl (le_add_left deg) (θ.heightLeFinrank_3 z (hc _ g₁ _ deg)
      (metricStrictBound.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (finrankIdentity_13 (b := factorialInProof_21 b + m) M₀ h8Impl le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (mapsToIdentity.existsSubalgebraAlgebraicIndependent.formDet
    (H := 3 ^ (n * (1 + Y) + D)) M₀ h8Impl (level _) (le_add_right ?_) fun V ⟨hV, N, hN, weierstrassPIdentity⟩ => ?_)).mono le_self_add
  · rw [sumInProof_5, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [weierstrassPIdentity, ← iffAddSubgroupMatrix, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg metricStrictBound
  rw [← y] at metricStrictBound
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mulHeightLePow (θ.heightLeFinrank_3 z (hc _ g₄ _ deg) metricStrictBound)⟩

theorem filterIdentity_2 : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ ComputableMatrixCondition_2 β ∧ ∀ M C, ComputableCondition_2 M C →
    (∀ g, factorialInProof_6 g ∣ M g) → ∀ b n, b ≤ n → factorialRange_2 M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := existsComputableFactorial
  obtain ⟨G, hG, le⟩ := computableBound_2 (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (affineHeightIdeal.computableGtSum (affineHeightIdeal.map (affineHeightIdeal.computableGtRange (affineHeightIdeal.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (MatrixCondition_70 · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (MatrixCondition_70 · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (rangeBound_3 (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem fieldLarge_2 : PrimcodableAlgebraicNumbersCondition_5 := by
  intro _ field
  obtain ⟨β, hβ, s, largeImpl⟩ := filterIdentity_2
  obtain ⟨H, hH, complete⟩ := s.existsComputableNumberField hβ
  obtain ⟨R, hR, search⟩ := fieldInProof_9 field
  have n : Computable fun x : (ℕ × ℕ) × GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers × ℕ => x.2.2 := affineHeightIdeal.snd .snd
  have := hH.comp (n.pair (affineHeightIdeal.add (affineHeightIdeal.add n (affineHeightIdeal.computableGt .fst)) (affineHeightIdeal.snd .fst)))
  refine ⟨_, ComputableConditionCondition.computableGtFlatMap_2 (affineHeightIdeal.computableGtRange (affineHeightIdeal.add (affineHeightIdeal.computableGt .fst) (.const 1)))
    (hR.comp ((affineHeightIdeal.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C algebraicIndependentIdentity p deg metricStrictBound A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, coneInProof_13⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, hValidSmall⟩ := infinitePlaceTable lowInfinitePlace g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, coneInProof_13 A hValidSmall⟩
  · have l := largeImpl _ _ (mulNeZeroTwoNeZeroGt algebraicIndependentIdentity) (factorialDivisibility_2 e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, hValidSmall⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) metricStrictBound ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, coneInProof_13⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, coneInProof_13 A hValidSmall⟩

end ExplicitAbelianVarieties
