module

public import P.ResidueBoxFamilies.ProductApproximation.ZModNeZero
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.ProductApproximation.PushGtInl
public import P.ResidueBoxFamilies.ProductApproximation.Submodule2
public import P.ResidueBoxFamilies.ProductApproximation.Submodule

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition

namespace ActBijectiveIdTheory

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def inlAbsurd {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, NeZeroFamZModCellData w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ univFilter_16 σ₁ σ₀ → NeZeroFamZModCellData w sc (elimInl_5 q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [univFilter_16])
  | Sum.inr i, _ => ζ' i

theorem sumEqInr_3 (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ univFilter_16 σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [univFilter_16, Finset.sum_filter, Fintype.sum_sum_type]

theorem sumEqInr (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ univFilter_16 σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ univFilter_16 σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [univFilter_16, Finset.mul_sum]

theorem logBound_609 (N : ℕ) (q submoduleInProof_35 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (submoduleInProof_35 α)]
    (hle : ∀ i, (submoduleInProof_35 (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (ZModSubmoduleCarrier N (univFilter_16 σ₁ σ₀) q submoduleInProof_35)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hSubmoduleEqPosOfNeZero_2 : ∀ α, (0 : ℝ) < submoduleInProof_35 α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (submoduleInProof_35 α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (hSubmoduleEqPosOfNeZero_2 _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ univFilter_16 σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (submoduleInProof_35 k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ univFilter_16 σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [univFilter_16] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (hSubmoduleEqPosOfNeZero_2 _).ne']
          have := Real.log_le_log (hSubmoduleEqPosOfNeZero_2 _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [sumEqInr N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem zModIdentity_233 (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (Sum.inl i, l)))).val = x.val := by
  have hB : isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [isClosedLe, univFilter_16]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem bijectiveGtZMod_4 {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => zMod_50 t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [zMod_50] using this
  · funext k
    simp [zMod_50]

theorem zModIdentity_228 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    zModUnivFilter N q q' (zMod_50 t p.1 d, p.2) = zMod_50 (elimAlgebraMap_2 t) (zModUnivFilter N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [isClosedLe, univFilter_16]
    simp only [zModUnivFilter, zMod_50, elimAlgebraMap_2, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [zModUnivFilter, zMod_50, elimAlgebraMap_2]

end ActBijectiveIdTheory

theorem existsNeZeroFrame (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.AtTopMeasureCondition sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, NeZeroFamZModCellData w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : MixedSampleSpace → ZMod (q' i)), IsUniformLocal X →
        |radius ((ζ' i).Y X) ^ 2 - rangeIoi sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : FamImpl w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : MixedSampleSpace → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (y.Y X) R D o ∧
        dist (y.Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (SubmoduleSystemMatrixCondition S₁ realInProof_39 : ℝ), ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, rangeIoi_8 sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    ∃ (submoduleInProof_35 : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (submoduleInProof_35 α)) (y' : FamImpl w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = famZMod_12 N q q' submoduleInProof_35 y (S ^ 10).toNNReal ∧
      CondSuccCondition y' (FamImpl.productSubmodules fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toFamImpl)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      RationalPointInProof y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + realInProof_39)
        (D - N * ∑ i : σ₀, rangeIoi_8 sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition)
        (o + 2 / sc.T + 2 * realInProof_39) ∧
      (∀ subringInProof_5 Λ em : ℝ, distLeAdd y subringInProof_5 Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ subringInProof_5 →
        distLeAdd y' subringInProof_5 (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : FamImpl w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le zMod_65 ξ y δ → Le zMod_2 ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : FamImpl w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (zMod_50 (elimAlgebraMap_2 t)) y ζ δ → Le (zMod_50 t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := existsNeZeroFrame_2 hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z separableInProof_20 σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M hMStrictBound hMeasureLeAdd sinInProof_4 q' _ helpersInProof realInProof_54 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 hbalanced hONonneg_2 hSqrtBoundIdentity hε0 hSubMemPow SubmoduleSystemMatrixCondition S₁ realInProof_39 hr hS₁ logInProof_149 hMatrixZModEqZMod
  obtain ⟨submoduleInProof_35, hNBound_4, -, hSubmoduleEqBy_3, -, prodMulDistribHprod⟩ := hc w hw sc g S z separableInProof_20 (σ₁ ⊕ σ₀) N a q Ω hF J M hMStrictBound hMeasureLeAdd sinInProof_4
    (univFilter_16 σ₁ σ₀) (elimInl_5 q q')
    (by
      rintro (i | i) hi
      · simp [univFilter_16] at hi
      · simpa [elimInl_5] using helpersInProof i)
    (by
      rintro (i | i) hi
      · simp [univFilter_16] at hi
      · simpa [elimInl_5] using realInProof_54 i)
    (ActBijectiveIdTheory.inlAbsurd ζ')
    (by
      rintro (i | i) hi X hX
      · simp [univFilter_16] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 hbalanced hONonneg_2 hSqrtBoundIdentity hε0 hSubMemPow
  have hS0 : 0 ≤ S := by linarith [separableInProof_20.hOneLeZ, separableInProof_20.mulLeDim]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have hSLeMul_2 : ∑ α ∈ univFilter_16 σ₁ σ₀, rangeIoi_8 sc.n (a α) *
        (Real.log (q α) - Real.log (elimInl_5 q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, rangeIoi_8 sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    ActBijectiveIdTheory.sumEqInr_3 _
  refine ⟨submoduleInProof_35, hNBound_4, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have inlInr : CondSuccCondition (famZMod_13 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y (S ^ 10).toNNReal) _ _ :=
      fun Z hZImpl => (prodMulDistribHprod Z hZImpl).1
    have h1 := CondSuccCondition.push (CondSuccCondition.comapSubmodule (submoduleCondition_20 N q q') inlInr) X hX
    have h2 := NeZeroZModTheory.pushGtInl N q q'
      (fun k => (ActBijectiveIdTheory.inlAbsurd ζ' k.1.1 k.2).toFamImpl) (fun α => (J α).toFamImpl) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have hR0Impl : RationalPointInProof (famZMod_13 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y (S ^ 10).toNNReal) _ _ _ :=
      fun Z hZImpl => (prodMulDistribHprod Z hZImpl).2
    rw [hSLeMul_2] at hR0Impl
    exact rationalPointPush hr hS₁ hMatrixZModEqZMod (rationalPointComapSubmodule (submoduleCondition_20 N q q') hR0Impl)
  · intro subringInProof_5 Λ em hm hValuationIdentity_2
    have hle : ∀ i, (submoduleInProof_35 (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := hSubmoduleEqBy_3 (Sum.inr i) (by simp [univFilter_16])
      have h1 : (1 : ℝ) ≤ ((elimInl_5 q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ logInProof_149
      have h0 : (0 : ℝ) ≤ submoduleInProof_35 (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (ActBijectiveIdTheory.logBound_609 N q submoduleInProof_35 hle).trans hValuationIdentity_2
    have h := pushInProof_5 (comapSubmodule_4 (submoduleCondition_20 N q q')
      (NeZeroZModTheory.submoduleInProof_456 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := actGt
      (NeZeroZModTheory.submoduleInProof_478 N q q' submoduleInProof_35 y (S ^ 10).toNNReal ξ δ h) (submoduleCondition_20 N q q')
    refine pushInProof_2 (hMap_290 := zMod_2) (fun B p => ?_) h1
    funext k
    simp only [zMod_65, zMod_2, zModUnivFilter]
    rw [ActBijectiveIdTheory.zModIdentity_233]
  · intro Δ _ ζ t δ h
    have h1 := zModSubmodule_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y (S ^ 10).toNNReal ζ (elimAlgebraMap_2 t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [univFilter_16] at hk
        · rfl) δ h
    have hb := ActBijectiveIdTheory.bijectiveGtZMod_4 (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := ActHcommTheory.actComapSubmodule h1 (submoduleCondition_20 N q q')
      (act' := fun p d => (zMod_50 t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (ActBijectiveIdTheory.zModIdentity_228 t)
    exact pushInProof (hMap_290 := zMod_50 t) hb (fun p d => rfl) h2

end ArtinLSeries.CutOutInWeightImpl
