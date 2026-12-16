module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringKaehlerCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
open NumberField IsDedekindDomain Module

def valuationSubringInProof_16 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K)
    (h : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K where
  toSubring := O.toSubring
  mem_or_inv_mem' := h

section FiniteDimensionalSubalgebraCondition
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem maximalIdealEqWithZero {c : L} (hc : c ≠ 0) : w.valuation L c = WithZero.exp (-placeOrder w c) := by
  unfold placeOrder
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hc)]

theorem valuationIffNumberField {c : L} (hc : c ≠ 0) : w.valuation L c ≤ 1 ↔ 0 ≤ placeOrder w c := by
  rw [maximalIdealEqWithZero w hc, WithZero.exp_le_one_iff, neg_nonpos]

theorem valuationSubringIff {c : L} (hc : c ≠ 0) : w.valuation L c < 1 ↔ 0 < placeOrder w c := by
  rw [maximalIdealEqWithZero w hc, WithZero.exp_lt_one_iff, neg_lt_zero]

theorem placeOrderIdentity {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder w (x * y) = placeOrder w x + placeOrder w y := by
  unfold placeOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem placeOrderIdentity_2 (x : L) : placeOrder w x⁻¹ = -placeOrder w x := by
  unfold placeOrder
  rw [map_inv₀, WithZero.log_inv]

theorem placeOrderIdentity_3 (x : L) (k : ℤ) : placeOrder w (x ^ k) = k * placeOrder w x := by
  unfold placeOrder
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem idealNeZero_2 : (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem placeOrderPos : 0 < placeOrder w (Ideal.absNorm w.asIdeal : L) := by
  have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
  have h' : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by simpa using h
  exact (valuationSubringIff w (idealNeZero_2 w)).1 h'

end FiniteDimensionalSubalgebraCondition

section HermiteCondition
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

theorem valuationIff_71 (h : IsAbovePlace w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have key := h c⁻¹
  rw [map_inv₀, valuationSubringIff _ (inv_ne_zero hc'), valuationSubringIff _ (inv_ne_zero hc),
    placeOrderIdentity_2, placeOrderIdentity_2] at key
  rw [valuationIffNumberField _ hc', valuationIffNumberField _ hc]
  constructor
  · intro h1; by_contra h2; push_neg at h2; have := key.2 (by omega); omega
  · intro h1; by_contra h2; push_neg at h2; have := key.1 (by omega); omega

theorem placeOrderIdentity_5 (h : IsAbovePlace w w') :
    ∃ e : ℤ, 0 < e ∧ ∀ y : L, y ≠ 0 → placeOrder w' (algebraMap L L' y) = e * placeOrder w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hpo : placeOrder w π = 1 := by
    unfold placeOrder
    rw [hπ]
    rfl
  have hπ' : algebraMap L L' π ≠ 0 := (map_ne_zero _).2 hValueNeZero
  refine ⟨placeOrder w' (algebraMap L L' π), ?_, fun y hy => ?_⟩
  · rw [← valuationSubringIff _ hπ', h π, valuationSubringIff _ hValueNeZero, hpo]
    exact one_pos
  set k := placeOrder w y
  set u := y * π ^ (-k) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hy (zpow_ne_zero _ hValueNeZero)
  have hpu : placeOrder w u = 0 := by
    rw [hu, placeOrderIdentity _ hy (zpow_ne_zero _ hValueNeZero), placeOrderIdentity_3, hpo]
    ring
  have hu' : algebraMap L L' u ≠ 0 := (map_ne_zero _).2 hu0
  have h1 := (valuationIff_71 h u).2 ((valuationIffNumberField _ hu0).2 hpu.ge)
  have h2 := (valuationIff_71 h u⁻¹).2 ((valuationIffNumberField _ (inv_ne_zero hu0)).2
    (by rw [placeOrderIdentity_2, hpu]; rfl))
  rw [valuationIffNumberField _ hu'] at h1
  rw [map_inv₀, valuationIffNumberField _ (inv_ne_zero hu'), placeOrderIdentity_2] at h2
  have hyuImpl : y = u * π ^ k := by
    rw [hu, mul_assoc, ← zpow_add₀ hValueNeZero, neg_add_cancel, zpow_zero, mul_one]
  rw [hyuImpl, map_mul, map_zpow₀, placeOrderIdentity _ hu' (zpow_ne_zero _ hπ'), placeOrderIdentity_3,
    mul_comm (placeOrder w' (algebraMap L L' π)) k]
  omega

end HermiteCondition

theorem exteriorPowerEqMatrix {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (a : Fin n → Fin n → R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun j => ∑ k, a j k • v k) = (Matrix.of a).det • exteriorPower.ιMulti R n v := by
  let e := Pi.basisFun R (Fin n)
  let F := (exteriorPower.ιMulti R n (M := M)).compLinearMap (Fintype.linearCombination R v)
  have hF : F = e.det.smulRight (F e) := by
    refine e.ext_alternating fun u hu => ?_
    let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu)
    have hσ : (fun i => e (u i)) = e ∘ σ := rfl
    rw [hσ, AlternatingMap.smulRight_apply, F.map_perm, e.det.map_perm, e.det_self]
    simp
  have hSubIdentity_3 : F e = exteriorPower.ιMulti R n v := by
    simp [F, e, Fintype.linearCombination_apply, Pi.single_apply]
  have := congrArg (fun G => G a) hF
  simp only [AlternatingMap.smulRight_apply, Pi.basisFun_det_apply, hSubIdentity_3, e] at this
  rw [← this]
  simp [F, Fintype.linearCombination_apply]

theorem adjoinEqSum {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (O : Set K)
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (T : Fin g → K)
    (hspanImpl : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
      KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) (y : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K y = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hO y with h | h
  · obtain ⟨a, -, ha⟩ := hspanImpl y h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := hspanImpl _ h
    refine ⟨fun i => -y ^ 2 * a i, ?_⟩
    have hinv := (KaehlerDifferential.D L K).leibniz_inv y⁻¹
    rw [inv_inv] at hinv
    rw [hinv, ha, Finset.smul_sum]
    simp only [smul_smul]

theorem kaehlerDifferentialEqAlgebraMap {L₁ K₁ L₄ mvPolynomialInProof_61 : Type} [Field L₁] [Field K₁] [Field L₄] [Field mvPolynomialInProof_61]
    [Algebra L₁ K₁] [Algebra L₁ L₄] [Algebra L₄ mvPolynomialInProof_61] [Algebra K₁ mvPolynomialInProof_61] [Algebra L₁ mvPolynomialInProof_61]
    [IsScalarTower L₁ K₁ mvPolynomialInProof_61] [IsScalarTower L₁ L₄ mvPolynomialInProof_61] {g : ℕ} (T : Fin g → K₁) (y : K₁) (a : Fin g → K₁)
    (h : KaehlerDifferential.D L₁ K₁ y = ∑ i, a i • KaehlerDifferential.D L₁ K₁ (T i)) :
    KaehlerDifferential.D L₄ mvPolynomialInProof_61 (algebraMap K₁ mvPolynomialInProof_61 y) =
      ∑ i, algebraMap K₁ mvPolynomialInProof_61 (a i) • KaehlerDifferential.D L₄ mvPolynomialInProof_61 (algebraMap K₁ mvPolynomialInProof_61 (T i)) := by
  have := congrArg (KaehlerDifferential.map L₁ L₄ K₁ mvPolynomialInProof_61) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [map_smul, KaehlerDifferential.map_D] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul mvPolynomialInProof_61 (a i) _).symm

theorem toFinsetFinsumEqSum : NumberFieldTopFormModelCondition_18 := by
  intro g L K _ _ _ _ m ℓ hfin hle
  classical
  set s := hfin.toFinset
  have hs : ∀ w ∉ s, ℓ w = 0 := fun w hw => by simpa [s] using hw
  rw [finsum_eq_sum ℓ hfin]
  have e₁ : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  set P := ∑ w ∈ s, max (ℓ w) 0
  set Q := ∑ w ∈ s, max (-ℓ w) 0
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hAevalGtElim : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpos : ENNReal.ofReal P ≤ ∑' w, (m.eReal_2 w).toENNReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (ENNReal.sum_le_tsum s)
    rw [← e₁, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal (hle w)
  have hneg : ∑' w, (-m.eReal_2 w).toENNReal ≤ ENNReal.ofReal Q := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    calc ∑' w, (-m.eReal_2 w).toENNReal ≤ ∑' w, ENNReal.ofReal (-ℓ w) := ENNReal.tsum_le_tsum fun w => by
          rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
          exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle w))
      _ = ∑ w ∈ s, ENNReal.ofReal (-ℓ w) := tsum_eq_sum fun w hw => by
          rw [hs w hw, neg_zero, ENNReal.ofReal_zero]
      _ = _ := Finset.sum_congr rfl fun w _ => e₁ _
  unfold TopFormModel.eReal_4
  calc ((∑ w ∈ s, ℓ w : ℝ) : EReal) = (ENNReal.ofReal P : EReal) - (ENNReal.ofReal Q : EReal) := by
        rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hP0, max_eq_left hAevalGtElim,
          ← EReal.coe_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun w _ => (max_zero_sub_max_neg_zero_eq_self (ℓ w)).symm)
    _ ≤ _ := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos)
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg)

end Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
