import P.SiegelModularVarieties.AnalyticDiscs.NormOneClassToC
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def endInProof_15 (D : Module.End ℝ (DerivationConstLinOrdCases g ℝ)) : Module.End ℝ (DerivationConstLinOrdCases g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem mulIdentity_571 (D : Module.End ℝ (DerivationConstLinOrdCases g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    endInProof_15 D * endInProof_15 D = endInProof_15 D ∧ D * endInProof_15 D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : endInProof_15 D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [endInProof_15, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [endInProof_15]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem addIdentity_610 (D : Module.End ℝ (DerivationConstLinOrdCases g ℝ)) (y : DerivationConstLinOrdCases g ℝ) :
    endInProof_15 D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [endInProof_15, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem continuousGt_26 {y : matrixSymplecticGroup g ℝ → DerivationConstLinOrdCases g ℝ} (h : Continuous y) : Continuous fun a => Dd a a (y a) := by
  have h1 : Continuous fun a : matrixSymplecticGroup g ℝ => kroneckerMapCast a := (matrixInProof_14 ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem continuousGt_14 (y : DerivationConstLinOrdCases g ℝ) : Continuous fun a : matrixSymplecticGroup g ℝ => endInProof_15 (Dd a a) y := by
  simp only [addIdentity_610]
  have h2 := continuousGt_26 (continuousGt_26 (continuous_const (y := y)))
  exact ((continuousGt_26 (continuousGt_26 h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem valueEqZero_565 {n : ℕ} (x : Fin n → DerivationConstLinOrdCases g ℝ) (π : Module.End ℝ (DerivationConstLinOrdCases g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), Bd μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, Bd ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def rowCoordinates : DerivationConstLinOrdCases g ℝ →ₗ[ℝ] (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mulBoundInProof_244 {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → DerivationConstLinOrdCases g ℤ) (hx : ∀ i, Bd B (x i)) (hli : LinearIndependent ℝ fun i => spanInsert (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : Bd μ (∑ i, t i • spanInsert (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' rowCoordinates (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spanInsert, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem powTwoEnd (γ : submoduleAddSubmonoid g) (a : matrixSymplecticGroup g ℝ) (v : DerivationConstLinOrdCases g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))
    (hB : 2 ≤ B) (ha : Bd B a) (b1Impl : Bd E (kroneckerMapCast_2 γ)) (b2Impl : Bd E (kroneckerMapCast_2 γ⁻¹))
    (h1 : Bd η ((Dd (castMatrixMatrix ℝ γ⁻¹ a) (castMatrixMatrix ℝ γ⁻¹ a) ^ 2) (spanInsert v))) :
    Bd ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (endInProof_15 (Dd a a) (spanInsert (kroneckerMapCast_2 γ * v * kroneckerMapCast_2 γ⁻¹))) := by
  have h2 : spanInsert (kroneckerMapCast_2 γ) * (Dd (castMatrixMatrix ℝ γ⁻¹ a) (castMatrixMatrix ℝ γ⁻¹ a) ^ 2) (spanInsert v) * spanInsert (kroneckerMapCast_2 γ⁻¹) =
      (Dd a a ^ 2) (spanInsert (kroneckerMapCast_2 γ * v * kroneckerMapCast_2 γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← spanInsertIdentity_2, ← spanInsertIdentity_2, xIdentity_20, ← spanInsertIdentity,
      ← spanInsertIdentity]
  have c1 : Bd E (spanInsert (kroneckerMapCast_2 γ)) := iffCast.2 b1Impl
  have c2 : Bd E (spanInsert (kroneckerMapCast_2 γ⁻¹)) := iffCast.2 b2Impl
  have h3 := cardInProof_3 (cardInProof_3 c1 h1) c2
  have oneMemPow := monoConditionCard_2 ha
  rw [← hm] at h3 oneMemPow
  rw [h2] at h3
  have powBoundInProof := (((oneMemPow.mul oneMemPow).add (monoConditionEnd.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [endInProof_15, ← smul_mul_assoc, Module.End.mul_apply]
  exact powBoundInProof _ _ h3

theorem valueEqZero_497 {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → DerivationConstLinOrdCases g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, Bd ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

open Pointwise in
theorem gramCard_2 : CoefficientNormExpCondition := by
  intro l1 l2Impl gram _ aevalEqSpan proveClosedDistanceConstraints_2 g
  obtain ⟨c₁, hs⟩ := aevalEqSpan g
  obtain ⟨c₂, hg⟩ := gram ((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := powBoundInProof_26 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ?_⟩
  intro G _ ρ 𝒯 A B η v F hA hB depInProof_133 hvImpl τ hτ hJImpl h0 hη hw
  obtain ⟨hbdImpl, n, w, hn, hWLeD, hli, hspImpl⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hvImpl fun a ha => by
    have h := depInProof_133 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → DerivationConstLinOrdCases g ℤ := fun γ => kroneckerMapCast_2 (ρ false γ) * v * kroneckerMapCast_2 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, oneIdentity_74, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, kroneckerMapCast_2 (ρ false γ) * z * kroneckerMapCast_2 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, mulIdentity_89, mul_assoc]⟩
  have hW : submoduleInProof_67 (Set.range y) = Submodule.span ℝ (Set.range fun i => spanInsert (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := hspImpl γ (hA' γ)
      rwa [submoduleInProof_67, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (Dd (ofRealIdentity (τ false)) (ofRealIdentity (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (submoduleInProof_67 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((proveClosedDistanceConstraints_2 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (submoduleInProof_67 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [subIdentity_12, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have hB2 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have hAevalGt_2 := mulBoundInProof_244 ((hg _ hB2).1 n) (fun i => y (w i)) (fun i => xLePow (hbdImpl _ _ (hWLeD i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at hAevalGt_2
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => mulIdentity_571 _ (powEqZero_9 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, Bd ε (endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert (y (w i))))) →
      ∀ i, endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert (y (w i))) = 0 := by
    intro τ' hτ'
    refine valueEqZero_565 _ _ (hq τ' hτ').1 (fun i => ?_) K ε hAevalGt_2 ?_
    · rw [← hW, addIdentity_610]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have inlInProof_57 := hz τ hτ fun i p q => by
    obtain ⟨L, hL1Impl, hL2, hL3⟩ := hWLeD i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact hL1Impl.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← hL3, List.prod_inv_reverse]⟩
    rw [map_inv, (toRIdentity l2Impl _ (F.mem τ hτ false)).2] at h1
    have hValueNonneg_21 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, b1Impl, b2Impl⟩ := hbdImpl _ _ (hWLeD i)
    refine le_trans (powTwoEnd _ _ v hm hB hJImpl (xLePow b1Impl hBe) (xLePow b2Impl hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) hValueNonneg_21).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → Pt g => ofRealIdentity (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have hallImpl := valueEqZero_497 F.conn (fun τ' i => endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert (y (w i))))
    (fun i => (continuousGt_14 (spanInsert (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ inlInProof_57
  intro τ' hτ'
  have h2 : endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert v) = 0 := by
    have h3 : spanInsert v ∈ submoduleInProof_67 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (hallImpl τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]

end SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
