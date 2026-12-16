module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ExistsTopGt
public import P.Framework.TensorValuations.LabelSpaceGeometry.DistLeTarget
public import P.Framework.TensorValuations.LiouvilleFlats.DistBound2
public import P.Framework.TensorValuations.LabelSpaceGeometry.DepthCondition
import P.Framework.TensorValuations.LabelSpaceGeometry.ValuationLtOne

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem logBound_429 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (labelledTensor T y') ≤ F.val (labelledTensor T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.logBound_48 T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem logBound_460 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (labelledTensor T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := logBound_429 F T (fun _ => z) y
  rw [F.const T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem cardIdentity_38 (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem logGt_12 {P : Type} (F : TensorValuation P) (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : weierstrassCurveSubmodule → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : weierstrassCurveSubmodule → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * sumMemSubmodule_2 L k τ M x) ≠ 0) :
    F.val (labelledTensor (fun x : weierstrassCurveSubmodule → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * sumMemSubmodule_2 L k τ M x) y) ≤
      #M * F.val (labelledTensor (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (weierstrassCurveSubmodule → ↥Mᶜ → Q) → ℚ := fun u =>
    sumMemSubmodule_2 L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := logBound_460 F R z y ht
  simp only [cardIdentity_38, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (labelledTensor (tensorKroneckerProduct (integralInProof fun _ : ↥M => L 0) R) y) :=
        F.finrankBound (IsRationalTensorRestriction.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [tensorKroneckerProduct, integralInProof, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact algEq L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.mulLeMax _ _ y
    _ ≤ _ := by
      rw [F.integralInProof _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem logBound_313 {P : Type} (F : TensorValuation P) (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : weierstrassCurveSubmodule → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (labelledTensor (expIntegral L k τ) y) ≤
      μ * (F.val (labelledTensor (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have ht0Impl : 0 ≤ t := (F.valueNonneg_14 _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.sumBound_31 y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : expIntegral L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.valueNonneg_3 (labelledTensor (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.valueNonneg_14 (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg ht0Impl hQ)
    nlinarith
  rw [(funext (powersetCardIdentity L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.infinitePlaceLeLogHeight _ y (s := μ * (F.val (labelledTensor (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := logGt_12 F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (logBound_429 F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem logBound_92 {P : Type} (G : IccMaxData P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (τ : GeneratorsCondition g k) (μ : LamDenseIsDenseLamData g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : LamDenseIsDenseLamData g → P) (Φ : MeasureProdCondition g → P)
    (c : LamDenseIsDenseLamData g → weierstrassCurveSubmodule → P) (y : mvPolynomialMatrix g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (labelledTensor (L 0) (c s)) ≤ σ)
    (sumEqZero_6 : ∀ s l, G.d (z s) (Φ (succCastSucc s l)) ≤ 1 / g)
    (hdiagInProof_2 : ∑ s, ∑ l, G.d (G.aMemIntermediateField (z s) (c s l) (1 / g)) (Φ (succCastSucc s l)) ≤ ε * g)
    (hend : ∀ e, G.d (Φ (lastInProof e)) (y e) ≤ ε) :
    G.val (labelledTensor (elimEqMatrix L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have hPolynomialBound : ∀ s, G.val (labelledTensor (expIntegral L k fun c => (τ s c : ℕ)) (Φ ∘ succCastSucc s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.aMemIntermediateField (z s) (c s l) (1 / g)) (Φ (succCastSucc s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := logBound_313 G.toTensorValuation L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ succCastSucc s)
      (fun l => G.aMemIntermediateField (z s) (c s l) (1 / g)) fun l => sumEqZero_6 s l
    have hvImpl := G.toTensorValuation.evalLePow (L 0) (fun _ => z s) (c s) (fun l => G.aMemIntermediateField (z s) (c s l) (1 / g)) hr
      fun l => G.hIccEqMul _ _ _ hr
    rw [G.const (L 0) (fun _ => z s) fun _ _ => rfl] at hvImpl
    have e1 := mul_le_mul_of_nonneg_left hvImpl (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have e3Impl := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.valueNonneg_14 _ _ :
        0 ≤ ∑ l, G.d (G.aMemIntermediateField (z s) (c s l) (1 / g)) (Φ (succCastSucc s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := logBound_429 G.toTensorValuation (elimEqMatrix L τ) (Φ ∘ lastInProof) y
  rw [cardIdentity_38, Fintype.card_fin] at hΦ
  have shrinkInProof := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ lastInProof) e) (y e)) ε fun e _ => hend e
  have hPolynomialBound_2 : G.val (labelledTensor (elimEqMatrix L τ) (Φ ∘ lastInProof)) ≤
      ∑ s, G.val (labelledTensor (expIntegral L k fun c => (τ s c : ℕ)) (Φ ∘ succCastSucc s)) := polynomialBound_5 _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => hPolynomialBound s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum shrinkInProof
  push_cast at hsum shrinkInProof
  have hk := mul_le_mul_of_nonneg_left shrinkInProof (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left hdiagInProof_2 (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem targetLeLog {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (τ : GeneratorsCondition (2 * m * h) k)
      (μ : LamDenseIsDenseLamData (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (TendstoFinsetSumCondition m)) (σ : ℝ), DistBoundDistCondition F.d →
      (∀ α, F.val (labelledTensor (L 0) (target α)) ≤ σ) →
      F.val (labelledTensor (elimEqMatrix L τ) fun e => elimCenterInvariant (existsTop e)) +
          h * k * q * Real.log (Fintype.card Q) * distBound_61 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [distLeTarget (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := distBound_156 (withLpToLp (m := m)) 2 κ two_pos hκ (distBound_6 m)
    (PairCondition.distBoundIdentity_5 hm) PairCondition.isLeDivLeOfLeMulLe
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have algebraMapInProof_146 : 0 ≤ σ := (F.valueNonneg_3 _).trans (hσ fun _ => ⟨0, by omega⟩)
  have realInProof_88 : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have hAddLeB : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : distBound_61 F.d < 8 * √2 - γ
  · have hvImpl := logBound_460 F (elimEqMatrix L τ) (PairCondition.valuationLtOne_4 m) (fun e => elimCenterInvariant (existsTop e)) (t := 4)
      fun e => PairCondition.sizeLePow_14 hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => realInProof_88 s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at hvImpl h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) algebraMapInProof_146
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le hAddLeB
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.isGaloisLeFinrank
    obtain ⟨Φ, hlip, valuationAlgebraMap_5⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, distBound_61, TensorValuation.comapSubmoduleIdentity_4] at hlt; linarith)
    obtain ⟨hst, hend⟩ := hs h hh G i Φ hlip valuationAlgebraMap_5
    exact (add_le_add (logBound_92 G hg L τ μ hμ (fun s => Φ (withLpToLp_3 s)) (fun j => Φ (withLpToLp_2 j))
      (fun s l => i (target (oneLeValuation s) l)) (fun e => i (elimCenterInvariant (existsTop e))) (fun s => hσ (oneLeValuation s))
      (fun s l => (hlip _ _ (PairCondition.addBoundLe s) (PairCondition.isLeAddBoundLe _)).trans
        (PairCondition.fwdAbsSubComm s l).le) hst hend)
      (mul_le_mul_of_nonneg_left (PairCondition.mulBoundInProof_78 hm _ hd) hAddLeB)).trans_eq (by ring)

end GridTensorNetworks

end ArithmeticProofFramework
