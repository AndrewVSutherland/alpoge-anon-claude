import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

private theorem sizeOneLePowLe {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hpowImpl : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul hpowImpl (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.h := by
  have := sizeOneLePowLe hL
  unfold LiftData.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem logIdentity_70 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : L.logInProof = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 0 < L.U)
  unfold LiftData.logInProof LiftData.h
  field_simp

private theorem logNonneg_7 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.logInProof := by
  rw [logIdentity_70 hL]
  exact mul_nonneg (by positivity) (valueNonneg_58 hL)

private theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity

private theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1

private theorem mulBoundInProof_192 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 2 * L.J ≤ L.μ₁ := by
  have hJImpl := sizeOneLePowLe hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowImpl : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) hpowImpl
  linarith [hL.lamBinEntropy_2.2.2.1]

private theorem unfoldMulLeMulOfNonnegRight (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → submoduleInProof_16} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SubmoduleFinrankBoundCondition Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SubmoduleFinrankBoundCondition Z w a y e' p' m' := by
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHeightInProof_8 => ⟨(hq P hP logHeightInProof_8).1, fun E hE => ((hq P hP logHeightInProof_8).2 E ?_).trans he⟩⟩
  unfold ZModCondition at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem levelInProof_3 (hb : SubmoduleFamCondition) {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → submoduleInProof_16} {z : 𝒜 → ℝ} (hZImpl : LocMeasureCondition Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.FamImpl Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowImpl : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have inlInr : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hZImpl).1 L.S hz P hP
  unfold ZModCondition at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem elimInProof_119 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    inlInr_5 (cardIffValuationIdentity (n := n) o) (cardIffValuationIdentity o') = cardIffValuationIdentity (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem unfoldInProof_17 (hlb : BaseLiftCondition) (hL : L.FieldIdentitySubmatrixCondition) (hw : ∀ P, MatrixCondition_2 P w) :
    L.CosSinDistCondition z w 0 0 0 := by
  classical
  have h0 : cardIffValuationIdentity (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [cardIffValuationIdentity]
  unfold LiftData.CosSinDistCondition
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem unfoldHc (hlb : BaseLiftCondition) (hL : L.FieldIdentitySubmatrixCondition) (h : L.CosSinDistCondition z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.CosSinDistCondition z w o D' c' := by
  classical
  unfold LiftData.CosSinDistCondition at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.hValueNonneg_3
  have h2 := mul_le_mul_of_nonneg_right hc' (logNonneg_7 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (valueNonneg_58 hL)
  linarith

private theorem unfoldLeSucc (hlb : BaseLiftCondition) (hL : L.FieldIdentitySubmatrixCondition) (h : L.CosSinDistCondition z w o D c) :
    L.CosSinDistCondition z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftData.CosSinDistCondition at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have hpowImpl : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right hpowImpl hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hInfinitePlaceIdentity_2 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.logInProof := by
    unfold LiftData.logInProof
    rw [le_div_iff₀ hInfinitePlaceIdentity_2]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [valueNonneg_58 hL]

private theorem unfoldInProof_15 (hlb : BaseLiftCondition) (hL : L.FieldIdentitySubmatrixCondition) (h : L.CosSinDistCondition z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.CosSinDistCondition z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftData.CosSinDistCondition at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [cardIffValuationIdentity, ho q.1 hq]

private theorem matrixInProof_570 [DecidableEq σ] (hmkImpl : NumberFieldCondition_3) (hb : SubmoduleFamCondition) (sumBound : MatrixMatrixConditionCondition)
    (hL : L.FieldIdentitySubmatrixCondition) (h : L.CosSinDistCondition z w o D c) (g : Matrix σ σ A.idealMvPowerSeries) (ho : ∀ α, o α ≤ n)
    (hdetImpl : g.det ≠ 0) (differentiableOnEqExp : normFinrank g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.CosSinDistCondition z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftData.CosSinDistCondition LiftData.Lift SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.MatrixConditionZModCondition at *
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hfam := levelInProof_3 hb hL hZImpl hz hN
  refine ⟨y, ⟨xEqZero, isIntegralZMod, ?_⟩, ?_⟩
  · push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  · have hunit := (hmkImpl L.S).unit g.det L.J hdetImpl differentiableOnEqExp
    refine (hmkImpl L.S).mono ((hmkImpl L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [mulBoundInProof_192 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, distInProof_12⟩ := hfam P hP
      refine ⟨(sumBound L.S P w E₀ o g hP hfr distInProof_12.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(sumBound L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [valueNonneg_78 L]

private theorem arithmeticUnfold_2 (hb : SubmoduleFamCondition) (hf : SubmoduleSubgroupEquivCondition) (algebraMapAdjoinRoot : RankInjOnCondition) (hL : L.FieldIdentitySubmatrixCondition)
    (h : L.CosSinDistCondition z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.idealMvPowerSeries) (hf' : Function.Injective f) (hw : ∀ α v, natDegreeIdentity w α v = natDegreeIdentity w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.CosSinDistCondition (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureIdentity, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hZLoc⟩ := Arithmetic.E.arithmeticElimInr
  unfold LiftData.CosSinDistCondition LiftData.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := boxMeasureIdentity ∅ z
  have hV0 : LocMeasureCondition V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, valueEqZero_39])⟩
  have hVfImpl : LocMeasureCondition (V ∘ f) (z ∘ f) 0 := unfoldMeasure V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := hZLoc (V ∘ f) Z' (z ∘ f) 0 0 hVfImpl hZ'
  obtain ⟨y, ⟨xEqZero, -, valueEqZero_14⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.logInProof + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  have hrep : L.S.SubmoduleFinrankBoundCondition V w ((1 : ℝ≥0) • cardIffValuationIdentity o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith [hL.arithmeticOrder.1]) le_rfl
  have hoff : subalgebraMvPolynomial (submoduleInProof_21 g (eNNRealIdentity (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold subalgebraMvPolynomial at hg ⊢
    exact hg.trans (by linarith [hL.arithmeticOrder.1])
  have hHf_2 : TopBotCondition (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (cardIffValuationIdentity o q : ℝ) ≤ L.U := (algebraMapAdjoinRoot L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (cardIffValuationIdentity o) y g 1 _ _ _ one_pos xEqZero hD
    hrep (levelInProof_3 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hHf_2 hcard hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [valueNonneg_78 L]
  · push_cast
    linarith [valueNonneg_10 hL]

private theorem elimInProof_100 (hlb : BaseLiftCondition) (hls : BoundedDegreeCondition) (hL : L.FieldIdentitySubmatrixCondition) (h : L.CosSinDistCondition z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.idealMvPowerSeries} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.CosSinDistCondition z' w' o' D' c')
    (hok : L.SubringLamCondition (Sum.elim z z') (cardIffValuationIdentity (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logInProof) (c + c')) :
    L.CosSinDistCondition (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨unfoldMeasure, -⟩ := Arithmetic.E.arithmeticElimInr
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 2 ≤ L.U)
  have h0 := valueNonneg_58 hL
  have mulMemOfReal : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.logInProof / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [logIdentity_70 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hok.logLeFinrank
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hok.logLeFinrank
  unfold LiftData.CosSinDistCondition at *
  intro Z hZImpl
  have locInProof_66 : LocMeasureCondition (Z ∘ Sum.inl) z 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inl
  have hInrEqElim : LocMeasureCondition (Z ∘ Sum.inr) z' 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inr
  obtain ⟨y₁, ⟨hHf_6, -, hShort⟩, -⟩ := h _ locInProof_66
  obtain ⟨y₂, ⟨hHf_7, -, hShort_2⟩, -⟩ := h' _ hInrEqElim
  have n₁ := A.valueNonneg_4 hHf_6
  have n₂ := A.valueNonneg_4 hHf_7
  have hl₁ : L.Lift z w (cardIffValuationIdentity o) (L.S.κ * D + c * L.logInProof + L.logInProof / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have hl₂ : L.Lift z' w' (cardIffValuationIdentity o') (L.S.κ * D' + c' * L.logInProof + L.logInProof / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have e : L.S.κ * D + c * L.logInProof + L.logInProof / 2 + (L.S.κ * D' + c' * L.logInProof + L.logInProof / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.logInProof := by
    push_cast
    ring
  have hok' := hok
  rw [← e, ← elimInProof_119 o o'] at hok'
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [mulMemOfReal c hc])
    (by linarith [mulMemOfReal c' hc']) hok' hl₁ hl₂
  rw [e, elimInProof_119 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hZImpl
  push_cast
  linarith [logNonneg_7 hL]

theorem sumBoundUnfold : CardConditionCondition_12 := by
  intro hmkImpl _ hb hf hlb hls algebraMapAdjoinRoot sumBound A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨unfoldInProof_17 hlb hL, fun h => ⟨fun _ _ hD hc => unfoldHc hlb hL h hD hc,
    unfoldLeSucc hlb hL h,
    fun g ho hdetImpl differentiableOnEqExp hg hz hN => matrixInProof_570 hmkImpl hb sumBound hL h g ho hdetImpl differentiableOnEqExp hg hz hN,
    fun f hf' ho => unfoldInProof_15 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => arithmeticUnfold_2 hb hf algebraMapAdjoinRoot hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ hok h' => elimInProof_100 hlb hls hL h h' hok⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
