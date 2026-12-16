module

public import P.GaloisPrimeEstimates.ScaleParameters.Quantitative
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry SubLeftInjLtOfLtOfEqTheory

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → DepTauCardDepData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem vIdentity_66 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := MulModMulRightOfPredOrTheory.aEqB_18 (MulModMulRightOfPredOrTheory.indicatorIdentityLtPow (ZMod.val_lt v) y.val_lt)
    (MulModMulRightOfPredOrTheory.indicatorIdentityLtPow (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := MulModMulRightOfPredOrTheory.fEqG_7 hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem aIdentity_136 {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have heImpl := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact MulModMulRightOfPredOrTheory.indicatorIdentityLtPow hb hx
  have := MulModMulRightOfPredOrTheory.aEqB_18 (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) heImpl
  obtain ⟨h1, h2⟩ := MulModMulRightOfPredOrTheory.fEqG_7 hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem zModGt_21 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :
    IsUniformLocal (fun ω α => (X ω α, submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.hLogBound_2 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.hLogBound_2 α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, morGt, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', morGtHh, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hh2Impl, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ morGt α = morGtHh α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := vIdentity_66 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hvv : morGt = morGtHh := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu hh2Impl hl hx hvv hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hvImpl (Equiv.ofBijective f hf))

private theorem zModGt_20 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :
    IsUniformLocal (fun ω α => (submoduleZMod_42 q ST.hLogBound_2 (fun _ => ST.h) ST.D P X U (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.hLogBound_2 α)),
      submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let eisensteinSeriesUpperHalfPlane : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.hLogBound_2 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.hLogBound_2 α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.hLogBound_2 α)),
      eisensteinSeriesUpperHalfPlane α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, morGt, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', morGtHh, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hh2Impl, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ morGt α = morGtHh α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, toFunFinsupp, mvPolynomialInProof_12⟩ := e
        obtain ⟨e1, e2⟩ := vIdentity_66 mvPolynomialInProof_12
        rw [e1, e2] at eZ toFunFinsupp
        have euImpl := sub_left_inj.1 toFunFinsupp
        rw [euImpl] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), euImpl, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have hvv : morGt = morGtHh := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr hh2Impl hl hx hu hvv hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hvImpl (Equiv.ofBijective f hf))

private theorem expIdentityGt_9 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :
    IsUniformLocal (fun ω α => (X ω α, submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.hLogBound_2 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.hLogBound_2 α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, morGt, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', morGtHh, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hvv, hy⟩ := he
      subst hr hu hvv hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := aIdentity_136 (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have permInProof_12 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx permInProof_12 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hvImpl (Equiv.ofBijective f hf))

theorem submoduleZMod_68 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :
    let Yv := submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := submoduleZMod_42 q ST.hLogBound_2 (fun _ => ST.h) ST.D P X U Yv
    let U₀ : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α) := fun ω α => U ω α - ((P * (Yv ω α).val : ℕ) : ZMod (ST.hLogBound_2 α))
    IsUniformLocal (fun ω α => (Z ω α, U₀ ω α, Yv ω α)) ∧ IsUniformLocal U₀ ∧
      (∀ α, IsDeterminedBy (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, Yv ω α))) ∧
      (∀ α, IsUniformLocal (pairVariables (fun ω => X ω α) (fun ω => Yv ω α))) ∧
      ∀ α, eventProbability (fun ω => lieLeNorm (fun ω => X ω α) ω ≠ lieLeNorm (fun ω => Z ω α) ω + lieLeNorm (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro Yv Z U₀
  have hT : IsUniformLocal (fun ω α => (Z ω α, U₀ ω α, Yv ω α)) := zModGt_20 ST X Rx U V₀ H L Y₀ hvImpl
  have hXY : IsUniformLocal (fun ω α => (X ω α, Yv ω α)) := zModGt_21 ST X Rx U V₀ H L Y₀ hvImpl
  have corollariesInProof_536 : IsUniformLocal U := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hvImpl))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (Yv ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, submoduleZMod_42]
    ring
  refine ⟨hT, ?_, ?_, fun α => (iffCardSubmoduleIndep.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.hLogBound_2 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.hLogBound_2 α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, toFunFinsupp, mvPolynomialInProof_12⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (Yv ω α).val : ℕ) : ZMod (ST.hLogBound_2 α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (Yv ω' α).val : ℕ) : ZMod (ST.hLogBound_2 α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, toFunFinsupp, mvPolynomialInProof_12]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, mvPolynomialInProof_12]
  · intro α
    have hValLt : IsUniformLocal (fun ω => Z ω α) := ExportDependsOnTheory.submoduleSubmoduleHA ((iffCardSubmoduleIndep.1 hT).1 α)
    have hXIdentity_5 : IsUniformLocal (fun ω => U ω α) := (iffCardSubmoduleIndep.1 corollariesInProof_536).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have hq0Impl : (0 : ℝ) ≤ ST.hLogBound_2 α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.hLogBound_2 α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.hLogBound_2 α := ST.hPowLeSc α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.hLogBound_2 α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 hq0Impl
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.hLogBound_2 α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.hPowBound_20 α
    have hb := MulModMulRightOfPredOrTheory.zModLeAdd_3 (P := (P : ℕ)) (Y := fun ω => Yv ω α) hValLt hXIdentity_5 (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem cardBound_55 (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :
    IsUniformLocal (submoduleZMod_43 ST V₀ H L) ∧ ∀ α, eventProbability (fun ω => submoduleZMod_49 (fun _ => ST.h) ST.D (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀)
      (submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀) ω α ≠ submoduleZMod_43 ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : IsUniformLocal (pairVariables U (pairVariables V₀ (pairVariables H L))) := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hvImpl)
  refine ⟨MulModMulRightOfPredOrTheory.zModGt_38 hG, fun α => ?_⟩
  have rpowNonneg_3 : IsUniformLocal H := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule (ExportDependsOnTheory.submoduleHASubmodule hG))
  have hH : IsUniformLocal (fun ω => H ω α) := (iffCardSubmoduleIndep.1 rpowNonneg_3).1 α
  have hb := MulModMulRightOfPredOrTheory.zModBound_13 (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem locBound (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, ZMod ST.h) (L : MixedSampleSpace → ∀ α, ZMod (ST.D α))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)))
    (valLt_2 : mixedRenamingGroup)
    (hLocEqZ : moveVar valLt_2 (submoduleZMod_42 q ST.hLogBound_2 (fun _ => ST.h) ST.D P X U (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀)) =
      submoduleZMod_42 q ST.hLogBound_2 (fun _ => ST.h) ST.D P X U (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀))
    (hLocEqU : moveVar valLt_2 U = U) (hLocGt_2 : moveVar valLt_2 (submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀) = submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀)
    (hYBound_2 : moveVar valLt_2 (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀) =
      submoduleZMod_49 (fun _ => ST.h) ST.D (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀) (submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀)) :
    IsUniformLocal (fun ω α => (X ω α, submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, eventProbability (fun ω => moveVar valLt_2 X ω α ≠ mvPolynomialPolynomial_2 (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨expIdentityGt_9 ST X Rx U V₀ H L Y₀ hvImpl, fun α => ?_⟩
  have hSubmoduleZModIdentity_9 : IsUniformLocal (fun ω => submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    ExportDependsOnTheory.submoduleHASubmodule ((iffCardSubmoduleIndep.1 (zModGt_21 ST X Rx U V₀ H L Y₀ hvImpl)).1 α)
  set Yv := submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ with topInProof_64
  set W := submoduleZMod_46 (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := submoduleZMod_42 q ST.hLogBound_2 (fun _ => ST.h) ST.D P X U Yv with hZImpl
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (Yv ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [hZImpl]
    simp only [submoduleZMod_42]
    ring
  have hX' : ∀ ω, moveVar valLt_2 X ω α = X ω α + (((P : ℕ) * (Yv ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (Yv ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (valLt_2.1.symm ω) α = Z ω α := congrFun (congrFun hLocEqZ ω) α
    have toFunFinsupp : U (valLt_2.1.symm ω) α = U ω α := congrFun (congrFun hLocEqU ω) α
    have mvPolynomialInProof_12 : Yv (valLt_2.1.symm ω) α = Yv ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun hYBound_2 ω) α
    show X (valLt_2.1.symm ω) α = _
    rw [k (valLt_2.1.symm ω), eZ, toFunFinsupp, mvPolynomialInProof_12, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := MulModMulRightOfPredOrTheory.addBound_118 (X := fun ω => X ω α) (X' := fun ω => moveVar valLt_2 X ω α)
    (W := fun ω => W ω α) hSubmoduleZModIdentity_9 hX' hM
  convert hb using 6
  push_cast
  ring

end ZeroFreeHalfPlane
