module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActAct
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard
public import P.ResidueBoxFamilies.UniformVariables.ComapSubmodule3
public import P.ResidueBoxFamilies.UniformVariables.ZModGtFamZMod
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.ValAddOfLtValCastOfLtTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

open Classical in
private theorem univIdentity_71 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : SubmoduleCondition_3 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem cardEqFintypeCardCardSubtype_3 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : SubmoduleCondition_3 f) (hg : SubmoduleCondition_3 g) : SubmoduleCondition_3 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := univIdentity_71 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem actInProof_26 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ finiteIndexInProof : FamImpl w Γ} {y y' : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = finiteIndexInProof.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act finiteIndexInProof y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X modInProof

private theorem actInProof_24 {Γ Δ Θ carrierInProof : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype carrierInProof]
    {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → carrierInProof) (b : carrierInProof → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (distDistBound ρ φ ξ) (distDistBound ρ ψ y) δ := by
  have h' := eNNRealBound h (actAevalIff h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine actInProof_26 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [xIdentity]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [xIdentity]
    rfl

private theorem injectiveGtZMod_11 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zMod_2 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zMod_2] at h'
  exact add_right_cancel h'

private theorem bijectiveGtZMod_10 {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (zMod_2 p.1 d.1, zMod_2 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (injectiveGtZMod_11 d.1 h.1) (injectiveGtZMod_11 d.2 h.2)

theorem zModGt_68 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (a α)) (y : FamImpl w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (zMod_2 b.1 d.1, zMod_2 b.2 d.2))
      (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ Q' (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))))
      (univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y))))
      (δ₁ + oneInProof sc 1 * √(Fintype.card σ)) := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hM0Impl : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have inlInProof_57 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ coefficientNormInProof (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 hT0Impl.le
        _ = sc.T ^ 4 := by ring
    have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ hPowEqPowLePowRight_4
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => logInProof_167 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := actGt h (zModGt_10 (Q₀ := q) (Q := q'))
  have hj : SubmoduleCondition_3 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => zMod_2 p.2.1 p.2.2) :=
    cardEqFintypeCardCardSubtype_3 (toFunInvFunMap (Φ := Unit)) (zModGt_10 (Q₀ := Q₀) (Q := Q'))
  have hn : CondSuccCondition (distDistBound 1 Prod.fst (comapSubmodule _ hj (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (distDistBound 1 Prod.fst (comapSubmodule Prod.snd toFunInvFunMap
        (comapSubmodule _ (zModGt_10 (Q₀ := Q₀) (Q := Q')) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := ProdSubtypeFstEquivSubtypeProdCardTheory.univLeCard_15 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') coefficientNormInProof hq hQ'
  have h2 := FamilyOperations.actInProof_5 (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zMod_2 p.1 d.1, zMod_2 p.2 d.2))
    bijectiveGtZMod_10 hj 1 hn (famGtCard_3 hT hσ logInProof_167 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) inlInProof_57 hτ1
    (by convert hc using 4) h1
  have h3 := actInProof_24 h2 θ Prod.snd Prod.snd (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_11 e)
    (fun _ _ => rfl)
  have h3Impl : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (zMod_2 b.1 d.1, zMod_2 b.2 d.2))
      (famZMod_7 θ Q' (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (famZMod_7 θ q' y) _ :=
    actInProof_26 h3 (fun A => rfl) (fun X => rfl)
  have h4 := actInProof_24 h3Impl 2 Prod.fst Prod.fst (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_11 e)
    (fun _ _ => rfl)
  have h5 := actInProof_24 h4 2 Prod.snd Prod.snd (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_11 e)
    (fun _ _ => rfl)
  have h6Impl := actUnivCard h5 2
  have h7 := actInProof_24 h6Impl θ Prod.fst Prod.fst (fun e x => zMod_2 x e) (fun e => injectiveGtZMod_11 e)
    (fun _ _ => rfl)
  have h8Impl := actUnivCard h7 θ
  refine actInProof h8Impl ?_
  have hb := sqrtLeAdd hT hM0Impl hσ inlInProof_57 le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.valuePos
  have hf1 : 0 ≤ binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end ArtinLSeries.MeanFixTheory
