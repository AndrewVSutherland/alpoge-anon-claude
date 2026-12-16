module
public import P.Framework.DyadicCycleBound.SumProductFormulas.Control
import P.Framework.DyadicCycleBound.SumProductFormulas.CardBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleInProof_23 submoduleInProof_49 subgroupInProof ι : Type} [Fintype submoduleInProof_49] [Fintype subgroupInProof]

lemma submoduleProdCongrGt {matrixSubmodule_2 Ls submoduleInProof_25 : Type} [Fintype matrixSubmodule_2] {l : ℕ} {E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3} {leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F}
    {tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)} {v : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3} (h : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v) (τ : Equiv.Perm matrixSubmodule_2) :
    MatrixSubmoduleSubmoduleCondition E (fun j => leCiSupBddAboveRangeLe (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : matrixSubmodule_2 × submoduleInProof_25 → Prop, (∃! s : matrixSubmodule_2 × submoduleInProof_25, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl submoduleInProof_25)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛} {padicIntDistinct : Option submoduleInProof_49 ↪ (Option subgroupInProof → F)} {TwoFamGenSymData : (ι → F) → Prop}
  {leCiSupBddAboveRangeLe : (ι → F) → 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
  {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (ι → F) → (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} {s N q σ : ℕ}

lemma equivLeBind (hF : submoduleInProof_4 s fun x => elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card subgroupInProof + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.matrixSubmodule_2,
    submoduleInProof_4 (s + N * q ^ 50) (fun x => elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (fun j => leCiSupBddAboveRangeLe x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.submoduleInProof_25 := by
  have hPowEqLeSelfPow_4 : 10 ^ 5 ≤ q := by omega
  have hIdealIdentity_15 : σ ≤ q := by omega
  have hR : card 𝓛.matrixSubmodule_2 * card (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ≤ N * q := h1.cardLeMul_2 (by omega)
  let ac : 𝓛.submoduleInProof_25 ↪ 𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let equivPerm : (zMod 𝓛.T × 𝓛.TwoNegCondition) × Fin (𝓛.H + 1) ≃ 𝓛.matrixSubmodule_2 :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := submoduleInProof_4.cardBound_30 (q := q ^ 2) equivPerm ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have hPowEqPowLePowRight_218 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have hSqrtEqMulNonneg_2 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at hPowEqPowLePowRight_218 hSqrtEqMulNonneg_2
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ hPowEqPowLePowRight_218
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)))
      (fun p => wt fun s => inlTop ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem cardBoundEqElim (c0 : padicIntDistinct none = 0) (c1 : ∀ t, padicIntDistinct (some t) none = 1)
    (hF : submoduleInProof_4 s fun x => elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) (hw : ∀ x, TwoFamGenSymData x → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe x) (tg x) (v x))
    (hc : ∀ x, TwoFamGenSymData x → #{p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T)
    (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.submoduleInProof_25 ≤ 2 ^ 𝓛.T) : ∃ cardBound_3 : (ι → F) → ShapeKindData 𝓛,
    (∀ x, TwoFamGenSymData x → (cardBound_3 x).SubringLamCondition ∧ ∀ w, (cardBound_3 x).val E w = v x fun o => w (ν o)) ∧
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 50 + N * q ^ 100) fun x (y : zMod 𝓛.T × Option _) => y.2.elim 1 ((cardBound_3 x).submoduleMatrixSubmodule y.1) := by
  obtain ⟨τ, hFMemSubmoduleDep, hbal_2⟩ := equivLeBind hF h1 h2 (by omega)
  have hw' : ∀ x, TwoFamGenSymData x → MatrixSubmoduleSubmoduleCondition E (fun j => leCiSupBddAboveRangeLe x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => submoduleProdCongrGt (hw x hx) (τ x)
  have hc' : ∀ x, TwoFamGenSymData x → #{p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => bindMatrix ν (submoduleInProof_320 fun j => tg x (τ x j)) (fun j => leCiSupBddAboveRangeLe x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 hFMemSubmoduleDep hc' h1 h2' h3⟩
  have ho := submoduleInProof_260 (hw' x hx) (hc' x hx)
  exact ⟨bindMatrixEquivFin ho (hw' x hx) h4 (hbal_2 x), bindMatrixIdentity_2 ho (hw' x hx)⟩

def valuationSubringSubalgebra_2 (𝓛 : MatrixSubmoduleSrcData) : 𝓛.valuationSubringInProof × zMod 𝓛.T' ≃ subalgebraInProof 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def uniformMordellCountSharpEqRoot (𝓛 : MatrixSubmoduleSrcData) : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) ≃ (Unit → 𝓛.valuationSubringInProof × zMod 𝓛.T' → submoduleInProof_6 (𝓛.l + 1)) where
  toFun y _ o := 𝓛.submoduleInProof_127 y (valuationSubringSubalgebra_2 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [MatrixSubmoduleSrcData.submoduleInProof_127, valuationSubringSubalgebra_2]
  right_inv w := by funext _ o j; simp [MatrixSubmoduleSrcData.submoduleInProof_127, valuationSubringSubalgebra_2]

lemma valuationConditionIdentity {P : FrameFrameNormData} {k : ℕ} {R : Type} [Fintype R] {lab : R → Option (ℕ × Bool)}
    {f : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3} {V : (R → F) → (𝓛.valuationSubringInProof × zMod 𝓛.T' → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3}
    (h : DepSubmoduleSubgroupEquivDepData P k (fun w : 𝓛.valuationSubringInProof × zMod 𝓛.T' → submoduleInProof_6 (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) lab V) (hQ : 1 ≤ P.Q) (e : R ↪ zMod 𝓛.T × Fin 𝓛.k₀)
    (L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3) (h1 : ∀ y, CoeffSupportCondition 0 P.i₀ (L y)) (h2 : ∑ y, idealEqLog P.frameInProof.D (L y) ≤ 2 ^ P.c) :
    CoreCondition (2 * k / 2 ^ P.frameInProof.s) (comapBoundZeroLeOneLe P.frameInProof.H P.i₀ (∑ y, L y * f y)) (comapBoundZeroLeOneLe P.frameInProof.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : zMod 𝓛.T × Fin 𝓛.k₀ → F, adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelReduction.ValuationCondition P.σ lab fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.submoduleInProof_127 y (valuationSubringSubalgebra_2 𝓛 o))) := by
  set W := uniformMordellCountSharpEqRoot 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => idealEqLog P.frameInProof.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.valuationSubringInProof × zMod 𝓛.T' → submoduleInProof_6 (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : zMod 𝓛.T × Fin 𝓛.k₀ → F, adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      LevelReduction.ValuationCondition P.σ lab fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.submoduleInProof_127 y (valuationSubringSubalgebra_2 𝓛 o)) =
      ∑ κ : Unit → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← mulIdentity_11, mul_assoc]
    rw [rangeIdentity_6 (0 : F) e e.injective (fun κ => adjoinEqTop (LevelReduction.ValuationCondition P.σ lab κ) * V κ fun o => 𝓛.submoduleInProof_127 y (valuationSubringSubalgebra_2 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [LevelReduction.ValuationCondition]
    exact .inl rfl
  have e3Impl : (∑ y, L y * ∑ κ : zMod 𝓛.T × Fin 𝓛.k₀ → F, adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      LevelReduction.ValuationCondition P.σ lab fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.submoduleInProof_127 y (valuationSubringSubalgebra_2 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, e3Impl]
  exact H

lemma addLeCard {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ CardSubmoduleCondition 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.matrixSubmodule_2 * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.matrixSubmodule_2 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.TwoNegCondition) := by simp [MatrixSubmoduleSrcData.matrixSubmodule_2, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold CardSubmoduleCondition
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 + (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.TwoNegCondition) * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.TwoNegCondition * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 + (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.TwoNegCondition) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1)) := by ring
    omega

lemma powBoundInProof_283 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have hq1Impl : 0 < q ^ 1030 := by positivity
  have hqqImpl : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at hqqImpl
  have hMulNonneg_2 : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ hqqImpl) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMulNonneg_2
  have hq2Impl : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hMulNonneg_2
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma powBoundInProof_314 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have hq1Impl : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ hq1Impl (by norm_num)
  rw [pow_one] at p1
  have hPowEqPowLePowRight_145 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ hq1Impl (by norm_num)
  have hPowEqPowLePowRight_155 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ hq1Impl (by norm_num)
  have hPowEqPowLePowRight_127 : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ hq1Impl (by norm_num)
  rw [pow_one] at hPowEqPowLePowRight_127
  have hLowerIdentity : 1000 ≤ q ^ 10 := le_trans hq hPowEqPowLePowRight_127
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have hPowEqMulLeMulLeft_4 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ hPowEqPowLePowRight_145
  have hPowEqMulLeMulLeft_3 : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ hPowEqPowLePowRight_155
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have modelInProof_8 : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ hLowerIdentity
  omega

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
