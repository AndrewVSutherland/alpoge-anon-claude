module

public import P.Framework.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono
import P.Framework.DyadicCycleBound.EqualityGadgets.BitOpt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev subringMvPowerSeries (D IsSymmSubCondition : Type) :=
  Σ q : isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition, Fin (q.elim (fun _ => 640) fun _ => 1279)

open ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof in
theorem star (D IsSymmSubCondition : Type) [Fintype D] [Fintype IsSymmSubCondition] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.SubringLamCondition → 𝒜.k < 𝒜.km →
    submoduleZModIdentity 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    GaussianRealDistCondition 𝒜 c nR N (fun (k : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) b o => (valuationLtOne_3 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.logHeightLeFinrank_2 c' ≤ 𝒜.nb →
    GaussianRealDistCondition (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : subringMvPowerSeries D IsSymmSubCondition) b => sumLeIsNonarchimedean π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (TwoFamGenSymData D IsSymmSubCondition) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, hLe_73⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) (Fin 5) finInf (by rintro (_ | _) <;> simp)
    (card (isLeftIsRight D IsSymmSubCondition) * (c₁ + 2) + card (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) + card (TwoFamGenSymData D IsSymmSubCondition × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (TwoFamGenSymData D IsSymmSubCondition) + 4 * card (TwoFamGenSymData D IsSymmSubCondition) + t +
    card (FrameCondition D IsSymmSubCondition) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX hNS hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, hR, hV, hS, hO, hK, hΨ⟩ := hNS
  obtain ⟨A, ⟨ψ, hψ, hpEq⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have hValuationIdentity_8 : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.logHeightLeFinrank_2 c' := (Nat.le_self_pow (by omega) _).trans powBoundInProof_79
  obtain ⟨V', hV', hS'⟩ := powerSeriesExpand ok hk hψ hV (fun _ _ _ => (hK ..).trans hValuationIdentity_8.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (powBoundLe (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (TwoFamGenSymData D IsSymmSubCondition) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have hn0Impl : ∀ k o, MonoCondition 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (evalGtIdentity n' bit o) := fun o => by rw [hc₁]; exact monoConditionCard bit o hn0Impl
  have ho : ∀ o, MonoCondition 𝒜.Γ c₁ fun ω => opt (evalGtIdentity n' bit o ω) := fun o => (hμ o).map opt
  have hKn : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (evalGtIdentity n' bit o ω g).2 row ≤ 8 * toAffinePoint (evalGtIdentity n' bit o ω g).1 := fun ω o g _ =>
    rowLeMul ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((hKn _ o ω).trans hValuationIdentity_8.le)))
  have hAddEqBy_69 : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have extInProof_4 := mvPolynomialCard (𝒜 := 𝒜.next 1) ho (by intros; rfl) (mvPolynomialGtBit hA hpEq hμ hKn
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => expLeY (hΨ _ (valuationConditionGtInl h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (sumLeIsNonarchimedean π · ·)
    (fun q p o ω => valuationLePow π cl (n' · · ω) (evalGtIdentity n' bit · ω) (fun o => opt (evalGtIdentity n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (monoConditionGt (fun _ _ => (hn0Impl ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (extInProof_4.mono (by omega) le_rfl) (fun q p o ω => expBound_10 (by intros; rfl) (hr ω) (hKn · · ω) q p o)
    (hAddEqBy_69.trans_lt hz)
    (fun ω h => (boundedDegreeMembership_4 (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (expLeY (hΨ _ (valuationConditionGtInl h)) hB)))
    (fun ω h => bitLeCard (bit := bit) hε0 (fun k o => (hKn k o ω).trans hValuationIdentity_8.le)
      (inrBound_4 h) (hΨ _ (valuationConditionGtInl h)))).mono (by omega) ?_ ?_ hAddEqBy_69 ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (TwoFamGenSymData D IsSymmSubCondition) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (TwoFamGenSymData D IsSymmSubCondition) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (TwoFamGenSymData D IsSymmSubCondition) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (TwoFamGenSymData D IsSymmSubCondition) * card X)) hLe_73,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (TwoFamGenSymData D IsSymmSubCondition) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (TwoFamGenSymData D IsSymmSubCondition) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (TwoFamGenSymData D IsSymmSubCondition) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
