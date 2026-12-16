import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.subsemiringDep
open Matrix
open SiegelModularVarieties (submoduleInProof_3)
open SiegelOptimalBounds (ContainsSpecialLinearImpl)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem zModIff {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ adjoinEqA ℝ a * L.j = L'.j * adjoinEqA ℝ a ∧ ∀ s ∈ Δ, adjoinEqA subringZMod a * L.ρ s = L'.ρ s * adjoinEqA subringZMod a := Iff.rfl

theorem comp {L₁ : EvenAevalIdentityValuationData Γ ι} {L₂ : EvenAevalIdentityValuationData Γ κ} {L₃ : EvenAevalIdentityValuationData Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [zModIff] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [mulIdentity_14, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [mulIdentity_14, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : IsHomogeneousEvalCondition_4 a δ) : IsHomogeneousEvalCondition_4 (u.1 * (a * v.1)) δ := by
  unfold TorsionPoints.IsHomogeneousEvalCondition_4 at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem hTSubgroup {L₁ L : EvenAevalIdentityValuationData Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : CardSubringZModCondition L₁ L := by
  have hi : IsHomogeneousEvalCondition_4 γ.1 1 := by
    unfold TorsionPoints.IsHomogeneousEvalCondition_4
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold TorsionPoints.CardSubringZModCondition
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem eNNRealLeMul {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : submoduleInProof_3 (1 / (card ι + 1).factorial) Q w) : submoduleInProof_3 (1 / (n + 1).factorial) Q w :=
  (SiegelModularVarieties.kroneckerMapInProof ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end TorsionPoints.P.subsemiringDep

open TorsionPoints TorsionPoints.P.subsemiringDep in
theorem TorsionPoints.P.topEqAlg (h1 : TorsionPoints.IsSaturatedAddSubmonoidCondition) (h2 : TorsionPoints.SubmoduleIsHomogeneousCondition) (h3 : TorsionPoints.PlaceGenusCondition) (h4 : TorsionPoints.SubfieldSubringCondition) (h5 : TorsionPoints.PrimrecPrimrecRelCondition_2) : TorsionPoints.ContainsSpecialLinearCardCondition_2 := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold TorsionPoints.subsemiringDep
  rintro ⟨a0, ha0, δ0, hi0Impl⟩
  obtain ⟨γ, L₁, E, w, hγ, hIsLtIdentity, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', hHEHw, hEImpl, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (hTSubgroup γ hγ) (hTSubgroup γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : SiegelOptimalBounds.ContainsSpecialLinearImpl (SiegelOptimalBounds.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ SiegelOptimalBounds.E 1 R := SiegelOptimalBounds.cardLeMinpoly 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ SiegelOptimalBounds.E 1 R :=
    SiegelOptimalBounds.integralBoundEqMin hR (SiegelOptimalBounds.Le.primrecGtFactorial (SiegelOptimalBounds.Le.add (j := 0) (SiegelOptimalBounds.Le.subInProof_2 hn) SiegelOptimalBounds.Le.ackBound)).mono
  have hsmImpl := h3 Γ ι κ L₁ L₁' (SiegelOptimalBounds.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE hEImpl (eNNRealLeMul (by omega) hw) (eNNRealLeMul (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', hValueNonneg, hb', -⟩ := h4 ι κ (SiegelOptimalBounds.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' hsmImpl
    ⟨_, comp (comp hγ ha0 le_top le_rfl) hHEHw le_rfl le_top, δ0, inj _ _ hi0Impl⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp hIsLtIdentity hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold TorsionPoints.finrankEqSubmodule; exact Nat.pow_le_pow_left (by omega) _))
  · unfold TorsionPoints.IsHomogeneousEvalCondition_4
    exact ⟨hValueNonneg, b', hb'⟩
