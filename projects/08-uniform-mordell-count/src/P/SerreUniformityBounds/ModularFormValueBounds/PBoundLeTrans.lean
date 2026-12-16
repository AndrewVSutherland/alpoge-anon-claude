module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition3
public import P.SerreUniformityBounds.ModularFormValueBounds.Discr

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace ArithmeticVariantsCondition_90

open ArithmeticVariantsCondition_46

variable {p : ℕ} [Fact p.Prime]

theorem finrankLeNcard (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem dualLeNorm (supportCoeff_38 : PrimeZModCondition_17) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : SubringZModCondition ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖dualInProof κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * dualInProof κ s τ y) = μ' ^ k * zMod_13 ρ γ (dualInProof κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * zMod_56 ρ S (dualInProof κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * zMod_56 ρ S (dualInProof κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * dualInProof κ s τ y) := by
    simp only [zMod_56, zMod_13, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * dualInProof κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := sumLeCard_16 Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * dualInProof κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖zMod_13 ρ γ (dualInProof κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  supportCoeff_38 p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (zModLePow_10 supportCoeff_38 hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, zModEqPow_12, Nat.cast_pow] at hb
  have hM0Impl : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        sumLeCard_16 _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact finrankLeNcard S

end ArithmeticVariantsCondition_90

open ArithmeticVariantsCondition_46 ArithmeticVariantsCondition_90 in
theorem pBoundLeTrans : ArithmeticVariantsCondition_90 := by
  intro symplecticGroupInProof_18 hC coeApply discriminantInProof_7 hEE supportCoeff_38 modularFormInProof_21 hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, hmodImpl, hModularForm⟩ := hz
  obtain ⟨σ', hσ'⟩ := hEE L ι σ
  have hValueNonneg_41 := pBound_3 hp
  have hPBound_4 : 20 ≤ p := le_trans (by norm_num) hValueNonneg_41
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast hValueNonneg_41
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have hEvalIdentity_2 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have hd0Impl : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have hsingImpl : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply hd0Impl
    have h' := hEvalIdentity_2
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, discriminantInProof_6, -, -⟩ := coeApply _ _ hsingImpl
  obtain ⟨γ, hγ⟩ := dualEqZMod symplecticGroupInProof_18 hC discriminantInProof_7 hPBound_4 ht hs hw σ' hmodImpl discriminantInProof_6
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖dualInProof κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [dualInProof, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((modularFormInProof_21 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := dualLeNorm supportCoeff_38 hw S σ' _ hθ hγ x
  have hAlgebraMapIdentity_11 : σ (z x) = σ' (μ ^ k * zMod_56 ρ S (dualInProof κ s τ) x) := by rw [← hσ', hModularForm]
  have hSqrtIdentity : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact dEqModularForm hEvalIdentity_2 discriminantInProof_6
  have hLogIdentity_27 : σ (algebraMap F L (jInv W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (jInv W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [jInv, map_div₀, map_pow, hσ']
    have hμ' := discriminantInProof_6.1
    rw [e1, discriminantInProof_6.2.1, hSqrtIdentity]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 discriminantInProof_6.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, hAlgebraMapIdentity_11, hSqrtIdentity, hLogIdentity_27, norm_mul, norm_pow]
  exact powBoundInProof_114 (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (modularFormLeMax hDL hfd) (le_max_left _ _)

end Arithmetic.Variants.ModularFormHeights
