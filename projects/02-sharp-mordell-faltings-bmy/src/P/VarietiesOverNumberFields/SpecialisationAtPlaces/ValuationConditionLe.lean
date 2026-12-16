module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.NormLeBound
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.ExceptionalLeFinrank
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LogHeightLePlace

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AbcStatement NumberField Module Height Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties.LangErrCondition

private theorem exceptionalInProof_8 {e e' : ℕ} {ι R : Type} [CommRing R] {x : ι → R} (hx : Exceptional e' x)
    (h : e' ≤ e) : Exceptional e x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hvImpl⟩

private theorem eNNRealLeM {H h Λ B C d m L K : ℝ} (hB : H ≤ B * (d + h)) (h₁ : h ≤ m * Λ + 2 * d * L)
    (h₂ : -(2 * d * L) ≤ m * Λ) (hB₀ : 0 ≤ B) (hd : 0 ≤ d) (hm : 1 ≤ m) (hL : 0 ≤ L) (hLK : L ≤ K)
    (hMatrixBound_2 : B * m ≤ C) (hBK : B * (K + K + 1) ≤ C) (hKC : K + K + 1 ≤ C) : H ≤ C * (Λ + d * C) := by
  have hH : H ≤ B * d * (1 + 2 * L) + B * (m * Λ) := by nlinarith [mul_le_mul_of_nonneg_left h₁ hB₀]
  have hAlgebraMapIdentity_8 : B * (1 + 2 * L) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ K + K + 1) hB₀) hBK
  have hC : 1 ≤ C := by linarith
  have e₁ : B * d * (1 + 2 * L) ≤ d * C := by nlinarith [mul_le_mul_of_nonneg_left hAlgebraMapIdentity_8 hd]
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · have e₂ : B * (m * Λ) ≤ C * Λ := by nlinarith [mul_le_mul_of_nonneg_right hMatrixBound_2 hΛ]
    have e₃ : d * C ≤ d * C * C := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hd (by linarith : (0 : ℝ) ≤ C))]
    nlinarith
  · have e₂ : B * (m * Λ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB₀ (by nlinarith)
    have e₄ : m * Λ ≤ Λ := by nlinarith
    have e₅ : 2 * d * L ≤ d * (C - 1) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * L ≤ C - 1) hd]
    have e₆ : 0 ≤ C * (Λ + d * C - d) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem valuationConditionLe : LangErrCondition := by
  intro hl G G' hL hS hT hH g P T q s m t a σ hP hs hm₀ hmgImpl ht ha hσ h₀ hind hsecImpl F _ _ z hz
  have hG : ValuationCondition G := hL.1
  have le' : ∀ {i x : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hL.le hx hi
  have h₈ : G^[8] g ≤ G' g := le' le_rfl (by norm_num)
  have hPowEqCMembership : AlgOfSizeCondition (G^[8] g) (P.x ∘ T) z := fun f hf => cMembership z hz h₈ hf
  rcases exceptionalLeFinrank hG hS hH hP hσ h₀ hind z hPowEqCMembership with hE | hB
  · exact Or.inl (exceptionalInProof_8 hE h₈)
  refine Or.inr fun c hc => ?_
  have hg₁ : g + 1 ≤ G^[1] g := hG.valuationStrictBound_2 g
  have hN₃ : G (G (g + 1)) ≤ G^[3] g := hG.powBoundInProof_4 (hG.powBoundInProof_4 hg₁)
  have integerInProof_16 : AlgOfSizeCondition (G (G (g + 1))) (P.x ∘ T) z :=
    fun f hf => cMembership z hz (le' hN₃ (by norm_num)) hf
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hg' : g ≤ G' g := le' (hG.bLePow 0 g) (by norm_num)
  have hFInProof : G g ≤ G' g := le' (i := 1) le_rfl (by norm_num)
  have mem : ∀ {x : P.K}, AlgOfSize g (P.x ∘ T) x → x ∈ z.A := fun hx => cMembership z hz hg' hx
  have hIsTranscendenceBasisIff_2 : ∀ {x : P.K}, AlgOfSize g (P.x ∘ T) x → x⁻¹ ∈ z.A :=
    fun hx => cMembership z hz hFInProof (hS.1 E g _ _ hx hx).2.2.2.1
  have hb : ∀ (w : Place F) l, w.norm ((z.val ∘ σ) l * (fun i => z.val (a i)) (c w) ^ m) ≤
      w.bound (factorial (G (G (g + 1)))) := fun w l => by
    have h := normLeBound_3 hl hG hS hT hP hs hmgImpl ht (fun i => (ha i).2) hσ hsecImpl z integerInProof_16 w (c w) (hc w) l
    rwa [algebraMapInProof_2 z (mem (hσ l)) (pow_mem (mem (ha _).2) m), valuationEqUnder z (mem (ha _).2)] at h
  have hValuationGt : z.val (σ 0) ≠ 0 := (eqOrNeInvZeroEq z (mem (hσ 0)) (hIsTranscendenceBasisIff_2 (hσ 0)) h₀).2
  have hβ : ∀ i, z.val (a i) ≠ 0 := fun i => (eqOrNeInvZeroEq z (mem (ha i).2) (hIsTranscendenceBasisIff_2 (ha i).2) (ha i).1).2
  obtain ⟨h₁, h₂⟩ := logHeightLePlace hl (z.val ∘ σ) (fun i => z.val (a i)) c _ hValuationGt hβ hb
  have extInProof_15 : (G (G (g + 1))).factorial ≤ G^[4] g := hG.factorialLeExp hN₃
  have hLK : Real.log ((factorial (G (G (g + 1))) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast extInProof_15)
  have hK₁ : G^[4] g + G^[4] g + 1 ≤ G^[6] g :=
    hG.add_memInProof (hG.add_memInProof le_rfl le_rfl) (by have := hG.addLeMax 5 g; omega)
  have hKC : G^[4] g + G^[4] g + 1 ≤ G' g := le' hK₁ (by norm_num)
  have hBK : G^[8] g * (G^[4] g + G^[4] g + 1) ≤ G' g :=
    le' (hG.mulLeMax le_rfl (hG.up hK₁ (by norm_num))) (by norm_num)
  have hMatrixBound_2 : G^[8] g * m ≤ G' g :=
    le' (hG.mulLeMax le_rfl (hG.up (hmgImpl.trans (hG.bLePow 0 g)) (by norm_num))) (by norm_num)
  exact eNNRealLeM hB h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hm₀)
    (Real.log_natCast_nonneg _) hLK (by exact_mod_cast hMatrixBound_2) (by exact_mod_cast hBK) (by exact_mod_cast hKC)

end Arithmetic.CompleteVarieties
