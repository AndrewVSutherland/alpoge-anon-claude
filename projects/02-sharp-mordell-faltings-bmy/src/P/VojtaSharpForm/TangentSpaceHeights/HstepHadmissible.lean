import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.ArithmeticVariants.GrowthSteps.HstepHcoordHcoordHspan
import P.DiophantineApplications.SuperellipticHeights.LogBound

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open AbcStatement (ht)
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3 (addBound_4 bLePow powBoundInProof_342 powBoundInProof_506 exceptionalInProof
  polynomialMvPolynomial_44 valueNonneg_2)
open Fintype (card)

namespace HeightTransferCondition_57

theorem algebraMapIdentity_509 (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [Corollaries.algebraMapIdentity_10]

theorem isAdmissibleAlgebraMap {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.IsAdmissibleImpl ρ c e) : 𝒮.IsAdmissibleImpl ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem powBoundInProof_140 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := powBoundInProof_342 h g m r s hs ha
  have hFInProof : G g ≤ G (G g) := bLePow h.1 1 (G g)
  have hDerivativeIdentity_2 : g ≤ G g := bLePow h.1 1 g
  have hG1Impl : 1 ≤ G g := by have := addBound_4 h.1 g; omega
  set M := G (G (G g))
  set eSImpl := PolynomialElimination.arithmeticInProof_13 M M
  set N := eSImpl ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ eSImpl := Nat.one_le_pow _ _ (by omega)
  have hPowEqLeTrans_9 : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ eSImpl ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have extInProof_15 : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (eSImpl ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (eSImpl ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have hELeK : eSImpl ^ 3 ≤ K := by
    have h6Impl : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc eSImpl ^ 3 ≤ (N + 2) ^ 6 * eSImpl ^ 3 := Nat.le_mul_of_pos_left _ h6Impl
      _ ≤ (N + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K hG1Impl) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have hpowImpl : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * eSImpl ^ M ≤ G g * K := Nat.mul_le_mul hDerivativeIdentity_2 (by simp only [N] at extInProof_15; omega)
    _ ≤ 2 ^ G' g := hKG

end HeightTransferCondition_57

open HeightTransferCondition_57

theorem hstepHadmissible : HeightTransferCondition_57 := by
  intro _ hT hS a G G' hstepImpl hAevalNeZero_5 hBallMembership_2 hadmissible F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha hLogLeZ hvalImpl hreg hcoImpl
  have hG : ∀ b, b + 2 ≤ G b := addBound_4 hstepImpl.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hEvalDistinct_2 : 𝒮.CardNatAbsCondition ρ (G g) := polynomialMvPolynomial_44 𝒮 ρ h1 hLogLeZ
  obtain ⟨κ, _, V', hHVHadmissible, hV'⟩ := hadmissible γ σ s r g 𝒮 ρ e ha' hLogLeZ
  obtain ⟨ι, κ₂, _, _, Y, hι, hYbEqLam, hY⟩ := hBallMembership_2 γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl hEvalDistinct_2
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have measurableInProof_42 : card (γ ⊕ Bool) ≤ m := by
    have := hLogLeZ.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' measurableInProof_42 (hι.trans h3)
    (fun i => MvPolynomialBoundedDegreeCondition.boundedDegree (h2.trans h3) (hHVHadmissible i))
    (fun i => MvPolynomialBoundedDegreeCondition.boundedDegreeRename (MvPolynomialBoundedDegreeCondition.boundedDegree h3 (hYbEqLam i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hIdealEqBy_3, hIdealEqTop_4⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, germInProof_16, hw⟩ := hAevalNeZero_5 γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' hLogLeZ hvalid hIdealEqBy_3 (by rw [hIdealEqTop_4]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ germInProof_16 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with algebraMapInProof_190
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨isAdmissibleAlgebraMap 𝒮 ρ c e F hvalImpl, hreg, hcoImpl⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hexc | ⟨compElimAevalAlgebraMapApply, hIntermediateFieldEqBy⟩
  · left
    refine exceptionalInProof (powBoundInProof_506 hstepImpl g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hexc
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have aevalElim_16 : PolynomialElimination.AevalElimCondition Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨compElimAevalAlgebraMapApply, fun i => ?_⟩
    have := hIntermediateFieldEqBy i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, normBoundInProof, hdegImpl, hNormBound_7, isAlgebraicInProof_148⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => MvPolynomialBoundedDegreeCondition.boundedDegree h3 (hYbEqLam i)) aevalElim_16
  have hMulLeJ : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, germInProof_16, hw, hzy, hqyImpl⟩ := (hY E (algebraMap ℚ E ∘ c)).2 normBoundInProof (by rw [← hMulLeJ]; exact isAlgebraicInProof_148)
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := powBoundInProof_140 hstepImpl g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image normBoundInProof, z, q, t₀, germInProof_16, hw, ?_, ?_, coeffInProof_53, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using hqyImpl b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF hdegImpl) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, algebraMapIdentity_509]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)
      linarith
    have hTransLtIdentity_2 : ((PolynomialElimination.arithmeticInProof_13 m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast realInProof_35
    calc ht (normBoundInProof l) ≤ (PolynomialElimination.arithmeticInProof_13 m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast hNormBound_7 l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right hTransLtIdentity_2 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end Arithmetic.V.SharpForm
