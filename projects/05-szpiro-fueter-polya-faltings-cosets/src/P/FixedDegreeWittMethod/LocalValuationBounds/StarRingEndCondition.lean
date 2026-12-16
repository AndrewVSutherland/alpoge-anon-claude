module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition
public import P.FixedDegreeWittMethod.LocalValuationBounds.LogHeight

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial Arithmetic.WittVectorMethod.Core IteCondEqFalseEpTheory

def epInProof (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : MvPolynomialSubringCondition ℚ η ζ} (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.StarRingEndCondition_3 (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.StarRingEndCondition_4 (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.aevalDefUnfold {a : A} (ha : S.StarRingEndCondition_3 a₀ τ a) (i : ζ) : S.StarRingEndCondition_4 a₀ τ i (S.s i a) := by
  have h1 := S.polynomialMvPolynomial i a
  have h2 := S.polynomialMvPolynomial i a₀
  rw [← aeval_def] at h1 h2
  unfold MvPolynomialSubringCondition.InjInjectivePadicValNatData.StarRingEndCondition_4
  rw [← h1, ← h2]
  exact aevalIdentity_426 τ _ ha

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.normLeExp_43 {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (intermediateFieldInProof_132 : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.zzImpl i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (hz0Impl : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.zzImpl i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (expInProof_153 : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (intermediateFieldAdjoin_53 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (hAevalBound_6 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (expInProof_160 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (aevalInProof_101 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (hAevalBound_4 : ∀ i σ, S.StarRingEndCondition_4 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (aevalInProof_98 : ∀ i σ, ¬ S.StarRingEndCondition_4 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (aevalInProof_99 : ∀ a, S.StarRingEndCondition_3 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (aevalInProof_96 : ∀ a, ¬ S.StarRingEndCondition_3 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : MatrixInProof L η ζ A E) (hT : (S.inlMemCone θ e' e 1 β).SignIdentityWittVectorCondition T) (epInProof_3 : T.SubringLamCondition k₁ k₂) :
    ∀ t ∈ T.formsImpl, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, logInProof_149, hi, ha⟩ := hT
  dsimp only [MvPolynomialSubringCondition.InjInjectivePadicValNatData.inlMemCone, MvPolynomialSubringCondition.inlMemCone] at hs hvp logInProof_149 hi ha
  rw [map_one] at hvp
  obtain ⟨hEp_5, hEp_6, hLocalResolutionDataIdentity⟩ := epInProof_3
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have hAlgebraMapEqEqRatCast : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have hAevalIdentity_179 : ∀ i σ, T.polynomialMvPolynomial i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have hEpEqAeval_2 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have hzT : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.zzImpl i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← hAlgebraMapEqEqRatCast, (hi i σ).2.2, aeval_def]
  have hAevalIdentity_76 : ∀ a, T.epImpl a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have hAevalIdentity_186 : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← hAlgebraMapEqEqRatCast, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← hAlgebraMapEqEqRatCast, (ha a).2.2 j, aeval_def]
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have proofInProof : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := powLeExp_19 δ
  have hLe_58 : (δ : ℝ) + 1 ≤ 3 ^ δ := addLePow_102 δ
  have idealSpan_49 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have algebraMapInProof_155 : 1 ≤ Real.exp B := Real.one_le_exp hB
  have hExpIdentity_2 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have htargetInProof : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have hv0Impl : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le expInProof_153
  have hExpPosIdentity : (0 : ℝ) < β := hv0Impl.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold MatrixInProof.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ equivPerm_61 ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, hAevalIdentity_179, hAevalIdentity_179]; exact hAevalBound_6 i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have hZeroLtIffIdentity_3 : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have hPowEqOneDivPow : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← hPowEqOneDivPow]; exact normBoundInProof_86 τ hZeroLtIffIdentity_3 (by rw [(hEp_5 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have hlowImpl : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, hEpEqAeval_2]
      exact mul_le_mul (expInProof_160 _ _) (hg' _ _) hZeroLtIffIdentity_3.le (norm_nonneg _)
    refine (normBoundInProof_86 τ (by positivity) (by rw [(hEp_5 i a).2, hvp]) hlowImpl).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have hNormEqBy_63 : ∀ i a, S.StarRingEndCondition_3 a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have hlowImpl : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, hEpEqAeval_2, hs]
      exact mul_le_mul (hAevalBound_4 _ _ (S.aevalDefUnfold a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) hZeroLtIffIdentity_3.le
        (norm_nonneg _)
    refine (normBoundInProof_86 τ (by positivity) (by rw [(hEp_5 i a).2, hvp]) hlowImpl).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have hValuationLeOne : ‖τ T.normedFieldEqNorm‖ ≤ 2 := by
    have h := normBoundInProof_86 τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hLocalResolutionDataIdentity, hvp])
      (by simp only [hAevalIdentity_76]; exact hsum)
    norm_num at h; exact h
  have hAlgebraMapIdentity_9 : ‖τ T.β‖ = β := by
    rw [logInProof_149, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg hExpPosIdentity.le]
  have hLogBound_46 : ∀ a, ‖τ (T.aLePow a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (hEp_6 a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, hAlgebraMapIdentity_9] at h
    exact h
  have hExpEqBy_71 : ∀ a, ‖τ (T.aLePow a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := hLogBound_46 a
    rw [hAevalIdentity_186] at h1
    have h2 := hbe a
    have hq0Impl := norm_nonneg (τ (T.aLePow a))
    have : ‖τ (T.aLePow a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (expInProof_153.trans hβ) hq0Impl).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.aLePow a)‖ = ‖τ (T.aLePow a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), htargetInProof, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have hNormEqBy_55 : ∀ a, S.StarRingEndCondition_3 a₀ τ a → ‖τ (T.aLePow a)‖ ≤ 1 := by
    intro a hb
    have h1 := hLogBound_46 a
    rw [hAevalIdentity_186, aevalIdentity_374 τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.aLePow a)‖ * β ≤ 1 * β) hExpPosIdentity
  set G := Real.exp (h + 2 * δ + 3) with hG
  have logSc : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have hE2Impl : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have hG1Impl : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [logSc]
    have idealInProof_69 : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul hExpIdentity_2 proofInProof (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right idealInProof_69 (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have hG3 : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hG2Impl : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have hEp_2 : (2 : ℝ) ≤ G := by linarith
  have hyyImpl : ∀ j a, ‖τ (T.matrixInProof_43 j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.matrixEqMul_46 j a
    rw [hw, map_mul, norm_mul, hAevalIdentity_76]
    by_cases hb : S.StarRingEndCondition_3 a₀ τ a
    · have subgroupInProof_124 : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) idealSpan_49
      have hLe_64 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [hNormEqBy_55 a hb]
        · rw [hyT, aevalIdentity_374 τ _ _ hb]; linarith [hy0 l]
        · rw [hAevalIdentity_179]; linarith [intermediateFieldAdjoin_53 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hNormEqBy_63 i a hb]
      have he := aevalInProof_99 a hb
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ 2 * (2 * 3 ^ δ * Real.exp h) :=
            mul_le_mul he hwb (norm_nonneg _) (by norm_num)
        _ ≤ G := by linarith
    · have hwb : ‖τ w‖ ≤ 3 ^ δ * Real.exp (2 * B + 2) := by
        have hx : Real.exp B ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx2 : Real.exp (2 * B) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx3 : Real.exp (B + 2) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx1 : 1 ≤ Real.exp (2 * B + 2) := Real.one_le_exp (by linarith)
        have hK1 : (3 : ℝ) ^ δ ≤ 3 ^ δ * Real.exp (2 * B + 2) := le_mul_of_one_le_right (by positivity) hx1
        have hKx : Real.exp (2 * B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h3
        have aevalPderiv_5 : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [hExpEqBy_71 a]
        · rw [hyT]; linarith [hy l a]
        · rw [hAevalIdentity_179]; linarith [intermediateFieldAdjoin_53 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := aevalInProof_96 a hb
      have hsmImpl : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := hsmImpl.trans (by linarith)
  have hNormIdentity_39 : ∀ i σ, ‖τ (T.polynomialMvPolynomial i σ)‖ ≤ G := fun i σ => by rw [hAevalIdentity_179]; linarith [intermediateFieldAdjoin_53 i σ]
  have hEpIdentity : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [hEpEqAeval_2]; linarith [aevalInProof_101 i σ]
  have hEpEqBy : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, hEpEqAeval_2, hzT]
    by_cases hb : S.StarRingEndCondition_4 a₀ τ i σ
    · rw [aevalIdentity_374 τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (aevalInProof_101 i σ) (hz0Impl i) (norm_nonneg _) (by norm_num)
        _ ≤ G := hG2Impl
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (aevalInProof_98 i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, htargetInProof]; linarith
  have hNormIdentity_46 : ‖τ T.normedFieldEqNorm‖ ≤ G := by linarith
  exact T.normLePow_19 τ δ c G (by linarith) hA hE hc hyyImpl hNormIdentity_39 hEpIdentity hEpEqBy hNormIdentity_46

end

namespace IteCondEqFalseEpTheory

theorem addBound_623 (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ epInProof δ k₂ c := by
  unfold epInProof
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem addBound_519 {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (hn0Impl : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ epInProof δ k₂ c * (B + 1) := by
  have hC := addBound_623 δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ epInProof δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem expBound_159 (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (epInProof δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := powLeExp_4 (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have hMC : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ epInProof δ k₂ c := by
    unfold epInProof
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ epInProof δ k₂ c * h :=
    mul_le_mul_of_nonneg_right hMC hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end IteCondEqFalseEpTheory

theorem numberFieldIsGalois_2 (supportCoeff_37 : NumberFieldStarRingEndCondition) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPolynomialSubringCondition ℚ η ζ)
    (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.zzImpl i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.zzImpl i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, MatrixDerivationCondition δ ((epInProof δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.inlMemCone θ e' e vp β).GeneralPositionImpl k₂ ∧
      (∀ T, (S.inlMemCone θ e' e vp β).SignIdentityWittVectorCondition T → T.SubringLamCondition k₁ k₂ → ∀ t ∈ T.formsImpl, ‖τ t‖ ≤ Real.exp ((epInProof δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ hAddLeArithmetic hy0 hz0Impl
  classical
  simp only [v] at hΘ hρ hAddLeArithmetic hy0 hz0Impl ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have proofInProof : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hWithZeroIdentity_2 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) proofInProof
  have hAevalDistinct_2 : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have hADistinct_2 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hCardIdentity_153 : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have hFinrankEqMulLeMulOfNonnegLeft : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk0Impl : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have hDegreeLtCard : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ matrixInProof_38 b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    degreeLtCard supportCoeff_37 (starRingEndInProof_5 (𝒞.idealMvPolynomial i) (S.ρ i) (S.inj.2 i) (S.oneLtLog.2 i) (S.s i a₀)) τ B 2
      (univFilter_40 fun σ => τ (S.ρ i σ)) hB (by norm_num) (univFilterEqStarRingEnd _)
      (starRingEndIdentity_10 τ (𝒞.idealMvPolynomial i) (S.ρ i) (S.oneLtLog.2 i))
      (fun σ => ⟨(hρ i σ).1, (univFilterLeCard_2 (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [hAevalDistinct_2 i])⟩)
      (fun σ σ' hNeInProof => (hρ i σ).2.2 σ' (Ne.symm hNeInProof))
  choose θ hAevalIdentityIdentity_3 epInProof_9 epInProof_10 using hDegreeLtCard
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hDegreeLtCard_2 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      matrixInProof_38 b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - expMax (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    degreeLtCard supportCoeff_37 (starRingEndInProof_5 (𝒞.idealMvPolynomial i) (S.ρ i) (S.inj.2 i) (S.oneLtLog.2 i) (S.s i a₀)) τ B (B + 2)
      (expMax (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (expMaxEqStarRingEnd _ _ _)
      (starRingEndIdentity_10 τ (𝒞.idealMvPolynomial i) (S.ρ i) (S.oneLtLog.2 i))
      (fun σ => ⟨(hρ i σ).1, (expMaxLeOne _ (by simp) hr1 _).trans (by linarith [hAevalDistinct_2 i])⟩)
      (fun σ σ' hNeInProof => (hρ i σ).2.2 σ' (Ne.symm hNeInProof))
  choose e' epInProof_8 epInProof_11 epInProof_7 using hDegreeLtCard_2
  obtain ⟨NE, intermediateFieldInProof_132⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, hVarsMap_2, hDegreeCard, hDegreeCard_2⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      matrixInProof_38 b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - expMax (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    degreeLtCard supportCoeff_37 (starRingEndInProof_5 𝒞.W S.Θ S.inj.1 S.oneLtLog.1 a₀) τ B NE (expMax (τ (S.Θ a₀)) 1 0) hB
      (by rw [intermediateFieldInProof_132]; linarith) (expMaxEqStarRingEnd _ _ _) (starRingEndIdentity_10 τ 𝒞.W S.Θ S.oneLtLog.1)
      (fun a => ⟨(hΘ a).1, (expMaxLeOne _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' hNeInProof => (hΘ a).2.2.2 a' (Ne.symm hNeInProof))
  obtain ⟨β, hAddBound_15, hBBound_7, formHeightInProof_10⟩ := vLeHeight _ B hB hAddLeArithmetic (hΘ a₀).2.1
  have hExpPosIdentity : (0 : ℝ) < β := ((Real.exp_pos _).trans_le hAddLeArithmetic).trans_le hAddBound_15
  have filterInProof_54 : β ≠ 0 := by exact_mod_cast hExpPosIdentity.ne'
  have intermediateFieldAdjoin_53 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := univFilterLeCard_2 _ σ
    linarith [epInProof_10 i σ, hCardIdentity_153 i]
  have hAevalBound_6 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' hNeInProof
    have h3 : 1 ≤ ‖univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      oneLeUnivFilter (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) hNeInProof
    have h4 := norm_sub_le_norm_sub_add_norm_sub (univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h6Impl := norm_sub_rev (univFilter_40 (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [epInProof_10 i σ, epInProof_10 i σ']
  have hExpIdentity_31 : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have hExpIdentity_84 : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have hExpIdentity_108 : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans hWithZeroIdentity_2
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have hExpIdentity_103 : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hAevalLeExp : ∀ i σ, (S.StarRingEndCondition_4 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.StarRingEndCondition_4 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := epInProof_7 i σ
    rw [hExpIdentity_108] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [expMax, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [expMax, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hExpIdentity_31]
  have hAevalBound_4 : ∀ i σ, S.StarRingEndCondition_4 a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (hAevalLeExp i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have aevalInProof_98 : ∀ i σ, ¬ S.StarRingEndCondition_4 a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (hAevalLeExp i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [hExpIdentity_84, hExpIdentity_31]
    linarith
  have expInProof_160 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.StarRingEndCondition_4 a₀ τ i σ
    · linarith [hAevalBound_4 i σ hb]
    · have h := (hAevalLeExp i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have aevalInProof_101 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.StarRingEndCondition_4 a₀ τ i σ
    · have h := (hAevalLeExp i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [aevalInProof_98 i σ hb]
  have hExpEqExpLeOneIff : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [intermediateFieldInProof_132]; linarith)
  have hAevalEqBy_21 : ∀ a, S.StarRingEndCondition_3 a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := hDegreeCard_2 a
    rwa [expMax, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have aevalInProof_96 : ∀ a, ¬ S.StarRingEndCondition_3 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := hDegreeCard_2 a
    rwa [expMax, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have aevalInProof_99 : ∀ a, S.StarRingEndCondition_3 a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := hAevalEqBy_21 a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have finsuppSingle_53 : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [powLeExp_4 δ]
    have hk2Impl : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := powLeExp_4 k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, intermediateFieldInProof_132]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have hRangeEqSumNonneg := sumBound_90 (fun a => τ (aeval (S.Θ a) e)) (S.StarRingEndCondition_3 a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) hExpEqExpLeOneIff k₂ hk hAevalEqBy_21 aevalInProof_96 finsuppSingle_53
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using hRangeEqSumNonneg
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have hcomapImpl : (1 : ℝ) ≤ epInProof δ k₂ c := by have := addBound_623 δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(hAevalIdentityIdentity_3 i).trans_le (by exact_mod_cast hE i), fun k => (heightLeMul_6 (epInProof_9 i) k).trans
          (addBound_519 hB (by linarith) (by positivity) (hCardIdentity_153 i))⟩
      · exact ⟨(epInProof_8 i).trans_le (by exact_mod_cast hE i), fun k => (heightLeMul_6 (epInProof_11 i) k).trans
          (addBound_519 hB (by linarith) (by positivity) (hCardIdentity_153 i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨hVarsMap_2.trans_le (by exact_mod_cast hA), fun k => (heightLeMul_6 hDegreeCard k).trans
          (addBound_519 hB (by rw [intermediateFieldInProof_132]) (by positivity) hFinrankEqMulLeMulOfNonnegLeft)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact formHeightInProof_10.trans (le_mul_of_one_le_left (by linarith) hcomapImpl)
  ·
    dsimp only [MvPolynomialSubringCondition.InjInjectivePadicValNatData.GeneralPositionImpl, MvPolynomialSubringCondition.InjInjectivePadicValNatData.inlMemCone, MvPolynomialSubringCondition.inlMemCone]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr filterInProof_54, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra hNeInProof
      have h := hAevalBound_6 i σ σ' hNeInProof
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := expInProof_160 i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT epInProof_3 t ht
    have hLe_142 : 2 * B + 2 * δ + 2 ≤ NE := by rw [intermediateFieldInProof_132]; linarith
    exact (S.normLeExp_43 a₀ τ hB hh hA hE hc hD hLe_142 (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 hz0Impl hAddBound_15 hAddLeArithmetic intermediateFieldAdjoin_53 hAevalBound_6 expInProof_160 aevalInProof_101 hAevalBound_4 aevalInProof_98 aevalInProof_99 aevalInProof_96 hsum T hT epInProof_3
      t ht).trans (expBound_159 δ k₂ c hh)
  ·
    rw [abs_of_pos hExpPosIdentity]; exact hBBound_7

theorem epInProof_2 : ArithmeticSubmoduleMatrixCondition_33 := fun _ supportCoeff_37 δ k₁ k₂ c hk => ⟨epInProof δ k₂ c, numberFieldIsGalois_2 supportCoeff_37 δ k₁ k₂ c hk⟩

end Arithmetic.WittVectorMethod.Loc
