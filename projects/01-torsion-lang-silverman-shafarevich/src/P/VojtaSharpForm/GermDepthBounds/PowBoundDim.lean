import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)

private theorem powIdentity_251 (a β : ℕ) :
    arithmeticExplicitInequalities_2 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [arithmeticExplicitInequalities_2, logInProof_15, arithmeticInProof_35, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem powBoundInProof_1195 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem powBoundInProof_1467 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ arithmeticExplicitInequalities_2 a β := by
  refine (powBoundInProof_1195 a β).trans ?_
  rw [powIdentity_251]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem dimBound_25 (A L : ℕ) (hL : 0 < L) : L + dimInProof A 1 + dimInProof A 1 ≤ dimInProof A 9 * L := by
  unfold dimInProof
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have h8Impl : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have h9Impl : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, h9Impl]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl h8Impl
  nlinarith

private theorem dimFinInf (hR : CharZeroGermCondition) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.DisjointSubgroupEquivCondition (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J) :
    𝒢.DisjointSubgroupEquivCondition (arithmeticExplicitInequalities_2 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1)
      (finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1)) J := by
  have ⟨hs, hCoeffMemL, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (arithmeticExplicitInequalities_2 a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1)
      ≤ finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * (dimInProof (arithmeticExplicitInequalities_2 a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (dimBound_25 _ L hL)
    _ = dimInProof (arithmeticExplicitInequalities_2 a β) 9 * finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) * L := by ring

theorem powBoundDim : GermDepthCondition := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD primeCharP hgateInProof
  have hk := powBoundInProof_1467 a β
  have hk0Impl : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (arithmeticExplicitInequalities_2 a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 1) J (Fin N) f₀ hs hk0Impl hk (dimFinInf hR 𝒢 a β X L J hD)
    primeCharP hgateInProof
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
