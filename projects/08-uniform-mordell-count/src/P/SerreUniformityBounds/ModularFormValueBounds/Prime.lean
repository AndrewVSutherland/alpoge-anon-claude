module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace ArithmeticVariantsCondition_73

private def discrInProof (m : ℕ) : ℕ := 2 ^ m

private lemma powLePowRightLe_2 (m : ℕ) (h : 5 ≤ m) : 20 ≤ discrInProof m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma corollariesBound_2 : 20 ≤ corollariesInProof_4 := powLePowRightLe_2 (2 ^ 160) (by norm_num)

private lemma addDivisibility_5 {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma zModIdentity_226 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zMod_28 ρ J (fun y => φ y * c) x = zMod_28 ρ J φ x * c := by
  simp only [zMod_28, zMod_13, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end ArithmeticVariantsCondition_73

open ArithmeticVariantsCondition_73 in
theorem primeInProof_19 : ArithmeticVariantsCondition_73 := by
  intro hExpGt wittVector_117 hTypeInProof_24 hTypeInProof_26 hTypeInProof_27 hTypeInProof_25 sumElimInProof_5 hTypeInProof_23 hTypeInProof_21 hquotInProof signThresholdEffective_3 finrankInProof_25 hMod hInt naturalInProof_50 hTypeInProof_20
    schemeInProof_20 hTypeInProof_29 argumentInProof_10 hTypeInProof_30 F _ _ W p hΔ hp hFieldTermLeMul hdegImpl hN
  have : Fact p.Prime := ⟨hp⟩
  have memComplSingletonIff : 20 ≤ p := corollariesBound_2.trans hFieldTermLeMul
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, hPowEqMulLeMulOfNonnegLeft⟩ := addDivisibility_5 hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : CorollariesCondition_3 p n s k := by
    refine ⟨hn, hPowEqMulLeMulOfNonnegLeft, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := signThresholdEffective_3 n hn
  obtain ⟨ρ, hρ⟩ := finrankInProof_25 p (by omega)
  rcases hExpGt hTypeInProof_29 argumentInProof_10 hTypeInProof_30 hTypeInProof_20 hMod F W p n s k κ ρ hΔ hFieldTermLeMul hdegImpl hN hType hκ hρ with
    finsuppSingle_53 | ⟨ι, τ, μ, -, hμ, hNeInProof⟩
  · exact Or.inl finsuppSingle_53
  right
  obtain ⟨J, L, _, _, _, complexInProof_27, z, hcyc, hJImpl, hcompat, hz⟩ :=
    wittVector_117 schemeInProof_20 F W p n s k κ ρ ι τ μ hΔ memComplSingletonIff hType hκ hρ hμ hN
  have hcoord : AlgebraMapZModCondition_2 W p s k κ ρ J z := by
    refine ⟨complexInProof_27, τ, μ, ?_, hz⟩
    rw [hcompat, hcompat]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, zMod_28 ρ J (expInProof_4 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof J hJImpl (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : zMod_28 ρ J (dualInProof κ s τ) x = zMod_28 ρ J (expInProof_4 κ τ) x * ModularForm.eta τ ^ s :=
      zModIdentity_226 ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have onePointData := hTypeInProof_24 hInt (hTypeInProof_27 hMod (hTypeInProof_25 hMod))
  have haveILimUnder := hTypeInProof_26 hMod naturalInProof_50 hTypeInProof_20 (hTypeInProof_25 hMod) sumElimInProof_5 hTypeInProof_23 hTypeInProof_21 hquotInProof
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => onePointData F W p n s k κ ρ J L z hΔ memComplSingletonIff hType hκ hρ hcyc hcoord w x,
    fun σ => haveILimUnder F W p n s k κ ρ J L z hΔ hFieldTermLeMul hType hκ hρ hcoord σ x⟩

end Arithmetic.Variants.ModularFormHeights
