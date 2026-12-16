module
public import P.Framework.SubmoduleSystems.L2Filtrations.StepIdentity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem iSupMonoInfLeInfRightLe {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) :
    𝔟.subInProof_12 g c ≤ limInProof_3.subInProof_12 g c := by
  unfold SaturatedFamily.subInProof_12 SaturatedFamily.oneLeValuation
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (SubmoduleSystem.Sub.monoIdentity _ (inf_le_inf_right _ (SaturatedFamily.iSupMonoSubmoduleSystemLe_2 h g _))) _

private theorem coordIdentity_22 {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (piSubspace A).map (coordImpl K n j) = A j := by
  refine le_antisymm (uLeV fun w hw => ?_) (uLeV fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := arithmeticActionIff_3.1 hw
    rw [arithmeticActionIdentity_23]; exact (iffEquivIdentity A x).1 hx j
  · refine arithmeticActionIff_3.2
      ⟨Pi.single j w, (iffEquivIdentity A _).2 fun i => ?_, by rw [arithmeticActionIdentity_23, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem constIdentity_5 (hg : g.det ≠ 0) (c : TopIntSmulSubData M) (S : M.Sub Unit) : (SaturatedFamily.const S).subInProof_12 g c =
    c.subInProof_27 Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ mulEqDiagonal c.z m) ⊔ mulEqDiagonal c.z (m + 1)) ⊓ mulEqDiagonal c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (SaturatedFamily.const S).oneLeValuation g c.z c.R j ⊓ mulEqDiagonal c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold SaturatedFamily.oneLeValuation
    rw [SaturatedFamily.constIdentity S hg, submoduleSystemSubGt, coordIdentity_22]
    simp [hf, mulEqDiagonal]
  rw [addIdentity_133, addIdentity_96, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [botIdentity_6 c.isIntegralIff (by omega)]; simp
    · simp only [hf]; rw [botIdentity_6 c.int (by omega), botIdentity_6 c.int (by omega)]; simp

section Cells
variable {c c' : TopIntSmulSubData M} {m : ℤ} (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m))
include hz hz'

omit hz' in
private theorem subIdentity_168 (k : ℤ) : mulEqDiagonal c'.z k = mulEqDiagonal c.z (k - m) := by
  simp only [mulEqDiagonal, hz, L2Filtration.natAbsEqStep, Int.cast_sub]

omit hz in
private theorem addIdentity_460 (k : ℤ) : mulEqDiagonal c'.z' k = mulEqDiagonal c.z' (k + m) := by
  simp only [mulEqDiagonal, hz', L2Filtration.natAbsEqStep, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem unfoldEqInProof_52 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    subInProof s n N = subInProof s' n N' := by
  unfold subInProof; congr 1; funext i; exact h i

theorem subIdentityWittVectorEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : detLogIff 𝔟 g c' = detLogIff 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : detLogIff 𝔟 g c' = detLogIff 𝔟 g c := by
    rw [← leadIdentity_2 𝔟 hg h₀ h₁, ← leadIdentity_2 𝔟 hg h₂ h₃]
    have e (k : ℤ) : subInProof (mulEqDiagonal c'.z) n k = subInProof (mulEqDiagonal c.z) n (k - m) :=
      unfoldEqInProof_52 fun i => by rw [subIdentity_168 hz]; congr 1; ring
    have e₃ : wittVector_3 c' n N = wittVector_3 c n (N - m) :=
      unfoldEqInProof_52 fun i => by simp only [subIdentity_168 hz, addIdentity_460 hz']; ring_nf
    unfold lead freeAlgebraLePow; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem swapIdentity_4 (S : M.Sub Unit) : (swap c').subInProof_27 Unit S = (swap c).subInProof_27 Unit S := by
  rw [addIdentity_96, addIdentity_96]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, subIdentity_168 hz, addIdentity_460 hz']
  ring_nf

theorem hzSwapIdentityEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : 𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c := by
  rw [swapIdentity, swapIdentity, subIdentityWittVectorEq hz hz' hg, swapIdentity_4 hz hz']
end Cells

theorem hzEq_2 (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : TopIntSmulSubData M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c :=
  hzSwapIdentityEq (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem submonoidEndAevalIffEq (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c : TopIntSmulSubData M} (hz : c.z = 0) : 𝔟.subInProof_12 g c =
    𝔟.fiber (onePointMatrix g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : TopIntSmulSubData M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.topInProof, by rw [hz]; exact IsIntegerStepWithin.aevalIff⟩, rfl, rfl, rfl⟩
  rw [hzEq_2 hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, ihInProof_2, hi⟩ := c₀
  have hi' := TopIntSmulSubData.isIntegralIff ⟨z, z', R, ihInProof_2, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := arithmeticActionIdentity_23 (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.oneLeValuation g z 0 0 = 𝔟.fiber (onePointMatrix g) := by
    rw [← SaturatedFamily.coordIdentity 𝔟 hg]
    refine le_antisymm (uLeV fun w hw => ?_) (uLeV fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (stepIffAdd (j := ⟨0, by omega⟩)).1 hw
      rw [botIdentity_6 hi (by simp), subIff_11, sub_eq_zero] at hw
      exact arithmeticActionIff_3.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := arithmeticActionIff_3.1 hw
      refine (stepIffAdd (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [topIdentity_8 hi (by simp)]; exact wMemSub _
      · rw [botIdentity_6 hi (by simp), subIff_11, e₀]; exact sub_self _
  unfold SaturatedFamily.subInProof_12; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section FromBlocksDetCondition
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem arithmeticActionMemU (h : ∀ k < i, y k ∈ U) : arithmeticAction M.W T y i - T i i • y i ∈ U := by
  rw [arithmeticActionEqSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem arithmeticActionMemU_2 (h : ∀ k ≤ i, y k ∈ U) : arithmeticAction M.W T y i ∈ U := by
  simpa using U.add_mem (arithmeticActionMemU hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end FromBlocksDetCondition

private theorem coeffIdentity_171 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    symPowMatrix τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (rowPolynomial τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : rowPolynomial τ 0 = C (τ 0 0) * X := by simp [rowPolynomial, h]
  simp only [symPowMatrix, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem existsNeZeroLog_2 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : SaturatedFamily M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.oneLeValuation (τ * g) z R j ≤ 𝔟.oneLeValuation g z R j :=
        by
  have ltAddIffPosRight : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold SaturatedFamily.oneLeValuation
  refine sup_le ?_ le_sup_right
  have hmono := SaturatedFamily.monotoneGtComapSubmodule 𝔟 ltAddIffPosRight (2 * R + 1)
  rw [SaturatedFamily.supportMemIdeal, inf_comm, CompleteRankLattice.infLeInfLeftRelBoundEq hmono.directed_le, FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun e => (SubmoduleSystem.Sub.monoIdentity _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine uLeV fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := arithmeticActionIff_3.1 hw
  set T := symPowMatrix τ (e + (2 * R + 1)) with hSubmatrixSucc
  replace ha : arithmeticAction M.W (symPowMatrix g _) (arithmeticAction M.W T a) ∈ (𝔟.b _).1 := by rwa [arithmeticActionIdentity_4, ← matrixIdentity_16]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [hSubmatrixSucc, coeffIdentity_171 h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with submoduleInProof_696
  have hc : c ≠ 0 := by
    simp [submoduleInProof_696, hSubmatrixSucc, coeffIdentity_171 h, coeff_zero_eq_eval_zero, rowPolynomial, hτ]
  have hx : ∀ i : Fin (2 * R + 1), arithmeticAction M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [arithmeticActionEqCastLE hE]
  have hxDImpl : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).analyticAtIdentity :=
    fun i => by rw [← hx]; exact (iffEquivIdentity _ _).1 hxD i
  have subMembership : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), arithmeticAction M.W (trunc K _ _) (arithmeticAction M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).analyticAtIdentity := fun i => by
    rw [arithmeticActionEqCastLE hE]; beta_reduce
    refine arithmeticActionMemU_2 hT fun k hk => ?_
    exact hALe (z.anti (subMembership k i hk)) (hxDImpl ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : arithmeticAction M.W T a J - c • a J ∈ (z.step (R - j + 1)).analyticAtIdentity := by
    refine arithmeticActionMemU hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := hxDImpl ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact hALe (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : arithmeticAction M.W (trunc K _ _) (arithmeticAction M.W T a) ∈ (𝔟.supportMemIdeal g (2 * R + 1)).1 := by
    rw [SaturatedFamily.supportMemIdeal]
    exact SubmoduleSystem.Sub.iffIffConst.1 (le_iSup (fun e' => ((𝔟.b e').comap (symPowMatrix g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (SubmoduleSystem.Sub.specIffTop.2 ⟨_, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 ha, rfl⟩)
  unfold SaturatedFamily.oneLeValuation
  rw [arithmeticActionIdentity_23, hx]
  refine subIff_16.2 ⟨arithmeticAction M.W (coordImpl K _ j) (c⁻¹ • arithmeticAction M.W (trunc K _ _) (arithmeticAction M.W T a)) (),
    arithmeticActionIff_3.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (iffEquivIdentity _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [arithmeticActionIdentity_23, Pi.smul_apply, arithmeticActionEqCastLE hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem hgMatrixEq (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M) : 𝔟.subInProof_12 g' c = 𝔟.subInProof_12 g c := by
  have triImpl {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (hvImpl : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.oneLeValuation v c.z c.R j ≤ 𝔟.oneLeValuation u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have h01Impl : (v * u⁻¹) 0 1 = 0 := by
      have hv0Impl : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [hv0Impl, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have hdetImpl : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using existsNeZeroLog_2 h01Impl hdetImpl hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold SaturatedFamily.subInProof_12
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (triImpl hg hg' h j) (triImpl hg' hg h' j))

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
