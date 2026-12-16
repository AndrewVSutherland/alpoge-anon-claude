import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LeInvIffMulLeDetReindexSelfTheory

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem eIdentity_8 {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem sumIdentity_656 {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem detNeZero_35 {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
    (hu : LinearIndependent Ω u) (hh : ∀ i, u i = ∑ k, h i k • F k) : h.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw0
  have hs : ∑ i, w i • u i = 0 := by
    have : ∑ i, w i • u i = ∑ k, (Matrix.vecMul w h) k • F k := by
      simp only [hh, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, hw]
    simp
  funext i
  exact Fintype.linearIndependent_iff.mp hu w hs i

theorem integralIdentityEqDet_3 {m : ℕ} (comonInProof : ValuationMatrixCondition_3) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : UnivSupCondition b ν E) (hF : UnivSupCondition b ν' F) (submoduleSpanInProof_53 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    logLeNatAbs (integralIdentity Ω ν u) - logLeNatAbs (integralIdentity Ω ν' u) + logLeNatAbs (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hgEImpl : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    UnivSupCondition.yMemSubmodule_2 (u i) (submoduleSpanInProof_53 ▸ hu i)
  have constantHImpl : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    UnivSupCondition.yMemSubmodule_2 (u i) (hFs ▸ hu i)
  choose g hg using hgEImpl
  choose h hh using constantHImpl
  have hMulEqOne_3 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply eIdentity_8 hF.linearIndependentGtPow
    rw [← sumIdentity_656 F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have hdescInProof_2 : integralIdentity Ω ν u = b (Matrix.of g).det := by
    rw [← comonInProof Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have hFInProof_2 : integralIdentity Ω ν' u = b (Matrix.of h).det := by
    rw [← comonInProof Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := detNeZero_35 (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [hMulEqOne_3, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have inlInr : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [hdescInProof_2, hFInProof_2, hm, map_mul, mulBoundInProof_5 hg0 inlInr]
  ring

theorem dropEqDet {m : ℕ} (comonInProof : ValuationMatrixCondition_3) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : UnivSupCondition b ν E) (hF : UnivSupCondition b ν' F) (submoduleSpanInProof_53 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + logLeNatAbs (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := PeriodPairMatrixPrimData.finrankIdentity_3 hE submoduleSpanInProof_53
  have : FiniteDimensional Ω W := PeriodPairMatrixPrimData.instFiniteDimensionalFractionRing ⟨m, E, submoduleSpanInProof_53, hE⟩
  obtain ⟨hli, -⟩ := linearIndependentEqW W
  have hmem := framePreMembership W
  unfold drop
  revert hli hmem
  generalize algebraMapIdentity W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact integralIdentityEqDet_3 comonInProof hE hF submoduleSpanInProof_53 hFs N hN u hmem hli

theorem appendInProof_2 {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : UnivSupCondition b ν (Fin.append e e')) : UnivSupCondition b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    · simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem valuationBound_19 {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
    b A.det ≤ C ^ s := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have hp : b (∏ i, A (σ i) i) ≤ C ^ s := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => b (A (σ i) i)) C fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]; exact hp

end Arithmetic.FunctionFieldCurves.LeInvIffMulLeDetReindexSelfTheory

namespace Arithmetic.FunctionFieldCurves

open Module LeInvIffMulLeDetReindexSelfTheory
open scoped NNReal

theorem appendFinrankIdentity : ArithmeticCondition_349 := by
  intro hSub comonInProof _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, consSelfTail⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, hAppendInProof⟩ := hSub Ω V b ν' W W' hν' hle
  have hAppendIdentity := appendInProof_2 consSelfTail
  have hAppendIdentity_3 := appendInProof_2 hAppendInProof
  have hr : r₁ = r := by
    rw [← PeriodPairMatrixPrimData.finrankIdentity_3 hAppendIdentity_3 hf, PeriodPairMatrixPrimData.finrankIdentity_3 hAppendIdentity he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← PeriodPairMatrixPrimData.finrankIdentity_3 hAppendInProof hF, PeriodPairMatrixPrimData.finrankIdentity_3 consSelfTail hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with hBallIdentity_2
  set F := Fin.append f f' with hArgIdentity
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    UnivSupCondition.yMemSubmodule_2 (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have inlInr : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := UnivSupCondition.yMemSubmodule_2 (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply eIdentity_8 hAppendInProof.linearIndependentGtPow
      rw [← hN]
      simp only [hBallIdentity_2, hArgIdentity, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      exact ha
    rw [h1]
    simp
  let P := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N
  let A := P.toBlocks₁₁
  let D := P.toBlocks₂₂
  have hP : P = Matrix.fromBlocks A 0 P.toBlocks₂₁ D := by
    rw [← Matrix.fromBlocks_toBlocks P]
    congr 1
    funext i j
    show N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    simpa [N] using inlInr i j
  have hdetImpl : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [hBallIdentity_2, hArgIdentity, Fin.sum_univ_add, Fin.append_left, Fin.append_right, inlInr, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := dropEqDet comonInProof consSelfTail hAppendInProof hE hF N hN
  obtain ⟨hW', -⟩ := dropEqDet comonInProof hAppendIdentity hAppendIdentity_3 he hf A hA
  rw [hdetImpl] at hd hW
  have hA0Impl : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, mulBoundInProof_5 hA0Impl hD0] at hW
  have hNormLeX : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [hBallIdentity_2]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [hBallIdentity_2] using consSelfTail.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [hBallIdentity_2, Fin.append_right] at this
      rw [this]
      exact hAppendInProof _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have hbdImpl : logLeNatAbs (c⁻¹ ^ s₁) ≤ logLeNatAbs (b D.det) := negLeNegIffLogLeLogLe (pos_iff_ne_zero.mpr hD0) (valuationBound_19 D _ hNormLeX)
  rw [subEqCard_2, logInvEq] at hbdImpl
  rw [PeriodPairMatrixPrimData.finrankIdentity_3 consSelfTail hE, PeriodPairMatrixPrimData.finrankIdentity_3 hAppendIdentity he]
  push_cast
  linarith

end Arithmetic.FunctionFieldCurves
