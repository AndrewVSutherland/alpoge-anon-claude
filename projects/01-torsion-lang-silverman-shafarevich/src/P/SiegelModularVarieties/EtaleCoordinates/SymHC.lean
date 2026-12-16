import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem TotalDegreeCondition.mono {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) {X X' : ℝ} (h : TotalDegreeCondition v X) (hX : X ≤ X') : TotalDegreeCondition v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using hvImpl.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def subalgebraSubmodule_3 (g : ℕ) : Subalgebra ℂ (submoduleInProof_9 g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ submoduleInProof_11 g, ∀ X : ℝ, 1 ≤ X → TotalDegreeCondition v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v hvImpl X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v hvImpl X hX hs) (h' v hvImpl X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v hvImpl X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v hvImpl X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v hvImpl X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem AnalyticOnNhdSubmoduleCondition.subalgebraSubmodule_3 {F : submoduleInProof_9 g → ℂ} (h : AnalyticOnNhdSubmoduleCondition F) : F ∈ subalgebraSubmodule_3 g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v hvImpl X hX hs =>
    (h v hvImpl X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem submoduleMemSubalgebraSubmodule (γ : submoduleAddSubmonoid g) : (fun v : submoduleInProof_9 g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ subalgebraSubmodule_3 g := by
  have hs : SumMemSumFnCondition (subalgebraSubmodule_3 g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [symEqComapDistinct] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := SumMemSumFnCondition.det (𝓜 := subalgebraSubmodule_3 g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (subalgebraSubmodule_3 g).add_mem (((SumMemSumFnCondition.const _).mul hs) i j) (algebraMapMemConstMem _)
  exact ⟨C, n, hC, fun v hvImpl X hX hs => by simpa using h v hvImpl X hX hs⟩

theorem finInfLeExp (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem mulLeMulOfNonnegRightAbsNonneg {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : Pt g} (h : MatrixIsSymmHermiteHermiteData c τ) : MatrixIsSymmHermiteHermiteData c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem symNonneg (j2Impl : NumberFieldIsCMCondition) (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) (coreInProof_61 : SubmoduleIdealConditionCondition_2) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (toLexInProof g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : submoduleInProof_9 g → ℂ} (hF : AnalyticOnNhdSubmoduleCondition F)
    (γ : submoduleAddSubmonoid g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ submoduleInProof_11 g, MatrixIsSymmHermiteHermiteData c (sym (submoduleInProof_13 γ v)) →
      ‖aevalIdentity_3 M T (sym v) * F v‖ ≤ C * ‖spanBound M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (coreInProof_61 g).2 c hc
  obtain ⟨C2Impl, h2⟩ := (coreInProof_61 g).1 γ⁻¹
  obtain ⟨fEqFinrank, n, hC3, h3⟩ := (subalgebraSubmodule_3 g).mul_mem ((subalgebraSubmodule_3 g).pow_mem ((subalgebraSubmodule_3 g).add_mem (subalgebraSubmodule_3 g).one_mem (submoduleMemSubalgebraSubmodule γ)) k)
    hF.subalgebraSubmodule_3
  obtain ⟨logHeightDistinct, δ, hδ, h4⟩ := hB.decay
  obtain ⟨matrixLeSubmodule, h5⟩ := finInfLeExp (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|logHeightDistinct| * (fEqFinrank * ((|C2Impl| + 1) * (|C1| + 1) ^ 6) ^ n) * |matrixLeSubmodule| / δ ^ (k + 4 ^ g), by positivity, fun v hvImpl hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (j2Impl g).2.2.2 γ v hvImpl
  obtain ⟨s, hs1, hs2Impl⟩ := hs _ hvImpl
  rw [← ((exactsSubmoduleIdentity g v).2 γ hd).2.1] at hs2Impl
  set t := relBoundArithmeticAction (sym (submoduleInProof_13 γ v)) with ht
  have ht0Impl : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have z1Impl : TotalDegreeCondition (submoduleInProof_13 γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [symEqV] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have z2Impl := h2 _ hv' _ hX z1Impl
  rw [← hact, inv_mul_cancel, (j2Impl g).2.2.1 v hvImpl] at z2Impl
  have powMemAddSubmonoid := h3 v hvImpl ((|C2Impl| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (z2Impl.mono hvImpl (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C2Impl]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have hEquivIdentity : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have finCasesExacts : ‖s‖ ^ k * ‖F v‖ ≤ fEqFinrank * ((|C2Impl| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (powMemAddSubmonoid.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|C2Impl| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← hEquivIdentity, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have connInProof : δ ≤ ‖s‖ * ‖spanBound M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [hs2Impl, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have connInProof_2 : ‖s‖ ^ 4 ^ g * ‖aevalIdentity_3 M T (sym v)‖ ≤ |logHeightDistinct| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, hs2Impl, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [aevalIdentity_3, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖aevalIdentity_3 M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖aevalIdentity_3 M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖spanBound M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖aevalIdentity_3 M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖spanBound M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|logHeightDistinct| * Real.exp (-(δ * t))) * (fEqFinrank * ((|C2Impl| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖spanBound M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |logHeightDistinct| * (fEqFinrank * ((|C2Impl| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖spanBound M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t ht0Impl).trans (le_abs_self _)

theorem hstabHc : SubmoduleMatrixMatrixCondition := by
  intro a2 j2Impl exactsSubmoduleIdentity coreInProof_61 g M 𝒯 hL T hT k F hF hPowEqMatrix
  obtain ⟨hstab, -, hfin, hNeInProof, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, hred, -, hB⟩ := hL
  have hSymIdentity : ∀ τ ∈ pNeEval g, isTranscendenceBasisEqTrdeg τ ∈ submoduleInProof_11 g := fun τ h => by
    show sym _ ∈ pNeEval g
    rwa [(j2Impl g).1 τ h]
  have hinv : ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, ∀ s : ℂ, spanBound M τ' = s • spanBound M τ →
      aevalIdentity_3 M T τ' * F (isTranscendenceBasisEqTrdeg τ') = s ^ (k + 4 ^ g) * (aevalIdentity_3 M T τ * F (isTranscendenceBasisEqTrdeg τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : aevalIdentity_3 M T τ' = s ^ 4 ^ g * aevalIdentity_3 M T τ := by
      simp only [aevalIdentity_3, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : aevalIdentity_3 M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => hNeInProof τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : submoduleInProof_13 γ (isTranscendenceBasisEqTrdeg τ) = isTranscendenceBasisEqTrdeg (arithmeticActionImpl γ.1 τ) := by rw [submoduleInProof_13, (j2Impl g).1 τ hτ]
    have h3 := hPowEqMatrix γ hγ _ (hSymIdentity τ hτ) s (by rwa [h2, (j2Impl g).1 _ hτ', (j2Impl g).1 τ hτ]) (by rwa [(j2Impl g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have hCLeHi : ∀ T' : Finset (toLexInProof g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => aevalIdentity_3 M T' (of τ))
      {τ | of τ ∈ pNeEval g} := fun T' => by
    classical
    unfold aevalIdentity_3
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.differentiableAtGtTop a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (hCLeHi T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => isTranscendenceBasisEqTrdeg (of τ)) τ
      (hF.1 _ (hSymIdentity _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C hC0Impl hC using symNonneg j2Impl exactsSubmoduleIdentity coreInProof_61 hM hc' hB hT k hF
  have : Fintype (submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) := Fintype.ofFinite _
  refine ⟨∑ q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) γ
  have hvImpl := hSymIdentity τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (j2Impl g).2.2.2 h.1⁻¹ _ hvImpl
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((exactsSubmoduleIdentity g _).2 γ ((j2Impl g).2.2.2 γ _ hvImpl).1).2.1, (j2Impl g).1 τ hτ]
    exact mulLeMulOfNonnegRightAbsNonneg hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((adjoinLeSubmodule g M).inv_mem h.2) τ hτ
  have h2 : sym (submoduleInProof_13 h.1⁻¹ (isTranscendenceBasisEqTrdeg τ)) = arithmeticActionImpl (h.1⁻¹).1 τ := by rw [((exactsSubmoduleIdentity g _).2 _ hd).2.1, (j2Impl g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [symEqV] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M => C q.out) (fun q _ => hC0Impl _) (Finset.mem_univ _))
    (by positivity))

end SiegelModularVarieties.SequenceOfBlowupsCondition
