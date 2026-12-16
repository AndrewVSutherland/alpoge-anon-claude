import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section

namespace SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def cardFactorial_15 (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (toLexInProof g M)).factorial

private theorem cardFactorialPos {M : ℕ} (hM : 0 < M) : 0 < cardFactorial_15 g M := by
  unfold cardFactorial_15; have := Nat.factorial_pos (Fintype.card (toLexInProof g M)); positivity

private theorem evenCardFactorial (g M : ℕ) : Even (cardFactorial_15 g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (toLexInProof g M)).factorial, by unfold cardFactorial_15; ring⟩

private theorem arithmeticActionIdentity (hL2 : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) := by
  obtain ⟨hact, hspImpl, -, hQ⟩ := hL2 g
  have hmul : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := by
    ext i j; simp [derivationInProof, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (hspImpl δ).1).2 τ hτ).2.2 _ (hspImpl γ).1]

private theorem arithmeticActionMembership (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨hact, hspImpl, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (hspImpl γ).1).2 τ hτ).1

private theorem arithmeticActionIdentity_11 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl (-γ.1) τ = arithmeticActionImpl γ.1 τ := by
  obtain ⟨hact, hspImpl, h1, hQ⟩ := hL2 g
  have hneg : derivationInProof (-γ.1) = -1 * derivationInProof γ.1 := by ext i j; simp [derivationInProof]
  have hm1 : (-1 : matrixSymplecticGroup g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (hspImpl γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem denIdentity_2 (γ : matrixSymplecticGroup g ℤ) (τ : Pt g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem cardFactorialEqDen {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hB : Base g M c 𝒯) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) (hNeInProof : spanBound M τ ≠ 0) {s : ℂ}
    (hs : spanBound M (arithmeticActionImpl γ.1 τ) = s • spanBound M τ) :
    s ^ (2 * cardFactorial_15 g M) = (den γ.1 τ).det ^ cardFactorial_15 g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * spanBound M τ (π i) = t * ζ i * spanBound M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, spanBound M τ i ≠ 0 := by
    by_contra! h0; exact hNeInProof (funext h0)
  have hiterImpl : ∀ m : ℕ, s ^ m * spanBound M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * spanBound M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (toLexInProof g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have hZImpl : (∏ j ∈ Finset.range (Fintype.card (toLexInProof g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := hiterImpl (Fintype.card (toLexInProof g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show cardFactorial_15 g M = 8 * M ^ 2 * (Fintype.card (toLexInProof g M)).factorial from rfl]
  generalize (Fintype.card (toLexInProof g M)).factorial = n at hsn' hZImpl ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' hZImpl
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, hZImpl]; ring

private theorem arithmeticActionEqDen (hL2 : TendstoFilterCondition) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (submoduleAddSubmonoid g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : Over Γ M) (hf : IsFormImpl Γ k f)
    {γ : submoduleAddSubmonoid g} (hγ : γ ∈ adjoinLeSubmodule g M) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    f (arithmeticActionImpl γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (arithmeticActionImpl γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.idealIdentity_2 γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : submoduleAddSubmonoid g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', arithmeticActionIdentity_11 hL2 γ hτ, denIdentity_2, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem matrixPosSemidef_2 {c : ℝ} (hc : 0 < c) {τ : Pt g} (hτ : MatrixIsSymmHermiteHermiteData c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem starLeDetIdentity_2 (hL2 : TendstoFilterCondition) (hsnInProof : SubmoduleCondition_9) (hA2 : submoduleMatrix_4) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : Over Γ M) (hf : IsFormImpl Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ pNeEval g, ‖f τ‖ ≤ C * ‖spanBound M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, hred, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, hdec⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) := Fintype.ofFinite _
  choose C hC using fun q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  have hh : ((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ * γ ∈ adjoinLeSubmodule g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : arithmeticActionImpl γ.1 τ ∈ pNeEval g := hγ.1
  have hX := arithmeticActionIdentity hL2 ((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ γ hτ
  have h1 : ‖f (arithmeticActionImpl (((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases arithmeticActionEqDen hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (matrixPosSemidef_2 hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (hdec _ ((hsnInProof g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have hValueNonneg_47 : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have hE0 := norm_nonneg (den ((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹.1 (arithmeticActionImpl γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹.1 (arithmeticActionImpl γ.1 τ)).det‖ = E at h2 h4 hE0
  have hE : E * δ ^ 2 ≤ D * ‖spanBound M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖spanBound M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (arithmeticActionImpl ((QuotientGroup.mk γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M).out)⁻¹.1
          (arithmeticActionImpl γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖spanBound M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖spanBound M τ‖ ^ (2 * k)) := by ring
  have keyImpl := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact keyImpl

private theorem normLeB_7 (hsnInProof_2 : MatrixPosSemidefCondition) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ pNeEval g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖spanBound M τ‖ ≤ B := by
  choose C hC using fun i : toLexInProof g M => hsnInProof_2 g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem cardFactorialGt (hL2 : TendstoFilterCondition) (hsnInProof : SubmoduleCondition_9) (hA2 : submoduleMatrix_4) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : Over Γ M) (hf : IsFormImpl Γ k f) :
    SpanBoundBddAevalIdentityData M (2 * cardFactorial_15 g M * k) fun τ => f τ ^ cardFactorial_15 g M := by
  obtain ⟨C, hC⟩ := starLeDetIdentity_2 hL2 hsnInProof hA2 hl hΓ hf
  obtain ⟨-, -, -, hDifferentiableOnEqBy, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ cardFactorial_15 g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact hDifferentiableOnEqBy τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have hkeyImpl := cardFactorialEqDen hB γ hτ (hDifferentiableOnEqBy τ hτ) hs
    show f (arithmeticActionImpl γ.1 τ) ^ cardFactorial_15 g M = s ^ (2 * cardFactorial_15 g M * k) * f τ ^ cardFactorial_15 g M
    rw [pow_mul s (2 * _) k, hkeyImpl]
    rcases arithmeticActionEqDen hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(evenCardFactorial g M).neg_pow]; ring
  · calc ‖f τ ^ cardFactorial_15 g M‖ = ‖f τ‖ ^ cardFactorial_15 g M := norm_pow _ _
      _ ≤ (|C| * ‖spanBound M τ‖ ^ (2 * k)) ^ cardFactorial_15 g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ cardFactorial_15 g M * ‖spanBound M τ‖ ^ (2 * cardFactorial_15 g M * k) := by ring

private theorem isFormGtEval_3 (hL2 : TendstoFilterCondition) (hA2 : submoduleMatrix_4) (hsnInProof_2 : MatrixPosSemidefCondition) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hl : MatrixZModCondition g M 𝒯) (k : ℕ) (P : MvPolynomial (toLexInProof g M) ℂ) (hP : P.IsHomogeneous k) :
    IsFormImpl (adjoinLeSubmodule g M) (cardFactorial_15 g M * k) fun τ => eval (spanBound M τ) P ^ (2 * cardFactorial_15 g M) := by
  obtain ⟨hstab, -, -, hDifferentiableOnEqBy, -, -, hnorm, hform⟩ := hA2 g M 𝒯 hl
  have hu := hform k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.differentiableAtGtTop.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have hkeyImpl := cardFactorialEqDen hB γ hτ (hDifferentiableOnEqBy τ hτ) hs
    have hinv := hu.inv τ hτ (arithmeticActionImpl γ.1 τ) (arithmeticActionMembership hL2 γ hτ) s hs
    show eval (spanBound M (arithmeticActionImpl γ.1 τ)) P ^ (2 * cardFactorial_15 g M) =
      (den γ.1 τ).det ^ (cardFactorial_15 g M * k) * eval (spanBound M τ) P ^ (2 * cardFactorial_15 g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, hkeyImpl]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, hBd⟩ := normLeB_7 hsnInProof_2 M hc
    refine ⟨|C₀| ^ (2 * cardFactorial_15 g M) * B ^ (2 * cardFactorial_15 g M * k), fun τ hτ hpos => ?_⟩
    have hX := arithmeticActionMembership hL2 γ hτ
    calc ‖eval (spanBound M (arithmeticActionImpl γ.1 τ)) P ^ (2 * cardFactorial_15 g M)‖
        = ‖eval (spanBound M (arithmeticActionImpl γ.1 τ)) P‖ ^ (2 * cardFactorial_15 g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ k) ^ (2 * cardFactorial_15 g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * cardFactorial_15 g M) * (‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 2) ^ (cardFactorial_15 g M * k) := by ring
      _ = |C₀| ^ (2 * cardFactorial_15 g M) * (‖(den γ.1 τ).det‖ * ‖spanBound M τ‖ ^ 2) ^ (cardFactorial_15 g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * cardFactorial_15 g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (cardFactorial_15 g M * k) := by
          gcongr; exact hBd τ hτ hpos
      _ = |C₀| ^ (2 * cardFactorial_15 g M) * B ^ (2 * cardFactorial_15 g M * k) * ‖(den γ.1 τ).det‖ ^ (cardFactorial_15 g M * k) := by
          ring

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

open SiegelModularVarieties.QuotientGroupMkOutEqMulTheory in
theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.cardFactorialMap : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.SubmoduleCondition_9 → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.MatrixPosSemidefCondition → SiegelModularVarieties.SubgroupOverCondition := by
  intro hL2 hsnInProof hA2 hsnInProof_2 g M 𝒯 hl
  exact ⟨cardFactorial_15 g M, cardFactorialPos hl.1, fun Γ k f hΓ hf => cardFactorialGt hL2 hsnInProof hA2 hl hΓ hf,
    fun k P hP => isFormGtEval_3 hL2 hA2 hsnInProof_2 hl k P hP⟩
