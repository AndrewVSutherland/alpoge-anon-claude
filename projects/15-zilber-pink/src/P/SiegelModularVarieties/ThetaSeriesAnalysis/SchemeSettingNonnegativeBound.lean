import P.SiegelModularVarieties.ThetaSeriesAnalysis.DetGtFromBlocks
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MatrixNeZero
import P.SiegelModularVarieties.LieNormalizers.DenseRangeDifferentiable

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
open AlgebraicNumbersCondition

theorem schemeSettingNonnegativeBound : SubmoduleInrInlCondition_2 := fun schemeSetting tm mvPolynomialSubring g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := mulMemOfReal hM
  have N := (nonnegativeBound_4 g).2
  have hNonnegativeEqBy : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (nonnegativeInProof g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have hNonnegativeEqZpowLeZpowRight : (nonnegativeInProof g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (eeImpl i + eeImpl i') j ∧ ((eeImpl i + eeImpl i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ eeImpl i j ∧ eeImpl i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [eeImpl, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ mvPowerSeries g, ∀ i j c, intermediateFieldInProof M (eeImpl i + eeImpl j) c 1 v ≠ 0 := fun v hvImpl i j c z => by
    have a := (mvPolynomialSubring g _ (fun l => (eeImpl i + eeImpl j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v hvImpl).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show smImpl _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → submoduleInProof_9 g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have hLNonneg : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ ThetaGaloisAction.valueNeZero _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → matrixInProof_24 (fun v => (nonnegativeInProof g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (matrixInProof_43 v j j ^ 2)⁻¹).prod) fun v => intermediateFieldInProof M (eeImpl i + eeImpl i') 0 (fun u => (l.map fun j => u j - (eeImpl i + eeImpl i') j).prod) v /
        L (eeImpl i + eeImpl i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := mvPolynomialSubring g _ (fun j => (eeImpl i + eeImpl i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize eeImpl i + eeImpl i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [intermediateFieldInProof, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hNonnegativeEqBy (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le hNonnegativeEqZpowLeZpowRight
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have matrixIdentity_217 : ∀ i i', matrixInProof_24 (fun _ => 4 * (nonnegativeInProof g : ℝ) ^ (-16 : ℤ)) (logLeNatAbs M (eeImpl i + eeImpl i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (nonnegativeInProof g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [logLeNatAbs, hL, div_eq_mul_inv (log _)]; rfl
  have z : eeImpl (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, matrixInProof_24 (fun _ => 16 * (nonnegativeInProof g : ℝ) ^ (-16 : ℤ)) fun v : submoduleInProof_9 g => maxLeRange M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (matrixIdentity_217 (some p.1.1) (some p.1.2)) (existsCharZeroIsAlgClosed (matrixIdentity_217 (some p.1.1) none)))
      (existsCharZeroIsAlgClosed (matrixIdentity_217 (some p.1.2) none))) (matrixIdentity_217 none none)) fun _ _ => by linarith) fun v _ => by
        simp only [maxLeRange, z, add_zero, sub_eq_add_neg]
  have Ψ : PrimrecConstCondition (-15) 0 0 fun v : submoduleInProof_9 g => sym (maxLeRange M v) := .polynomialIdentity_2 tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v : submoduleInProof_9 g => maxLeRange M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : PrimrecConstCondition (-4) 0 0 _) p.1.1 p.1.2
  have D : PrimrecConstCondition (-15) 0 (-1) fun v : submoduleInProof_9 g => intermediateFieldPowerSeries M v - 1 := .polynomialIdentity_2 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v hvImpl => by
      have a := (intermediateFieldInProof_35 schemeSetting hM (eeImpl (some i)) 0).sub' schemeSetting (vMembership_6 schemeSetting hvImpl) (expSymGt schemeSetting j) (expSymGtZ schemeSetting (eeImpl (some i) j))
      have b := (intermediateFieldInProof_35 schemeSetting hM (eeImpl (some i)) 0).coeffMemW (v := v) (eeImpl (some i) j) fun _ => 1
      have n := ne v hvImpl (some i) none 0
      have l := hLNonneg (eeImpl (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : Pt g) i j = eeImpl (some i) j by
        simp [eeImpl, one_apply, Pi.single_apply, eq_comm], intermediateFieldPowerSeries, of_apply, Pi.one_def]
      field
  have m : PrimrecConstCondition (-15) (-1) (-1) (ofRealIdentity_4 (g := g) M) := .polynomialIdentity_2 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v hvImpl => by
      have l := hLNonneg 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), ofRealIdentity_4, of_apply, powerSeries, Pi.one_def]
      field
  obtain ⟨d, G⟩ := detGtFromBlocks tm D (H := fun v => (2 * Real.pi * I : ℂ) • ofRealIdentity_4 M v) (.polynomialIdentity_2 tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [subgroupEquiv, show sym (v + _) = _ from submoduleInProof_100.map_add _ _]; rfl,
    fun v hvImpl => ⟨ne v hvImpl, d v hvImpl, matrixNeZero_48 hvImpl (d v hvImpl) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', intermediateFieldInProof M (eeImpl i + eeImpl i') 0 1 v = ex (logLeNatAbs M (eeImpl i + eeImpl i') v) * L (eeImpl i + eeImpl i') v := fun i i' => by
    rw [logLeNatAbs, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v hvImpl _ _ _) (hLNonneg _ _)),
      div_mul_cancel₀ _ (hLNonneg _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v hvImpl i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (eeImpl (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [eeImpl, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), powerSeries, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← ThetaGaloisAction.addEqMul, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (eeImpl (some p.1.1) j : ℂ) + eeImpl (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, maxLeRange,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, symEqTop v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end SiegelOptimalBounds.P
