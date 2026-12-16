import P.EffectiveAbelianVarieties.TraceHeightBounds.Trace
import P.EffectiveAbelianVarieties.ComputableUniformBounds.MulLeCard2
import P.EffectiveAbelianVarieties.ComputableUniformBounds.SizeInrMemDisjSum

namespace ExplicitAbelianVarieties

open MvPolynomial Height ModelTranscendentalCondition IsLeftHeightTheory

section
variable {A M ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] {p : A → ι → ℂ} {t : M → A} {x : M → ι → ℚ}
  {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem evalRenameCommonGt (common : MvPolynomialIsHomogeneousCondition_12 p) {κ : Type} (φ : κ → ι) :
    MvPolynomialIsHomogeneousCondition_12 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem evalNeLogHeight [Finite ι] [Nonempty σ] (common : MvPolynomialIsHomogeneousCondition_12 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a, eval (p a ∘ φ) Q = 0)
    (addSubgroupInProof_4 : ∀ m, IdealSpanCondition (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → ℚ, (∀ a, eval (p a) (map (algebraMap ℚ ℂ) (kerEqIdeal f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (pderiv b (kerEqIdeal f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D * ((Fintype.card σ + 1) ^ D + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, LatticeSubmoduleCondition, hQ, hvImpl⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ := evalNeZero_9 (evalRenameCommonGt common φ) (Classical.arbitrary σ) free _ Q LatticeSubmoduleCondition
    hQ hvImpl
  obtain ⟨v, v1, v2, v3, gLePow⟩ := evalLeCard (algebraMap ℚ ℂ) (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (addSubgroupInProof_4 m).imp fun c hc => ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [kerEqIdeal, φ] using dense (kerEqIdeal f b ρ) (isHomogeneousInProof_4 b ρ)
        (fun m => by simpa [kerEqIdeal, φ] using hρ m) a) hR hw hs
  have e : map (algebraMap ℚ ℂ) (kerEqIdeal f b v) = rename φ (∑ m, C (algebraMap ℚ ℂ (v m)) * ∏ j, X (m j)) := by
    simp only [kerEqIdeal, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using gLePow⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, evalIdentity_59 hb]
    exact v2

private theorem rangeIdentity_89 (common : MvPolynomialIsHomogeneousCondition_12 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (addSubgroupInProof_4 : ∀ m, IdealSpanCondition (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι ℚ} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (E b)) ≠ 0) (r : ℕ) :
    IsLeftHeightTheory.OverValuationCondition_2 r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ ℚ) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) → Q = 0 := by
    intro Q j hj hQ hz
    by_contra LatticeSubmoduleCondition
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map (algebraMap ℚ ℂ)) fun m => ((addSubgroupInProof_4 m).evalEqZero_9 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map (algebraMap ℚ ℂ) (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => LatticeSubmoduleCondition ?_⟩
          refine map_injective _ (algebraMap ℚ ℂ).injective ((free _ j (hQ.map _) fun a => ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! hNeInProof
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine IsWeightedHomogeneousSingleCondition.evalEqZero_24 (T := Set.univ) (fun Q j hj hQ hz u _ => by rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu => ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := hNeInProof y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem mulLeRange_3 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : MvPolynomialIsHomogeneousCondition_12 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, matrixGt (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M → A} {x : M → ι → ℚ}
    (addSubgroupInProof_4 : ∀ m, IdealSpanCondition (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ boundInProof e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ)
    (completionIdentity : ∀ m π, IdealSpanCondition (algebraMap ℚ ℂ) π (matrixGt (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ formInProof_2 n * (μ + 1) + (∑ m ∈ Finset.range (boundInProof e n r), C m 1 : ℕ) := by
  classical
  obtain ⟨f, free⟩ := qEqZero T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ realInProof_37 impCastHomEq hPowEqOne_3 hLeTransIdentity_14 using evalNeLogHeight common free dependent addSubgroupInProof_4
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hpowImpl : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have hZImpl : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι hpowImpl
  have hRangeBase := Nat.mul_le_mul_left r hι
  have key := mulLeCard_3 (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := existsMvPolynomialAeval_3 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by omega) (fun b _ => isLeftInProof (by omega) b) μ₀
    (fun y hy => ?_) (rangeIdentity_89 (D := D - 1) common free addSubgroupInProof_4
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (isHomogeneousInProof_4 b (ρ b)).pderiv) impCastHomEq r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + 1) := by
      refine ((logHeightBound_9 ρ hPowEqOne_3).trans (Finset.sum_le_sum fun b _ => hLeTransIdentity_14 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast hpowImpl
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hZImpl) 1) hz (logHeight_nonneg _) (by positivity)
    rw [Rat.numberField_discr, Module.finrank_self, Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at key
    rw [boundInProof, formInProof_2]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [pderivGt_3]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (kerEqIdeal f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (kerEqIdeal f b (ρ b))) ≠ 0 :=
      ⟨((addSubgroupInProof_4 m).evalEqZero_9 (isHomogeneousInProof_4 b (ρ b))).1 (realInProof_37 b _), hs b hb⟩
    refine ⟨rangeValuationIdentityGt h1, low m, fun v hvImpl => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine completionIdentity m _ ?_
    obtain ⟨κ, hκ, hp⟩ := addSubgroupInProof_4 m
    have h2 := submatrixIdentity_8 (algebraMap ℚ ℂ) hκ h1 hvImpl (T (t m)) fun b _ j => by
      rw [← hp, ← pderivGt_2]
      exact kernel D _ ((isHomogeneousInProof_4 b (ρ b)).map _) (realInProof_37 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end ExplicitAbelianVarieties
