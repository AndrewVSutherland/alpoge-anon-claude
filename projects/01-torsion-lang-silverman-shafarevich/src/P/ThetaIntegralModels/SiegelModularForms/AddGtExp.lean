module
public import P.ThetaIntegralModels.GenericSmoothness.AevalElim
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.MatrixConditionSubmonoidSingleData

variable {g : ℕ}

private theorem isPrimitiveRoot_9 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (expInProof_7 M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem aevalElimIdentity_6 {M d : ℕ} {r : MvPolynomialCarrier_5 g M}
    (hr : r.IsWeightedHomogeneous (elimInProof_79 g M) d) (t : ℂ) (v : CharZeroDerivationRankGermData g M → ℂ) :
    aevalElim_5 (fun a => t * v a) r = t ^ d * aevalElim_5 v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [aevalElim_5, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [elimInProof_79]
    | some a => simp [elimInProof_79, mul_pow]

private theorem aevalElimIdentity_5 {M : ℕ} (s : EquivPermCarrier_3 g M) (v : CharZeroDerivationRankGermData g M → ℂ)
    (r : MvPolynomialCarrier_5 g M) :
    aevalElim_5 v (aevalElim_8 s r) =
      aevalElim_5 (fun a => expInProof_7 M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [aevalElim_8, ← AlgHom.comp_apply, comp_aeval, aevalElim_5]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem aevalElimIsWeightedHomogeneous {M d : ℕ} (s : EquivPermCarrier_3 g M) {r : MvPolynomialCarrier_5 g M}
    (hr : r.IsWeightedHomogeneous (elimInProof_79 g M) d) :
    (aevalElim_8 s r).IsWeightedHomogeneous (elimInProof_79 g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : MvPolynomialCarrier_5 g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (elimInProof_79 g M) (elimInProof_79 g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (elimInProof_79 g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (elimInProof_79 g M) (some (s.1 a)))
        simpa [elimInProof_79] using h
    rw [Arithmetic.AbelianHeights.aevalElim_8, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem mvPolynomialIdentity_203 {M : ℕ} (q : MvPolynomialCarrier_5 g M) (x : opensInProof g) :
    (aevalElim_7 g M q).1 x = aevalElim_5 (fun a => x.1 none * expInProof M (matrixInProof_68 x.1) a) q := by
  change ((subalgebraInProof_12.valueImpl x).restrictScalars ℚ) (aevalElim_7 g M q) = _
  rw [aevalElim_7, ← AlgHom.comp_apply, comp_aeval, aevalElim_5]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (subalgebraInProof_12.valueImpl x).commutes _
  | some a => exact expEqMatrix M a x

private theorem aevalElimIdentity_4 {g' M : ℕ} (j : Fin (g' + 1)) (q : MvPolynomialCarrier_5 (g' + 1) M) (y : opensInProof g') :
    (aevalElim_6 M j q).1 y = aevalElim_5 (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * expInProof M (matrixInProof_68 y.1) (a.erase j) else 0) q := by
  change ((subalgebraInProof_12.valueImpl y).restrictScalars ℚ) (aevalElim_6 M j q) = _
  rw [aevalElim_6, ← AlgHom.comp_apply, comp_aeval, aevalElim_5]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (subalgebraInProof_12.valueImpl y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact expEqMatrix M _ y
    · exact map_zero _

private theorem aevalElim_13 {M d : ℕ} {q : MvPolynomialCarrier_5 g M}
    (hq : q.IsWeightedHomogeneous (elimInProof_79 g M) d) : MatrixOpensCondition d (aevalElim_7 g M q) :=
  ⟨fun τ => aevalElim_5 (expInProof M τ) q, fun x => by
    rw [mvPolynomialIdentity_203, aevalElimIdentity_6 hq]⟩

private theorem MatrixOpensCondition.pow' {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) (n : ℕ) :
    MatrixOpensCondition (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change subalgebraInProof_12.valueImpl x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem aevalElimLeB {M : ℕ} (q : MvPolynomialCarrier_5 g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : CharZeroDerivationRankGermData g M → ℂ, ‖v‖ ≤ R → ‖aevalElim_5 v q‖ ≤ B := by
  have hc : Continuous fun v : CharZeroDerivationRankGermData g M → ℂ => aevalElim_5 v q := by
    have h : (fun v : CharZeroDerivationRankGermData g M → ℂ => aevalElim_5 v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (expInProof_7 M) v := by
      funext v
      rw [Function.comp_apply, aevalElim_5, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : CharZeroDerivationRankGermData g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v hvImpl => (hB v (by simpa using hvImpl)).trans (le_max_left _ _)⟩

private theorem aevalElimEqZero_3 {g' M : ℕ} {q : MvPolynomialCarrier_5 (g' + 1) M} (s : EquivPermCarrier_3 (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) 0)
    (h : aevalElim_6 M j (aevalElim_8 s q) = 0) : aevalElim_7 (g' + 1) M q = 0 := by
  have hconst : ∀ v, aevalElim_5 v q = aevalElim_5 (fun _ => 0) q := fun v => by
    have h0 := aevalElimIdentity_6 hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := siegelMatrix (g := g')
  have hy := congrArg (fun F : subalgebraOpens g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [aevalElimIdentity_4, aevalElimIdentity_5] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [mvPolynomialIdentity_203, hconst]
  exact hy

private def arithmeticAbelianHeights_305 {M : ℕ} (ℓ : ℕ)
    (i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData g M) :
    MvPolynomialCarrier_5 g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem isWeightedHomogeneousElim {M : ℕ} (ℓ : ℕ)
    (i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData g M) :
    (arithmeticAbelianHeights_305 ℓ i).IsWeightedHomogeneous (elimInProof_79 g M) (Fintype.card (CharZeroDerivationRankGermData g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : MvPolynomialCarrier_5 g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (elimInProof_79 g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (elimInProof_79 g M) (some i.2)).pow ℓ
  simpa [arithmeticAbelianHeights_305, elimInProof_79] using h1.mul h2

private theorem aevalElimEqProd {M : ℕ} (ℓ : ℕ)
    (i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData g M)
    (v : CharZeroDerivationRankGermData g M → ℂ) :
    aevalElim_5 v (arithmeticAbelianHeights_305 ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [arithmeticAbelianHeights_305, aevalElim_5, map_prod]

private theorem aevalElimEqExp {M : ℕ} (ℓ : ℕ)
    (i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData g M) :
    aevalElim_7 g M (arithmeticAbelianHeights_305 ℓ i) = (expInProof_16 M i.1.1).1 * expInProof_5 M i.2 ^ ℓ := by
  rw [expInProof_16, SubmonoidClass.coe_finsetProd]
  simp [arithmeticAbelianHeights_305, aevalElim_7, map_prod]

private theorem aevalElimLeMax {M : ℕ} [DecidableEq (EquivPermCarrier_3 g M)] {c c' C₀ : ℝ}
    (r : EquivPermCarrier_3 g M → Fin g → MvPolynomialCarrier_5 g M) (CsImpl : EquivPermCarrier_3 g M → Fin g → ℝ)
    (B : EquivPermCarrier_3 g M → EquivPermCarrier_3 g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, SiegelCondition c τ →
      ‖aevalElim_5 (expInProof M τ) (aevalElim_8 s (r s j))‖ ≤ CsImpl s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : CharZeroDerivationRankGermData g M → ℂ), ‖v‖ ≤ C₀ → ‖aevalElim_5 v (aevalElim_8 s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → ‖expInProof M τ‖ ≤ C₀) (s : EquivPermCarrier_3 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelCondition c τ) :
    ‖aevalElim_5 (expInProof M τ) (aevalElim_8 s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (CsImpl s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * hermiteInProof τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * hermiteInProof τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (CsImpl s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖aevalElim_5 (expInProof M τ) (aevalElim_8 s (r s j))‖ ≤
      (∏ j, max (CsImpl s j) 0) * Real.exp (-c' * hermiteInProof τ / M ^ 2) := by
    have hexpImpl : Real.exp (-c' * hermiteInProof τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, hermiteInProof, Finset.mul_sum, Finset.sum_div]
    rw [hexpImpl, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖aevalElim_5 (expInProof M τ) (aevalElim_8 s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (CsImpl s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (CsImpl s j) 0) * Real.exp (-c' * hermiteInProof τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (CsImpl s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * hermiteInProof τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem siegelConditionExp {M : ℕ} [DecidablePred (ArithmeticAbelianHeightsCondition_9 (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (hA0Impl : 0 ≤ A) (hred : MatrixSiegelCondition_53 g M c)
    (hlowImpl : ∀ τ, SiegelCondition c τ → ∀ s : CharZeroDerivationRankGermData g M, ∃ a, ArithmeticAbelianHeightsCondition_16 a s ∧
      C₁ * Real.exp (-K * hermiteInProof τ / M ^ 2) ≤ ‖expInProof M τ a‖)
    (hExpBound_9 : ∀ τ, SiegelCondition c τ → ∃ a : CharZeroDerivationRankGermData g M, 1 / 2 ≤ ‖expInProof M τ a‖)
    {p : MvPolynomialCarrier_5 g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (CharZeroDerivationRankGermData g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (elimInProof_79 g M) D)
    (hLogBound_50 : ∀ s τ, SiegelCondition c τ →
      ‖aevalElim_5 (expInProof M τ) (aevalElim_8 s p)‖ ≤ A * Real.exp (-c' * hermiteInProof τ / M ^ 2))
    (realInProof_40 : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : opensInProof g) :
    ‖(aevalElim_7 g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData g M =>
        (aevalElim_7 g M (arithmeticAbelianHeights_305 ℓ i)).1 x‖ ^ D := by
  have oneLeExpExp := isPrimitiveRoot_9 hM
  have h8Impl : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hNormEqNorm'EqOne : ‖expInProof_7 M‖ = 1 := oneLeExpExp.norm'_eq_one h8Impl
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := hred (matrixInProof_68 x.1) x.2
  set τ := matrixInProof_68 x.1 with matrixInProof_982
  set τ' := Γ.act τ with hτ'
  set hFiniteIndexEqBy := Γ.factor τ with factorInProof
  set κ := x.1 none with hκ
  let hEqInProof_71 : EquivPermCarrier_3 g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero h8Impl)⟩)
  have hθ : expInProof M τ =
      fun a => hFiniteIndexEqBy * (expInProof_7 M ^ (hEqInProof_71.2 a : ℕ) * expInProof M τ' (hEqInProof_71.1 a)) := by
    funext a
    rw [Γ.expEqIntermediateField τ x.2 a]
    have hpowImpl : expInProof_7 M ^ Γ.exponent a = expInProof_7 M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, oneLeExpExp.pow_eq_one,
        one_pow, one_mul]
    show _ = hFiniteIndexEqBy * (expInProof_7 M ^ (Γ.exponent a % (8 * M ^ 2)) * expInProof M τ' (Γ.perm a))
    rw [hpowImpl]
    ring
  have hnorm : ∀ a, ‖expInProof M τ a‖ = ‖hFiniteIndexEqBy‖ * ‖expInProof M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, hNormEqNorm'EqOne, one_pow, one_mul]
    rfl
  set V := aevalElim_5 (expInProof M τ') (aevalElim_8 hEqInProof_71 p) with hVdef
  have hPx : (aevalElim_7 g M p).1 x = κ ^ D * (hFiniteIndexEqBy ^ D * V) := by
    rw [mvPolynomialIdentity_203, ← matrixInProof_982, ← hκ, aevalElimIdentity_6 hp, hθ, aevalElimIdentity_6 hp, hVdef,
      aevalElimIdentity_5]
  have hAevalElimIdentity : (aevalElim_7 g M p ^ (n₂ + ℓ)).1 x = (aevalElim_7 g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (subalgebraInProof_12.valueImpl x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * hermiteInProof τ' / M ^ 2) := hLogBound_50 hEqInProof_71 τ' hΓ
  let lift : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' liftInProof_71 liftInProof_68 using fun t => hlowImpl τ' hΓ (lift t)
  have hPerm : ArithmeticAbelianHeightsCondition_9 σ' := fun t j =>
    ⟨(liftInProof_71 t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (liftInProof_71 t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.permIff h2
  let σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : ArithmeticAbelianHeightsCondition_9 σ := by
    rw [he σ]
    convert hPerm using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := hExpBound_9 τ' hΓ
  let i₀ : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have hstalk : ‖(aevalElim_7 g M (arithmeticAbelianHeights_305 ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖hFiniteIndexEqBy‖) ^ (n₂ + ℓ) * ((∏ t, ‖expInProof M τ' (σ' t)‖) * ‖expInProof M τ' a₀‖ ^ ℓ) := by
    rw [mvPolynomialIdentity_203, ← matrixInProof_982, ← hκ, aevalElimIdentity_6 (isWeightedHomogeneousElim ℓ i₀),
      aevalElimEqProd]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖expInProof M τ' (σ' t)‖), pow_add]
    ring
  have hprodImpl : (C₁ * Real.exp (-K * hermiteInProof τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖expInProof M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * hermiteInProof τ' / M ^ 2)) ^ n₂
        = ∏ _t : CharZeroDerivationRankGermData g 2, C₁ * Real.exp (-K * hermiteInProof τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => liftInProof_68 t
  have hT : 0 ≤ hermiteInProof τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have hexpImpl : Real.exp (-c' * hermiteInProof τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * hermiteInProof τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ hermiteInProof τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * hermiteInProof τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (hermiteInProof τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * hermiteInProof τ' / M ^ 2) = -(D * n₂ * K) * (hermiteInProof τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right realInProof_40 hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖hFiniteIndexEqBy‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hPowEqPowNonneg_18 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have finrankLog_3 : (‖κ‖ * ‖hFiniteIndexEqBy‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * hermiteInProof τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(aevalElim_7 g M (arithmeticAbelianHeights_305 ℓ i₀)).1 x‖ := by
    rw [hstalk]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hprodImpl (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      hPowEqPowNonneg_18 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg hA0Impl _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) hPowEqPowNonneg_18) _)
  have hlow0 : 0 ≤ (‖κ‖ * ‖hFiniteIndexEqBy‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * hermiteInProof τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) hPowEqPowNonneg_18)
  calc ‖(aevalElim_7 g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖hFiniteIndexEqBy‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [hAevalElimIdentity, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖hFiniteIndexEqBy‖) ^ D * (A * Real.exp (-c' * hermiteInProof τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖hFiniteIndexEqBy‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * hermiteInProof τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖hFiniteIndexEqBy‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * hermiteInProof τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left hexpImpl (mul_nonneg (pow_nonneg hy _) (pow_nonneg hA0Impl _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖hFiniteIndexEqBy‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * hermiteInProof τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(aevalElim_7 g M (arithmeticAbelianHeights_305 ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlow0 finrankLog_3 D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} ×
          CharZeroDerivationRankGermData g M => (aevalElim_7 g M (arithmeticAbelianHeights_305 ℓ i)).1 x) i₀) D) hC

private theorem powMemI_5 {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have hMvPolynomialIdentity_15 : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra hNeInProof
      push Not at hNeInProof
      have h0 : mm = 0 := Finsupp.ext fun i => hNeInProof i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (hMvPolynomialIdentity_15 _ (by simp at hj; omega)))

theorem addGtExp {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : FactorialConditionCondition (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, ArithmeticAbelianHeightsCondition_25 g'' M) :
    ∀ r : EquivPermCarrier_3 (g' + 1) M → Fin (g' + 1) → MvPolynomialCarrier_5 (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) d) →
      (∀ s j, aevalElim_6 M j (aevalElim_8 s (r s j)) = 0) →
      (⟨aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j), aevalElimMembership M _⟩ : subalgebraSubalgebraOpens (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M //
          ArithmeticAbelianHeightsCondition_9 σ} => expInProof_16 M σ.1)).radical := by
  classical
  have hc := hL.matrixPosDef_2
  have hM := hL.aIdentity
  have h4 := hL.mDivisibility
  have hA := hL.factorialCondition
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', finsuppSingle_53⟩ := aevalElimIdentity_3 g' hc
  obtain ⟨K, hK, expInProof_151⟩ := expLeNorm_3 (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := normLeC_2 (g' + 1) hc
  intro r hhom hdegImpl
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h8Impl : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, hlowImpl⟩ := expInProof_151 M hM hL.factorialCondition_2 h2
  have hExpBound_9 := normBoundInProof_73 (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : subalgebraSubalgebraOpens (g' + 1) M := ⟨aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j), aevalElimMembership M _⟩
    with hSubringGtMvPolynomial
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | hNNRealIdentity
  ·
    obtain ⟨s₀⟩ : Nonempty (EquivPermCarrier_3 (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero h8Impl⟩)⟩
    have hd0Impl : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [hd0Impl] at hr0
    have h0 : aevalElim_7 (g' + 1) M (r s₀ 0) = 0 := aevalElimEqZero_3 s₀ 0 hr0 (hdegImpl s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp hNNRealIdentity
  generalize hn₂ : Fintype.card (CharZeroDerivationRankGermData (g' + 1) 2) = n₂
  have hCardPosIdentity_2 : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose CsImpl hCs using fun (s : EquivPermCarrier_3 (g' + 1) M) (j : Fin (g' + 1)) =>
    finsuppSingle_53 M hM j _ (d s j) (aevalElimIsWeightedHomogeneous s (hd s j)) (hdegImpl s j)
  choose B hB0 hB using fun (s s' : EquivPermCarrier_3 (g' + 1) M) (j : Fin (g' + 1)) =>
    aevalElimLeB (aevalElim_8 s (r s' j)) C₀
  have hA0Impl : 0 ≤ ∑ s, (∏ j, max (CsImpl s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := siegelConditionExp hM h2 hc hC₁ hA0Impl (hL.infInProof_2 le_rfl) hlowImpl hExpBound_9 hn₂ hp
    (fun s τ hτ => aevalElimLeMax r CsImpl B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have hform : ∀ i : {σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M // ArithmeticAbelianHeightsCondition_9 σ} ×
      CharZeroDerivationRankGermData (g' + 1) M, MatrixOpensCondition (n₂ + ℓ) (aevalElim_7 (g' + 1) M (arithmeticAbelianHeights_305 ℓ i)) := by
    intro i
    rw [← hn₂]
    exact aevalElim_13 (isWeightedHomogeneousElim ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => aevalElim_7 (g' + 1) M (arithmeticAbelianHeights_305 ℓ i))
    (aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨aevalElimMembership M _, hform i⟩)
    (by omega) (pow_mem (aevalElimMembership M _) _) ((aevalElim_13 hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M // ArithmeticAbelianHeightsCondition_9 σ} ×
      CharZeroDerivationRankGermData (g' + 1) M → subalgebraSubalgebraOpens (g' + 1) M :=
    fun i => ⟨aevalElim_7 (g' + 1) M (arithmeticAbelianHeights_305 ℓ i), aevalElimMembership M _⟩
  have hF' : ∀ i, F' i = expInProof_16 M i.1.1 *
      ⟨expInProof_5 M i.2, expMembership_3 M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact aevalElimEqExp ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M //
      ArithmeticAbelianHeightsCondition_9 σ} × CharZeroDerivationRankGermData (g' + 1) M) ℚ,
      ((aeval F' q : subalgebraSubalgebraOpens (g' + 1) M) : subalgebraOpens (g' + 1)) =
        aeval (fun i => aevalElim_7 (g' + 1) M (arithmeticAbelianHeights_305 ℓ i)) q := fun q => by
    change (subalgebraSubalgebraOpens (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine powMemI_5 _ F' (fun i => ?_) hNNRealIdentity Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem addGtExp_2 (hr : ArithmeticAbelianHeightsCondition_7) (hf : ArithmeticAbelianHeightsCondition_20) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : EquivPermCarrier_3 (g' + 1) M → Fin (g' + 1) → MvPolynomialCarrier_5 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) d) →
        (∀ s j, aevalElim_6 M j (aevalElim_8 s (r s j)) = 0) →
        (⟨aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j), aevalElimMembership M _⟩ : subalgebraSubalgebraOpens (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M //
            ArithmeticAbelianHeightsCondition_9 σ} => expInProof_16 M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := existsRangeMemRange hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM hOneBound_23 h4 => ?_⟩
  refine addGtExp hg (hL M (by omega) hM h4) fun g'' hAlgebraicIndependentEqBy => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end Arithmetic.AbelianHeights
