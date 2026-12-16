module
public import P.ThetaIntegralModels.GenericSmoothness.IsLtTransLe
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def ArithmeticAbelianHeightsCondition_9 {M : ℕ} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def expInProof_16 (M : ℕ) (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) : subalgebraSubalgebraOpens g M :=
  ∏ s, ⟨expInProof_5 M (σ s), expMembership_3 M (σ s)⟩

private theorem iffExtIffFunextIff_2 {M : ℕ} (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) :
    ArithmeticAbelianHeightsCondition_9 σ ↔ ∀ s, modLtTwoPos (σ s) = s := by
  simp [ArithmeticAbelianHeightsCondition_9, modLtTwoPos, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem ContDiffOnContDiffOnOpensPermData.permIff {M : ℕ} (h2 : 2 ∣ M) (Γ : ContDiffOnContDiffOnOpensPermData g M) :
    ∃ e : Equiv.Perm (CharZeroDerivationRankGermData g 2), ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M,
      (ArithmeticAbelianHeightsCondition_9 σ ↔ ArithmeticAbelianHeightsCondition_9 (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have hMBound_9 : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g 2 := fun t => modLtTwoPos (Γ.perm (isLtTransLe hMBound_9 t)) with hp
  have hcomm : ∀ a, modLtTwoPos (Γ.perm a) = p (modLtTwoPos a) := fun a => by
    have h : ArithmeticAbelianHeightsCondition_16 a (isLtTransLe hMBound_9 (modLtTwoPos a)) :=
      (iffExtIffFunextIff _ _).2 (tIdentity_23 hMBound_9 _).symm
    exact (iffExtIffFunextIff _ _).1 (Γ.permInProof_2 _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨modLtTwoPos (Γ.perm.symm (isLtTransLe hMBound_9 t)), by
    rw [← hcomm, Equiv.apply_symm_apply, tIdentity_23]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [iffExtIffFunextIff_2, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem normLeExp_47 (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
      ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_9 σ →
        ‖expInProof_27 M τ σ‖ ≤ C * Real.exp (-c' * hermiteInProof τ) := by
  obtain ⟨C₀, hC₀⟩ := normLeC_2 g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : CharZeroDerivationRankGermData g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (CharZeroDerivationRankGermData g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : CharZeroDerivationRankGermData g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖expInProof M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * hermiteInProof τ) * ∑ x, B x := by
    have hθ : expInProof M τ (σ s₀) = prodCexp_2 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [expInProof, tsumCongrMultisetEq, prodCexp]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (prodCexpExp hc (by positivity) hτ _ _ fun j n =>
      addBound_264 hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖expInProof M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (expInProof M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have hrestImpl : ∏ s ∈ Finset.univ.erase s₀, ‖expInProof M τ (σ s)‖ ≤
      K ^ Fintype.card (CharZeroDerivationRankGermData g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (CharZeroDerivationRankGermData g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [expInProof_27, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * hermiteInProof τ) * (∑ x, B x) *
        K ^ Fintype.card (CharZeroDerivationRankGermData g 2) :=
        mul_le_mul h₀ hrestImpl (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def ExpIdealCondition (g M : ℕ) : Prop :=
  (∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_9 σ →
    expInProof_16 M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨subalgebraOpens_3 M f, subalgebraOpensMembership M f⟩ : subalgebraSubalgebraOpens g M))).radical ∧
    expInProof_16 M σ ∈ (Ideal.span (Set.range fun E : Fin g → CharZeroDerivationRankGermData g M =>
      (⟨subalgebraOpens_4 M E, subalgebraOpensMembership_2 M E⟩ : subalgebraSubalgebraOpens g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    ∃ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_9 σ ∧ expInProof_27 M τ σ ≠ 0

private theorem expEqMatrix_3 (M : ℕ) (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M)
    (x : opensInProof g) :
    (expInProof_16 M σ).1.1 x = x.1 none ^ 4 ^ g * expInProof_27 M (matrixInProof_68 x.1) σ := by
  have h : (expInProof_16 M σ).1 = ∏ s, expInProof_5 M (σ s) := by
    simp [expInProof_16]
  change subalgebraInProof_12.valueImpl x (expInProof_16 M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (expInProof_5 M (σ s)).1 x = _
  simp only [expEqMatrix, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    cardEqPow_2, expInProof_27]

private theorem expMemIdeal_2 {M : ℕ} (hB : SubalgebraOpensOpensCondition g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → subalgebraOpens g) (hG : ∀ i, G i ∈ subalgebraSubalgebraOpens g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : opensInProof g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (matrixInProof_68 x.1) i)
    (σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ‖expInProof_27 M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    expInProof_16 M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : subalgebraSubalgebraOpens g M))).radical := by
  have hχ : ∀ x : opensInProof g, ((expInProof_16 M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * expInProof_27 M (matrixInProof_68 x.1) σ ^ N := fun x => by
    change subalgebraInProof_12.valueImpl x ((expInProof_16 M σ).1 ^ N) = _
    rw [map_pow]
    change ((expInProof_16 M σ).1.1 x) ^ N = _
    rw [expEqMatrix_3, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : opensInProof g, ‖((expInProof_16 M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have hvImpl : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (matrixInProof_68 x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, hvImpl, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖expInProof_27 M (matrixInProof_68 x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (matrixInProof_68 x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (matrixInProof_68 x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((expInProof_16 M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((subalgebraSubalgebraOpens g M).pow_mem (expInProof_16 M σ).2 N)
    ⟨fun τ => expInProof_27 M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → subalgebraSubalgebraOpens g M := fun i => ⟨G i, hG i⟩ with hG'
  have hvalImpl : ∀ R : MvPolynomial ι ℚ, (subalgebraSubalgebraOpens g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (subalgebraSubalgebraOpens g M).val) R
  have heq' : (expInProof_16 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (expInProof_16 M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : subalgebraSubalgebraOpens g M) : subalgebraOpens g) =
        MvPolynomial.aeval G R := hvalImpl
    have key : (((expInProof_16 M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (expInProof_16 M σ ^ N) ^ j : subalgebraSubalgebraOpens g M) : subalgebraOpens g) =
          ((0 : subalgebraSubalgebraOpens g M) : subalgebraOpens g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (expInProof_16 M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (mvPolynomialMemIdeal_11 G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem expMemIdeal {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : SubalgebraOpensOpensCondition g M)
    {c : ℝ} (hc : 0 < c) (hred : MatrixSiegelCondition_53 g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → subalgebraOpens g) (hF : ∀ i, F i ∈ subalgebraSubalgebraOpens g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : opensInProof g), (F i).1 x = x.1 none ^ k * f (matrixInProof_68 x.1) i)
    (hf : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (hValuePos_31 : 0 < C₃)
    (hlowImpl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → C₃ * Real.exp (-K * hermiteInProof τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → 1 / 2 ≤ ‖expInProof M τ‖)
    {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M} (hσ : ArithmeticAbelianHeightsCondition_9 σ) :
    expInProof_16 M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : subalgebraSubalgebraOpens g M))).radical := by
  have : Nonempty (CharZeroDerivationRankGermData g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := normLeExp_47 g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M,
      ArithmeticAbelianHeightsCondition_9 σ → ‖expInProof_27 M τ σ‖ ≤ D * Real.exp (-c' * hermiteInProof τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, hkN, hNBound_5⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hkN
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × CharZeroDerivationRankGermData g M → subalgebraOpens g := fun p => F p.1 * expInProof_5 M p.2 ^ r
  have hG : ∀ p, G p ∈ subalgebraSubalgebraOpens g M := fun p =>
    (subalgebraSubalgebraOpens g M).mul_mem (hF p.1) ((subalgebraSubalgebraOpens g M).pow_mem (expMembership_3 M p.2) r)
  let subInProof_11 : Matrix (Fin g) (Fin g) ℂ → ι × CharZeroDerivationRankGermData g M → ℂ := fun τ p =>
    f τ p.1 * expInProof M τ p.2 ^ r
  have hGf : ∀ p (x : opensInProof g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * subInProof_11 (matrixInProof_68 x.1) p := by
    intro p x
    change subalgebraInProof_12.valueImpl x (F p.1 * expInProof_5 M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((expInProof_5 M p.2).1 x) ^ r = _
    rw [hFf, expEqMatrix, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ‖expInProof_27 M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖subInProof_11 τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := hred τ hτ
    obtain ⟨e, he⟩ := Γ.permIff h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.cNeZero τ hτ)
    have hNormEqFactor : ∀ a, ‖expInProof M τ a‖ = ‖Γ.factor τ‖ * ‖expInProof M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.expEqIntermediateField τ hτ a, norm_mul, norm_mul, norm_pow, normEqOne_16, one_pow, one_mul]
    have hNormEqCard := normIdentity_67 Γ.perm e.symm hNormEqFactor σ
    rw [Equiv.symm_symm] at hNormEqCard
    have hσ' : ArithmeticAbelianHeightsCondition_9 fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ hermiteInProof (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖expInProof_27 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * hermiteInProof (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * hermiteInProof (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * hermiteInProof (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * hermiteInProof (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * hermiteInProof (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right hNBound_5 ht]
    have h2' : C₃ * Real.exp (-K * hermiteInProof (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := hlowImpl _ hΓ
    have h3 : 1 ≤ (2 * ‖expInProof M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := normBoundInProof_58 (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := normBoundInProof_58 (expInProof M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖subInProof_11 τ (i, Γ.perm.symm a')‖ ≤ ‖subInProof_11 τ‖ := norm_le_pi_norm _ _
    have hgeqImpl : ‖subInProof_11 τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖expInProof M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * expInProof M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, hNormEqFactor, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * hermiteInProof (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ hValuePos_31]
      linarith
    rw [hNormEqCard, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖expInProof_27 M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * hermiteInProof (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖expInProof M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) hValuePos_31.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖expInProof M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖expInProof M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖subInProof_11 τ‖ := by
          rw [← hgeqImpl]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) hValuePos_31.le) (by positivity))
  refine Ideal.radical_mono ?_ (expMemIdeal_2 hB hN G hG subInProof_11 hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : subalgebraSubalgebraOpens g M) =
      ⟨F p.1, hF p.1⟩ * ⟨expInProof_5 M p.2, expMembership_3 M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem aIdentityLeRfl {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M)
    (hF : ∀ g' ≤ g, ArithmeticAbelianHeightsCondition_25 g' M) : ExpIdealCondition g M := by
  have hc := hL.matrixPosDef_2
  have hM := hL.aIdentity
  have h4 := hL.mDivisibility
  have hA := hL.factorialCondition
  have hLeRflIdentity_54 : MatrixSiegelCondition_53 g M c := hL.infInProof_2 le_rfl
  obtain ⟨K₁, -, hW⟩ := matrixPos_4 g hc
  obtain ⟨K₂, -, hD⟩ := matrixPos_13 g hc
  obtain ⟨K₃, -, hP⟩ := expLeNorm_3 g hc
  have hValueNonneg_31 : MatrixMultisetCondition g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast factorialBound_12 g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hMBound_9 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (CharZeroDerivationRankGermData g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → 1 / 2 ≤ ‖expInProof M τ‖ := fun τ hτ => by
    obtain ⟨l, hl1Impl, hl⟩ := sumIdentity_72 (g := g) hM 0
    have h := hValueNonneg_31 τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : cexpInProof τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [cexpInProof]
    have hw : prodInProof (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [prodInProof]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have hlev : ∀ a, prodCexp 0 M τ 0 a = expInProof M τ a := fun a => by
      rw [expInProof, tsumCongrMultisetEq]
    simp only [hlev] at h
    have hS : ‖∑ a, l a * expInProof M τ a‖ ≤ ‖expInProof M τ‖ :=
      calc ‖∑ a, l a * expInProof M τ a‖ ≤ ∑ a, ‖l a * expInProof M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖expInProof M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖expInProof M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖expInProof M τ‖ := mul_le_mul_of_nonneg_right hl1Impl (norm_nonneg _)
        _ = ‖expInProof M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * expInProof M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, hValuePos_31, hW3⟩ := hW M hM hA
  obtain ⟨C₄, hValueNonneg_45, hDBound_2⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact expMemIdeal hM h2 hB hc (hLeRflIdentity_54) (k := arithmeticAbelianHeights_2 g)
      (by unfold arithmeticAbelianHeights_2; positivity) (subalgebraOpens_3 M) (subalgebraOpensMembership M) (genFinsuppMembership M)
      (subalgebraOpensEqMatrix M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.exponentIdentity hτ, norm_mul, norm_mul, norm_pow, norm_pow, normEqOne_16, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      hValuePos_31 hW3 hθ hσ
  · exact expMemIdeal hM h2 hB hc (hLeRflIdentity_54) (k := g + 2) (by omega) (subalgebraOpens_4 M)
      (subalgebraOpensMembership_2 M) (matrixDet_5 M) (subalgebraOpensEqMatrixDet M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.matrixDetEqDet τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, normEqOne_16, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      hValueNonneg_45 hDBound_2 hθ hσ
  · obtain ⟨Γ, hΓ⟩ := hLeRflIdentity_54 τ hτ
    obtain ⟨e, he⟩ := Γ.permIff h2
    obtain ⟨C₅, hOneBound_52, ncardInProof_6⟩ := hP M hM hL.factorialCondition_2 h2
    choose σ' hCardEqBy_32 actInProof_37 using fun t : CharZeroDerivationRankGermData g 2 => ncardInProof_6 (Γ.act τ) hΓ (isLtTransLe hMBound_9 t)
    have hσ' : ArithmeticAbelianHeightsCondition_9 σ' := (iffExtIffFunextIff_2 σ').2 fun t =>
      ((iffExtIffFunextIff _ _).1 (hCardEqBy_32 t)).trans (tIdentity_23 hMBound_9 t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [expInProof_27, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.expEqIntermediateField τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.cNeZero τ hτ)) fun h0 => ?_
      · have h1 := normEqOne_16 M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := actInProof_37 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos hOneBound_52 (Real.exp_pos _)))

theorem existsRangeHg (hr : ArithmeticAbelianHeightsCondition_7) (hf : ArithmeticAbelianHeightsCondition_20) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ExpIdealCondition g M := by
  obtain ⟨c, M₀, hL⟩ := existsRangeMemRange hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM hMulEqOne_2 h4 => ?_⟩
  refine aIdentityLeRfl (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end Arithmetic.AbelianHeights
