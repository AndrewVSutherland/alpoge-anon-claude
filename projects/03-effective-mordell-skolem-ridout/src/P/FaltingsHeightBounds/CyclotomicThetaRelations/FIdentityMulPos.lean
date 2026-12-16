module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem evalIdentity_151 {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem mvPolynomialIff_5 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔ ∀ z, eval₂ i (fun c => expInProof_2 M τ z c) P = 0 := by
  unfold idealMvPolynomial_3
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [evalIdentity_151] at hz
    exact hz
  · intro h
    funext z
    rw [evalIdentity_151]
    exact h z

private theorem valueNeZero_299 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hρ : RingHomKerCondition L i τ M F ρ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => expInProof_2 M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, mvPolynomialIff_5] at hmem
  exact hz (hmem z)

private theorem evalIdentity_273 {L : Type} [Field L] (i : L →+* ℂ)
    (y : CharZeroDerivationRankGermData g M → L) (v : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L) :
    eval₂ i v (mvPolynomialInProof_322 y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold mvPolynomialInProof_322
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem evalIdentity_149 {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem isHomogeneousInProof_45 {L : Type} [Field L] (y : CharZeroDerivationRankGermData g M → L)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (elimInProof_49 g M) e) :
    (mvPolynomialInProof_322 y P).IsHomogeneous e := by
  classical
  unfold mvPolynomialInProof_322
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have hprodImpl : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (CharZeroDerivationRankGermData g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, elimInProof_49 g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [elimInProof_49] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [elimInProof_49] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, elimInProof_49 g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at hprodImpl
  simpa [algebraMap_eq] using hprodImpl.C_mul (P.coeff m)

private theorem existsBaseChangeToAffine {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem isWeightedHomogeneous_5 {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem valueNeZero_253 {T : Finset (CharZeroDerivationRankGermData g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : BijOnCondition M T)
    (h : eval (expInProof_4 M τ) (mvPolynomialInProof_24 T) ≠ 0) : ∃ c, expInProof M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [mvPolynomialInProof_24, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem fIdentityMulPos : RangeConditionCondition_5 := by
  intro hEx hPointSubmoduleBound hMod existsMemOfMeasureNeZeroOfAe hTB hdescInProof_6 hNZ sqrtInProof_24 hcyc fIdentity dependsOnInProof_16 hCLeHi _ g
  obtain ⟨M₁, hM₁, hZeroLtTwo_2⟩ := hEx g
  obtain ⟨M₂, hM₂, hZeroLtTwo_3⟩ := hdescInProof_6 g
  obtain ⟨M₃, hComputable, hZeroLtTwo_4⟩ := dependsOnInProof_16 g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hComputable) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := hZeroLtTwo_4 M hM h3 τ hτ 0
  obtain ⟨T, hT, hTne⟩ := hCLeHi g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := valueNeZero_253 τ hT hTne
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, hidImpl, z₁, hunitInProof_5, hCommuteIdentity⟩ := hZeroLtTwo_2 M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (elimInProof_14 M τ z₁) A *
      expInProof M τ b ^ 2 * expInProof_2 M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← hidImpl τ hτ z₁]
    exact mul_ne_zero hunitInProof_5 hCommuteIdentity
  have mvPolynomialCastRingHom_6 : eval (elimInProof_14 M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : expInProof_2 M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨SubmoduleCompletionIterateCondition, rfl⟩ := existsBaseChangeToAffine i A fun m => sqrtInProof_24 M L i ζ' hζ' _ (hAK m)
  obtain ⟨CharZeroGeneralTypeCondition, rfl⟩ := existsBaseChangeToAffine i B fun m => sqrtInProof_24 M L i ζ' hζ' _ (hBK m)
  have hCoeffMemL : IsWeightedHomogeneousElimCondition SubmoduleCompletionIterateCondition d e :=
    ⟨isWeightedHomogeneous_5 i hA.1, isWeightedHomogeneous_5 i hA.2⟩
  have hAlgebraMapIdentity_8 : IsWeightedHomogeneousElimCondition CharZeroGeneralTypeCondition d e :=
    ⟨isWeightedHomogeneous_5 i hB.1, isWeightedHomogeneous_5 i hB.2⟩
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) L),
      P.IsWeightedHomogeneous (elimInProof_45 g M) d →
      eval (elimInProof_14 M τ z) (P.map i) =
        infinitePlaceInProof ^ d * eval₂ i (fun c => expInProof_2 M τ z c) (mvPolynomialInProof_322 y P) := by
    intro z P hP
    rw [eval_map, evalIdentity_273, ← evalIdentity_149 i infinitePlaceInProof _ _ P d hP]
    unfold elimInProof_14
    rw [hInfinitePlaceNonneg]
  have hMem_27 : ρ (mvPolynomialInProof_322 y SubmoduleCompletionIterateCondition) ≠ 0 := by
    refine valueNeZero_299 hρ _ z₁ fun h => mvPolynomialCastRingHom_6 ?_
    rw [hsub z₁ SubmoduleCompletionIterateCondition hCoeffMemL.1, h, mul_zero]
  have hBBound_9 : ρ (mvPolynomialInProof_322 y CharZeroGeneralTypeCondition) ≠ 0 := by
    refine valueNeZero_299 hρ _ z₁ fun h => hunitInProof_5 ?_
    rw [hsub z₁ CharZeroGeneralTypeCondition hAlgebraMapIdentity_8.1, h, mul_zero]
  have hZeroLtTwo : ρ (X (I none)) ≠ 0 :=
    valueNeZero_299 hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := hNZ g M τ hM hτ (arithmeticAbelianHeights_5 hM)
  have kInProof : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 :=
    valueNeZero_299 hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [hInfinitePlaceNonneg]
    simp [h]
  have hgen := hZeroLtTwo_3 M hM h2 τ hτ L i y ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ hζ
  obtain ⟨x, hx, hxTImpl⟩ := hTB g M hM τ hτ L i F ρ hρ kInProof hgen I ⟨z₁, hCommuteIdentity⟩
  obtain ⟨m₀, hmcImpl, hmf⟩ := hMod g M hM L y F ρ b (mvPolynomialInProof_322 y SubmoduleCompletionIterateCondition)
    (mvPolynomialInProof_322 y CharZeroGeneralTypeCondition) e x (isHomogeneousInProof_45 y SubmoduleCompletionIterateCondition e hCoeffMemL.2)
    (isHomogeneousInProof_45 y CharZeroGeneralTypeCondition e hAlgebraMapIdentity_8.2) hMem_27 hBBound_9 hyb kInProof hxTImpl
  refine ⟨m₀, fun s k hk mulIdentity_8 σ hσ τ' κ hτ' hkerImpl mvPolynomialInProof_1019 => ?_⟩
  obtain ⟨φ, hφ⟩ := fIdentity L i s
  have hasCompactSupportInProof_6 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have hCardEqMulLeMul : φ (expInProof_17 M 1) = expInProof_17 M k := by
    rw [← hζ', hφ, mulIdentity_8 ζ' hζ']
  have htwImpl := hPointSubmoduleBound g M hM φ k hk hCardEqMulLeMul σ hσ I b (SubmoduleCompletionIterateCondition.map i) (CharZeroGeneralTypeCondition.map i) hAK hBK hidImpl τ' hτ'
  simp only [map_map, hasCompactSupportInProof_6] at htwImpl
  have hε : ∀ c : CharZeroDerivationRankGermData g M, expInProof_14 M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', hOrderAtLeastLocusEqNonemptyIffNe⟩ := hCLeHi g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := valueNeZero_253 τ' hT' hOrderAtLeastLocusEqNonemptyIffNe
    intro h
    have hc := congrFun mvPolynomialInProof_1019 (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact existsMemOfMeasureNeZeroOfAe g M hM L y F ρ m₀ I b SubmoduleCompletionIterateCondition CharZeroGeneralTypeCondition d e s τ' σ (expInProof_14 M k) κ hCoeffMemL hAlgebraMapIdentity_8 hyb hκ hMem_27 hZeroLtTwo
    (fun j => by rw [hmcImpl j]; exact hx j) hmf hτ' hε hkerImpl mvPolynomialInProof_1019 htwImpl

end Arithmetic.AbelianHeights
