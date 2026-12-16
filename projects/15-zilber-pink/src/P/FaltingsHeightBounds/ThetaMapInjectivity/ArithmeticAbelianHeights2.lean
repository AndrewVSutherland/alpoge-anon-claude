module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Module

section Functions

variable {ι X : Type} [Fintype ι]

omit [Fintype ι] in
private lemma aevalEqEval_34 (w : ι → X → ℂ) (G : MvPolynomial ι ℂ) (z : X) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma algebraicIndependentFinrank (w : ι → X → ℂ) {n : ℕ}
    (v : Fin n → MvPolynomial ι ℂ ⧸ RingHom.ker (aeval (R := ℂ) w))
    (hvImpl : AlgebraicIndependent ℂ v) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ k : ℕ, (k + 1) ^ n ≤
      finrank ℂ ((restrictTotalDegree ι ℂ (n * k * e)).map (aeval w).toLinearMap) := by
  classical
  choose P hP using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨Finset.univ.sup (fun i => (P i).totalDegree) + 1, le_add_self, fun k => ?_⟩
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  set V := (restrictTotalDegree ι ℂ (n * k * e)).map (aeval w).toLinearMap
  let χ := Ideal.kerLiftAlg (aeval w : MvPolynomial ι ℂ →ₐ[ℂ] X → ℂ)
  let Ψ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] X → ℂ := χ.toLinearMap ∘ₗ (aeval v).toLinearMap
  have hΨ : Function.Injective Ψ :=
    (Ideal.kerLiftAlg_injective _).comp (algebraicIndependent_iff_injective_aeval.mp hvImpl)
  let q : (Fin n → Fin (k + 1)) → MvPolynomial (Fin n) ℂ := fun α =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1
  have hq : LinearIndependent ℂ q := by
    refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
    intro α β h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have hAevalIdentity_58 : ∀ α, Ψ (q α) = aeval w (∏ i, P i ^ (α i : ℕ)) := by
    intro α
    simp [Ψ, q, χ, aeval_monomial, Finsupp.prod_fintype, map_prod, map_pow, ← hP,
      Ideal.kerLiftAlg_mk]
  have hdegImpl : ∀ α : Fin n → Fin (k + 1), ∀ i, (P i ^ (α i : ℕ)).totalDegree ≤ k * e := by
    intro α i
    calc (P i ^ (α i : ℕ)).totalDegree ≤ (α i : ℕ) * (P i).totalDegree := totalDegree_pow _ _
      _ ≤ k * e := Nat.mul_le_mul (Nat.lt_succ_iff.mp (α i).isLt)
          ((Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans
            (Nat.le_succ _))
  have hmem : ∀ α, Ψ (q α) ∈ V := by
    intro α
    rw [hAevalIdentity_58]
    refine ⟨∏ i, P i ^ (α i : ℕ), (mem_restrictTotalDegree _ _ _).mpr ?_, rfl⟩
    calc (∏ i, P i ^ (α i : ℕ)).totalDegree ≤ ∑ i, (P i ^ (α i : ℕ)).totalDegree :=
          totalDegree_finsetProd _ _
      _ ≤ ∑ _i : Fin n, k * e := Finset.sum_le_sum fun i _ => hdegImpl α i
      _ = n * k * e := by simp [Finset.sum_const, mul_assoc]
  have hli : LinearIndependent ℂ (fun α => (⟨Ψ (q α), hmem α⟩ : V)) :=
    LinearIndependent.of_comp V.subtype (hq.map' Ψ (LinearMap.ker_eq_bot.mpr hΨ))
  simpa [Fintype.card_fun] using hli.fintype_card_le_finrank

private lemma finiteDimensionalLeFinrank_12 {V : Type} [AddCommGroup V] [Module ℂ V] (s : Finset ℕ)
    (S : ℕ → Submodule ℂ V) (hS : ∀ d, FiniteDimensional ℂ (S d)) :
    FiniteDimensional ℂ ↥(s.sup S) ∧ finrank ℂ ↥(s.sup S) ≤ ∑ d ∈ s, finrank ℂ (S d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hfd, hle⟩ := ih
    have := hfd
    have := hS a
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)⟩

omit [Fintype ι] in
private lemma restrictTotalDegreeLeRange (w : ι → X → ℂ) (D : ℕ) :
    (restrictTotalDegree ι ℂ D).map (aeval w).toLinearMap ≤
      (Finset.range (D + 1)).sup fun d =>
        (homogeneousSubmodule ι ℂ d).map (aeval w).toLinearMap := by
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
  have hsum : ∑ d ∈ Finset.range (D + 1), homogeneousComponent d p = p := by
    conv_rhs => rw [← sum_homogeneousComponent p]
    symm
    apply Finset.sum_subset
    · intro d hd
      simp only [Finset.mem_range] at hd ⊢
      omega
    · intro d _ hnd
      simp only [Finset.mem_range, not_lt] at hnd
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← hsum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  exact Finset.le_sup (f := fun d => (homogeneousSubmodule ι ℂ d).map (aeval w).toLinearMap) hd
    ⟨_, (mem_homogeneousSubmodule _ _).mpr (homogeneousComponent_isHomogeneous d p), rfl⟩

private lemma finiteDimensionalHomogeneous (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule ι ℂ d) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

end Functions

section Theta

variable {g M : ℕ}

private def inlInProof_22 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) : CharZeroDerivationRankGermData g M → (Fin g → ℂ) → ℂ :=
  fun c z => ε c * expInProof_2 M τ z (σ c)

private lemma ringHomIdentity_11 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) :
    idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε = RingHom.ker (aeval (inlInProof_22 τ σ ε)) :=
  rfl

private lemma evalIdentity_401 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (x : CharZeroDerivationRankGermData g M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :
    eval x (aeval (fun c => C (ε c) * X (σ c)) G) = eval (fun c => ε c * x (σ c)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all

private lemma finiteDimensionalLePow_4 (hF : MatrixSiegelCondition_25) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (hM : 0 < M)
    (hτ : SiegelImpl τ) (d : ℕ) :
    FiniteDimensional ℂ
        ((homogeneousSubmodule _ ℂ d).map (aeval (inlInProof_22 τ σ ε)).toLinearMap) ∧
      finrank ℂ ((homogeneousSubmodule _ ℂ d).map (aeval (inlInProof_22 τ σ ε)).toLinearMap) ≤
        (d * M ^ 2) ^ g + 1 := by
  have := finiteDimensionalHomogeneous (ι := CharZeroDerivationRankGermData g M) d
  refine ⟨inferInstance, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hle : (homogeneousSubmodule _ ℂ 0).map (aeval (inlInProof_22 τ σ ε)).toLinearMap ≤
        Submodule.span ℂ {(1 : (Fin g → ℂ) → ℂ)} := by
      rintro _ ⟨G, hG, rfl⟩
      have hG0Impl : G.totalDegree = 0 :=
        Nat.le_zero.mp ((mem_homogeneousSubmodule _ _).mp hG).totalDegree_le
      rw [totalDegree_eq_zero_iff_eq_C.mp hG0Impl]
      refine Submodule.mem_span_singleton.mpr ⟨G.coeff 0, ?_⟩
      simp [Algebra.smul_def]
    calc _ ≤ finrank ℂ (Submodule.span ℂ {(1 : (Fin g → ℂ) → ℂ)}) := Submodule.finrank_mono hle
      _ ≤ 1 := (finrank_span_le_card ({1} : Set ((Fin g → ℂ) → ℂ))).trans (by simp)
      _ ≤ _ := le_add_self
  · set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ, G.IsHomogeneous d ∧
        f = fun z => eval (expInProof_9 M τ z) G}
    have hle : (homogeneousSubmodule _ ℂ d).map (aeval (inlInProof_22 τ σ ε)).toLinearMap ≤ T := by
      rintro _ ⟨G, hG, rfl⟩
      refine Submodule.subset_span ⟨aeval (fun c => C (ε c) * X (σ c)) G, ?_, ?_⟩
      · simpa using ((mem_homogeneousSubmodule _ _).mp hG).aeval
          (fun c => C (ε c) * X (σ c)) (n := 1) fun c => isHomogeneous_C_mul_X _ _
      · funext z
        show aeval (inlInProof_22 τ σ ε) G z = _
        rw [aevalEqEval_34, evalIdentity_401]
        rfl
    have hT : T ≤ (homogeneousSubmodule _ ℂ d).map
        (aeval fun c (z : Fin g → ℂ) => expInProof_2 M τ z c).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro f ⟨G, hG, rfl⟩
      exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
        funext fun z => by
          show aeval (fun c (z : Fin g → ℂ) => expInProof_2 M τ z c) G z = _
          rw [aevalEqEval_34]
          rfl⟩
    have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le hT
    calc _ ≤ finrank ℂ T := Submodule.finrank_mono hle
      _ ≤ (d * M ^ 2) ^ g := hF g M d τ hM hd hτ
      _ ≤ _ := Nat.le_succ _

private lemma expStrictBound_2 (g M e : ℕ) (hM : 1 ≤ M) (he : 1 ≤ e) :
    ((g + 2) * (4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g) * e + 1) *
        ((((g + 2) * (4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g) * e) * M ^ 2) ^ g + 1) <
      (4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g + 1) ^ (g + 2) := by
  set k := 4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g with hk
  set D := (g + 2) * k * e with hD
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have hk1Impl : 1 ≤ k := by
    have h1 : 1 ≤ ((g + 2) * e) ^ (g + 1) := Nat.one_le_pow _ _ (by nlinarith)
    have h2 : 1 ≤ (M ^ 2) ^ g := Nat.one_le_pow _ _ hM2
    nlinarith
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (g + 2) * k := by nlinarith
    nlinarith
  have hP : 1 ≤ (D * M ^ 2) ^ g := Nat.one_le_pow _ _ (by nlinarith)
  have hValueEqZero_19 : D = ((g + 2) * e) * k := by rw [hD]; ring
  clear_value D k
  calc (D + 1) * ((D * M ^ 2) ^ g + 1) ≤ (2 * D) * (2 * (D * M ^ 2) ^ g) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g * k ^ (g + 1) := by
      rw [hValueEqZero_19]
      generalize (g + 2) * e = a
      generalize M ^ 2 = m
      rw [mul_pow, mul_pow]
      ring
    _ = k ^ (g + 2) := by rw [← hk]; ring
    _ < (k + 1) ^ (g + 2) := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by omega)

private lemma algebraicIndependentGtElim_2 (hF : MatrixSiegelCondition_25) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (hM : 0 < M)
    (hτ : SiegelImpl τ)
    (v : Fin (g + 2) →
      MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε) :
    ¬ AlgebraicIndependent ℂ v := by
  intro hvImpl
  have h := ringHomIdentity_11 τ σ ε
  have hv' : AlgebraicIndependent ℂ ((Ideal.quotientEquivAlgOfEq ℂ h).toAlgHom ∘ v) :=
    hvImpl.map' (f := (Ideal.quotientEquivAlgOfEq ℂ h).toAlgHom)
      (Ideal.quotientEquivAlgOfEq ℂ h).injective
  obtain ⟨e, he, hk⟩ := algebraicIndependentFinrank (inlInProof_22 τ σ ε) _ hv'
  set k := 4 * ((g + 2) * e) ^ (g + 1) * (M ^ 2) ^ g
  set D := (g + 2) * k * e
  have hS := fun d => (finiteDimensionalLePow_4 hF τ σ ε hM hτ d).1
  obtain ⟨hfd, hsup⟩ := finiteDimensionalLeFinrank_12 (Finset.range (D + 1))
    (fun d => (homogeneousSubmodule _ ℂ d).map (aeval (inlInProof_22 τ σ ε)).toLinearMap) hS
  have := hfd
  have hsum : ∑ d ∈ Finset.range (D + 1),
      finrank ℂ ((homogeneousSubmodule _ ℂ d).map (aeval (inlInProof_22 τ σ ε)).toLinearMap) ≤
        (D + 1) * ((D * M ^ 2) ^ g + 1) := by
    calc _ ≤ ∑ _d ∈ Finset.range (D + 1), ((D * M ^ 2) ^ g + 1) :=
          Finset.sum_le_sum fun d hd => (finiteDimensionalLePow_4 hF τ σ ε hM hτ d).2.trans
            (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))) _) _)
      _ = _ := by simp
  have := (hk k).trans ((Submodule.finrank_mono
    (restrictTotalDegreeLeRange (inlInProof_22 τ σ ε) D)).trans (hsup.trans hsum))
  exact absurd this (not_le.mpr (expStrictBound_2 g M e hM he))

end Theta

private lemma rEqZero_10 {ι : Type} [Fintype ι] (R : MvPolynomial ι ℂ)
    (x₀ : ι → ℂ) (h : ∀ᶠ x in nhds x₀, eval x R = 0) : R = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  have hinf : ∀ i, (Metric.ball (x₀ i) r).Infinite := fun i =>
    infinite_of_mem_nhds (x₀ i) (Metric.ball_mem_nhds _ hr)
  choose S hS hcard using fun i => (hinf i).exists_subset_card_eq (R.degreeOf i + 1)
  refine eq_zero_of_eval_zero_at_prod_finset R S (fun i => by rw [hcard i]; omega)
    fun x hx => ?_
  apply hball
  rw [ball_pi _ hr]
  exact Set.mem_univ_pi.mpr fun i => hS i (hx i)


private def linearEquivToContinuousLinearEquiv (g : ℕ) : (ℂ × (Fin g → ℂ)) ≃L[ℂ] (Option (Fin g) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun sh o => o.elim sh.1 sh.2
      invFun := fun x => (x none, fun k => x (some k))
      map_add' := fun a b => by funext o; cases o <;> rfl
      map_smul' := fun c a => by funext o; cases o <;> rfl
      left_inv := fun a => rfl
      right_inv := fun x => by funext o; cases o <;> rfl }

private lemma rangeNhds {g : ℕ} (Φ : (Fin g → ℂ) → Option (Fin g) → ℂ)
    (Φ' : (Fin g → ℂ) →L[ℂ] (Option (Fin g) → ℂ)) (hΦ : HasStrictFDerivAt Φ Φ' 0)
    (h0 : Φ 0 = Pi.single none 1) (h1 : ∀ k, Φ' (Pi.single k 1) = Pi.single (some k) 1) :
    Set.range (fun tendstoGtAtTop_2 : ℂ × (Fin g → ℂ) => tendstoGtAtTop_2.1 • Φ tendstoGtAtTop_2.2) ∈
      nhds (Pi.single none 1 : Option (Fin g) → ℂ) := by
  have hsnd : HasStrictFDerivAt (fun tendstoGtAtTop_2 : ℂ × (Fin g → ℂ) => Φ tendstoGtAtTop_2.2)
      (Φ'.comp (ContinuousLinearMap.snd ℂ ℂ (Fin g → ℂ))) ((1 : ℂ), (0 : Fin g → ℂ)) :=
    hΦ.comp ((1 : ℂ), (0 : Fin g → ℂ)) hasStrictFDerivAt_snd
  have hΨ := (hasStrictFDerivAt_fst (p := ((1 : ℂ), (0 : Fin g → ℂ)))).smul hsnd
  have hD : ((1 : ℂ) • Φ'.comp (ContinuousLinearMap.snd ℂ ℂ (Fin g → ℂ)) +
      (ContinuousLinearMap.fst ℂ ℂ (Fin g → ℂ)).smulRight (Φ 0)) =
      (linearEquivToContinuousLinearEquiv g : (ℂ × (Fin g → ℂ)) →L[ℂ] (Option (Fin g) → ℂ)) := by
    apply ContinuousLinearMap.coe_injective
    refine LinearMap.prod_ext ?_ ?_
    · refine LinearMap.ext_ring ?_
      funext o
      cases o <;> simp [h0, linearEquivToContinuousLinearEquiv]
    · refine LinearMap.pi_ext fun k x => ?_
      have hk : (Pi.single k x : Fin g → ℂ) = x • Pi.single k 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      funext o
      cases o with
      | none => simp [linearEquivToContinuousLinearEquiv, hk, h1]
      | some j =>
        by_cases hj : j = k
        · subst hj; simp [linearEquivToContinuousLinearEquiv, hk, h1]
        · simp [linearEquivToContinuousLinearEquiv, hk, h1, hj]
  have hmapImpl : Filter.map (fun tendstoGtAtTop_2 : ℂ × (Fin g → ℂ) => tendstoGtAtTop_2.1 • Φ tendstoGtAtTop_2.2)
      (nhds ((1 : ℂ), (0 : Fin g → ℂ))) =
      nhds ((fun tendstoGtAtTop_2 : ℂ × (Fin g → ℂ) => tendstoGtAtTop_2.1 • Φ tendstoGtAtTop_2.2) ((1 : ℂ), (0 : Fin g → ℂ))) :=
    (hΨ.congr_fderiv hD).map_nhds_eq_of_equiv
  have hvalImpl : (fun tendstoGtAtTop_2 : ℂ × (Fin g → ℂ) => tendstoGtAtTop_2.1 • Φ tendstoGtAtTop_2.2) ((1 : ℂ), (0 : Fin g → ℂ)) =
      Pi.single none 1 := by simp [h0]
  rw [← hvalImpl]
  rw [← hmapImpl]
  exact Filter.range_mem_map


private lemma polynomialEqEval_26 {κ : Type} (x : κ → ℂ) (R : MvPolynomial κ ℂ) (t : ℂ) :
    Polynomial.eval t (aeval (fun s => Polynomial.C (x s) * Polynomial.X) R) = eval (t • x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_C, Polynomial.eval_X,
      eval_X, Pi.smul_apply, smul_eq_mul]
    ring

private def expInProof_147 {g : ℕ} (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (j₀ : Fin g) (m : ℕ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I * (((M : ℂ) * m) ^ 2 * τ j₀ j₀)) -
    2 * Real.pi * Complex.I * ((M : ℂ) * m * z j₀))

private lemma singleEqExp (hQ : MatrixIsSymmCondition) {g M : ℕ} (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (j₀ : Fin g) (m : ℕ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ (z + toAffinePoint_3 τ (Pi.single j₀ ((M : ℤ) * m)) 0) c =
      expInProof_147 M τ j₀ m z * expInProof_2 M τ z c := by
  have h := hQ g M τ z (Pi.single j₀ ((M : ℤ) * m)) 0 c hτ
  have hP : (fun j => (((Pi.single j₀ ((M : ℤ) * m) : Fin g → ℤ) j : ℤ) : ℂ)) =
      Pi.single j₀ ((M : ℂ) * m) := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  rw [h, hP]
  congr 1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hexpImpl := Complex.exp_int_mul_two_pi_mul_I (-((m : ℤ) * ((c.2 j₀ : ℕ) : ℤ)))
  rw [expInProof_147, ← mul_one (Complex.exp (_ - _)), ← hexpImpl, ← Complex.exp_add]
  congr 1
  simp [single_dotProduct, Matrix.mulVec_single]
  field_simp
  ring

private lemma expIdentity_276 {g : ℕ} (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (j₀ : Fin g)
    (m : ℕ) (z : Fin g → ℂ) :
    ‖expInProof_147 M τ j₀ m z‖ = Real.exp (Real.pi * ((M : ℝ) * m) ^ 2 * (τ j₀ j₀).im +
      2 * Real.pi * ((M : ℝ) * m) * (z j₀).im) := by
  rw [expInProof_147, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  ring

private lemma rangeGtExp {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : SiegelImpl τ) (j₀ : Fin g) (z : Fin g → ℂ) :
    (Set.range fun m : ℕ => expInProof_147 M τ j₀ m z).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image (fun w : ℂ => ‖w‖)).bddAbove
  have ha : 0 < (τ j₀ j₀).im := by
    have := hτ.2.diag_pos (i := j₀)
    simpa [Matrix.map_apply] using this
  set a := Real.pi * (τ j₀ j₀).im with mvPowerSeriesSlice
  have ha0 : 0 < a := mul_pos Real.pi_pos ha
  set b := 2 * Real.pi * (z j₀).im
  obtain ⟨m, hm⟩ := exists_nat_gt ((|b| + |B| + 1) / a)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < (|b| + |B| + 1) / a := by positivity
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at this)
  have hs : (m : ℝ) ≤ (M : ℝ) * m := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  set s := (M : ℝ) * m
  have hle : ‖expInProof_147 M τ j₀ m z‖ ≤ B := hB ⟨_, ⟨m, rfl⟩, rfl⟩
  rw [expIdentity_276] at hle
  have hsmImpl : |b| + |B| + 1 < a * s := by
    have := (div_lt_iff₀ ha0).mp hm
    nlinarith
  have hkeyImpl : |B| + 1 ≤ Real.pi * s ^ 2 * (τ j₀ j₀).im + 2 * Real.pi * s * (z j₀).im := by
    have hb : -|b| * s ≤ b * s := by
      have := neg_abs_le b
      nlinarith
    have h1 : (|B| + 1) * 1 ≤ (|B| + 1) * s := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have : Real.pi * s ^ 2 * (τ j₀ j₀).im = a * s * s := by rw [mvPowerSeriesSlice]; ring
    nlinarith
  have := Real.add_one_le_exp (Real.pi * s ^ 2 * (τ j₀ j₀).im + 2 * Real.pi * s * (z j₀).im)
  have := le_abs_self B
  linarith

private lemma mvPolynomialEqZero_6 (hQ : MatrixIsSymmCondition) {g M : ℕ} (hg : 1 ≤ g) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) {κ : Type} [Fintype κ]
    (L : (CharZeroDerivationRankGermData g M → ℂ) →ₗ[ℂ] (κ → ℂ)) (R : MvPolynomial κ ℂ)
    (hR : ∀ z, eval (L (fun c => ε c * expInProof_2 M τ z (σ c))) R = 0) (z : Fin g → ℂ)
    (t : ℂ) : eval (t • L (fun c => ε c * expInProof_2 M τ z (σ c))) R = 0 := by
  set j₀ : Fin g := ⟨0, hg⟩
  set x := L (fun c => ε c * expInProof_2 M τ z (σ c))
  set P := aeval (fun s => Polynomial.C (x s) * Polynomial.X) R
  have oneLeExpExp : ∀ m : ℕ, P.IsRoot (expInProof_147 M τ j₀ m z) := by
    intro m
    rw [Polynomial.IsRoot, polynomialEqEval_26]
    have hvImpl : (fun c => ε c * expInProof_2 M τ
        (z + toAffinePoint_3 τ (Pi.single j₀ ((M : ℤ) * m)) 0) (σ c)) =
        expInProof_147 M τ j₀ m z • fun c => ε c * expInProof_2 M τ z (σ c) := by
      funext c
      rw [singleEqExp hQ hM τ hτ.1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have := hR (z + toAffinePoint_3 τ (Pi.single j₀ ((M : ℤ) * m)) 0)
    rwa [hvImpl, map_smul] at this
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (rangeGtExp hM τ hτ j₀ z).mono (by rintro _ ⟨m, rfl⟩; exact oneLeExpExp m)
  rw [← polynomialEqEval_26]
  change Polynomial.eval t P = 0
  rw [hP, Polynomial.eval_zero]


section NumberFieldAddSubmonoidCondition

variable {g M : ℕ}

private def linearMapProj_7 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) :
    (CharZeroDerivationRankGermData g M → ℂ) →ₗ[ℂ] (CharZeroDerivationRankGermData g M → ℂ) :=
  LinearMap.pi fun c => ε c • LinearMap.proj (σ c)

private lemma injectiveInProof_165 (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (hε : ∀ c, ε c ≠ 0) : Function.Injective (linearMapProj_7 σ ε) := by
  intro x y h
  funext c
  have := congrFun h (σ.symm c)
  simp only [linearMapProj_7, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Equiv.apply_symm_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (hε _) this

private lemma linearIndependentGtElim (hA : MatrixSiegelCondition) (hI : MatrixSiegelCondition_7)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (hM : 2 ≤ M) (hM2 : 2 ∣ M) (hτ : SiegelImpl τ) (hε : ∀ c, ε c ≠ 0) :
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (fun c => ε c * expInProof_2 M τ 0 (σ c)) fun j c =>
        fderiv ℂ (fun w => ε c * expInProof_2 M τ w (σ c)) 0 (Pi.single j 1) := by
  have h := (hI g M τ 0 (by omega) hM2 hτ).map' (linearMapProj_7 σ ε)
    (LinearMap.ker_eq_bot.mpr (injectiveInProof_165 σ ε hε))
  convert h using 1
  funext s
  cases s with
  | none => rfl
  | some j =>
    funext c
    have hd : DifferentiableAt ℂ (fun w => expInProof_2 M τ w (σ c)) 0 :=
      (hA g M τ hτ (σ c) 0 (Set.mem_univ _)).differentiableAt
    simp [linearMapProj_7, fderiv_const_mul hd]

private lemma aevalEqSum_15 {κ : Type} [Fintype κ] (w : κ → (Fin g → ℂ) → ℂ) (a : κ → ℂ)
    (z : Fin g → ℂ) : aeval w (∑ c, C (a c) * X c) z = ∑ c, a c * w c z := by
  simp [aevalEqEval_34]

private lemma existsMvPolynomialRingHom (hA : MatrixSiegelCondition) (hQ : MatrixIsSymmCondition)
    (hI : MatrixSiegelCondition_7) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ) (hg : 1 ≤ g)
    (hM : 2 ≤ M) (hM2 : 2 ∣ M) (hτ : SiegelImpl τ) (hε : ∀ c, ε c ≠ 0) :
    ∃ v : Fin (g + 1) →
        MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε,
      AlgebraicIndependent ℂ v := by
  classical
  set evalEqZero_3 : Option (Fin g) → CharZeroDerivationRankGermData g M → ℂ := fun s =>
    s.elim (fun c => ε c * expInProof_2 M τ 0 (σ c)) fun j c =>
      fderiv ℂ (fun w => ε c * expInProof_2 M τ w (σ c)) 0 (Pi.single j 1) with hfam
  have hli := linearIndependentGtElim hA hI τ σ ε hM hM2 hτ hε
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ evalEqZero_3)
    (LinearMap.ker_eq_bot.mpr hli.fintypeLinearCombination_injective)
  have hSingleIdentity_16 : ∀ s, L (evalEqZero_3 s) = Pi.single s 1 := by
    intro s
    have := congrArg (fun f => f (Pi.single s (1 : ℂ))) hL
    simpa using this
  set v : (Fin g → ℂ) → CharZeroDerivationRankGermData g M → ℂ := fun z c => ε c * expInProof_2 M τ z (σ c)
    with hvImpl
  have hvc : ∀ c, AnalyticAt ℂ (fun z => ε c * expInProof_2 M τ z (σ c)) 0 := fun c =>
    analyticAt_const.mul (hA g M τ hτ (σ c) 0 (Set.mem_univ _))
  have hValuationPolynomial : HasStrictFDerivAt v
      (ContinuousLinearMap.pi fun c => fderiv ℂ (fun z => ε c * expInProof_2 M τ z (σ c)) 0) 0 :=
    hasStrictFDerivAt_pi.mpr fun c => (hvc c).hasStrictFDerivAt
  set IsOpenIsConnectedCondition : (CharZeroDerivationRankGermData g M → ℂ) →L[ℂ] (Option (Fin g) → ℂ) := LinearMap.toContinuousLinearMap L
  have hΦ := IsOpenIsConnectedCondition.hasStrictFDerivAt.comp (0 : Fin g → ℂ) hValuationPolynomial
  have hnhds := rangeNhds (fun z => L (v z)) _ hΦ (hSingleIdentity_16 none) fun k => by
    have := hSingleIdentity_16 (some k)
    simp only [hfam, Option.elim] at this
    simpa [IsOpenIsConnectedCondition] using this
  set P : Option (Fin g) → MvPolynomial (CharZeroDerivationRankGermData g M) ℂ := fun s =>
    ∑ c, C (L (fun j => if c = j then 1 else 0) s) * X c
  set y : Option (Fin g) →
      MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε :=
    fun s => Ideal.Quotient.mk _ (P s)
  have h := ringHomIdentity_11 τ σ ε
  set χ := (Ideal.kerLiftAlg (aeval (R := ℂ) (inlInProof_22 τ σ ε))).comp
    (Ideal.quotientEquivAlgOfEq ℂ h).toAlgHom
  have hEqInProof_49 : ∀ s, χ (y s) = fun z => L (v z) s := by
    intro s
    funext z
    simp only [χ, y, AlgHom.comp_apply]
    rw [LinearMap.pi_apply_eq_sum_univ L (v z)]
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk, Ideal.kerLiftAlg_mk]
    rw [aevalEqSum_15]
    exact Finset.sum_congr rfl fun _ _ => by simp only [inlInProof_22]; ring
  have hy : AlgebraicIndependent ℂ y := by
    refine algebraicIndependent_iff.mpr fun R hR => ?_
    have hR' : ∀ z, eval (L (v z)) R = 0 := by
      intro z
      have := congrArg (fun f => f z) (congrArg χ hR)
      simp only [map_zero, Pi.zero_apply] at this
      rw [← this, ← AlgHom.comp_apply, comp_aeval, aevalEqEval_34]
      congr 2
      funext s
      simp [hEqInProof_49]
    have hallImpl : ∀ t z, eval (t • L (v z)) R = 0 := fun t z =>
      mvPolynomialEqZero_6 hQ hg (by omega) τ hτ σ ε L R hR' z t
    refine rEqZero_10 R _ (Filter.mem_of_superset hnhds ?_)
    rintro _ ⟨⟨t, z⟩, rfl⟩
    exact hallImpl t z
  exact ⟨y ∘ finSuccEquiv g, (algebraicIndependent_equiv (finSuccEquiv g)).mpr hy⟩

end NumberFieldAddSubmonoidCondition

theorem arithmeticAbelianHeights_36 : ArithmeticAbelianHeightsCondition_204 := by
  intro hA hQ hI hF g M τ σ ε hg hM hM2 hτ hε
  exact ⟨existsMvPolynomialRingHom hA hQ hI τ σ ε hg hM hM2 hτ hε,
    fun v => algebraicIndependentGtElim_2 hF τ σ ε (by omega) hτ v⟩



end Arithmetic.AbelianHeights
