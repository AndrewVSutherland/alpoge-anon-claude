import P.MixedShimuraVarieties.JacobiForms.Hat

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.divisorsImage
open Matrix Complex SiegelModularVarieties MvPolynomial OptimalSubvarieties.JacobiForms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem addApplyMulAdd {Γ : Subgroup (submoduleAddSubmonoid g)} {f f' : Pt g → (Fin g → ℂ) → ℂ} (h : SubgroupDifferentiableOnMatrixFrom Γ k m f) (h' : SubgroupDifferentiableOnMatrixFrom Γ k m f') :
    SubgroupDifferentiableOnMatrixFrom Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.normLeN τ b, h'.normLeN τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem sumMembership_86 {Γ : Subgroup (submoduleAddSubmonoid g)} {ι : Type} (s : Finset ι) {f : ι → Pt g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, SubgroupDifferentiableOnMatrixFrom Γ k m (f i)) : SubgroupDifferentiableOnMatrixFrom Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => addApplyMulAdd)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem singleEqMul_11 (μ : subalgebraInProof_3 (n + 1) ℚ) (t : ℂ) : charPIsLocalRing μ (t • single 0 0 1) = eeImpl (μ 0 0 * t) := by
  rw [charPIsLocalRing, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem valueEqZero_15 : logLeNatAbs (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [logLeNatAbs, diagonal_apply]

theorem distBoundIdentity_29 (p : aevalIdentityFromCols g n) : mvPolynomialPolynomial_3 p = mvPolynomialPolynomial_3 (p.1, p.2.1, 1) + distBound_6 g (logLeNatAbs p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [mvPolynomialPolynomial_3, distBound_6, valueEqZero_15, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem singleEqProd (μ : subalgebraInProof_3 (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : charPIsLocalRing μ (logLeNatAbs y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [charPIsLocalRing, logLeNatAbs, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, eeImpl, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem arithmeticActionIdentity_181 (H : LstSubgroupCondition) {γ : submoduleAddSubmonoid (g + (n + 1))} {γ₀ : submoduleAddSubmonoid g} {l : idealMvPowerSeries_2 g → ℤ} {κ} (d : ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n l) κ) {τ : Pt g}
    (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) {s : Pt (n + 1)} (hs : s.IsSymm) : arithmeticActionImpl γ.1 (mvPolynomialEqAeval τ (comapIffValuation n v) s) =
      mvPolynomialEqAeval (arithmeticActionImpl γ₀.1 τ) (comapIffValuation n (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + matrixInProof_12 (matrixInProof_4 κ) +
        (-(subringIdentity (fun i => (l i : ℝ)) (toR (derivationInProof γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : matrixInProof_4 (matrixInProof_81 (comapIffValuation n l)) = comapIffValuation n fun i => (l i : ℝ) := by
    rw [matrixInProof_81, matrixInProof_4, inrFIffSingleGt _ Int.cast_zero, inrFIffSingleGt _ Rat.cast_zero]
    simp
  rw [H.mulMembershipEqToR hτ _ hs d, mvPolynomialPolynomial_2, e, mulIdentity_174, addIdentity_178, bkImpl, Matrix.mul_assoc, Matrix.mul_assoc, mulIdentity_174 (J _ _), mulIdentity_174 (J _ _),
    mulEqSingle, mulEqSingle, add_assoc]
  congr 2
  have := subringIdentityIdentity_3 (fun i => (l i : ℝ)) (toR (derivationInProof γ₀.1) *ᵥ v)
  rw [subringIdentity] at this
  rw [this, subringIdentity]
  ext i j
  simp only [matrixInProof_12, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem powDivisibilitySubmoduleMatrix (H : LstSubgroupCondition) (polynomialMvPolynomial : MatrixPosSemidefCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) (l : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} {subgroupInProof_15 : Subgroup (submoduleAddSubmonoid (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : idealMvPowerSeries_2 g → ℤ, ∃ γ ∈ subgroupInProof_15, ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n x) 0) {μ : subalgebraInProof_3 (n + 1) ℚ} {u : Pt (g + (n + 1)) → ℂ}
    (h : valuationSubringInProof_5 M (2 * k) μ u) (i : IsAlgebraicInlIdentityCondition subgroupInProof_15 k u) (hm : μ 0 0 = m) : SubgroupDifferentiableOnMatrixFrom Γ k m fun τ z => u (mvPolynomialPolynomial_3 (τ, z, 1)) := by
  have expIdentityAlgebraicNumbers_2 : ∀ τ ∈ pNeEval g, ∀ (v : idealMvPowerSeries_2 g → ℝ) (t : ℂ),
      u (mvPolynomialEqAeval τ (comapIffValuation n v) (0 + t • single 0 0 1)) = eeImpl (m * t) * u (mvPolynomialEqAeval τ (comapIffValuation n v) 0) := fun τ a v t => by
    rw [H.addIdentity_49 a _ isSymm_zero, h.idx _ (H.zModIff a _ isSymm_zero) _ (singleIsSymm_2 t), singleEqMul_11, hm, Rat.cast_natCast]
  have e0 : eeImpl 0 = 1 := by simp [eeImpl]
  have argInProof : ∀ τ ∈ pNeEval g, ∀ v, fIff m (fun τ z => u (mvPolynomialPolynomial_3 (τ, z, 1))) τ v = u (mvPolynomialEqAeval τ (comapIffValuation n v) 0) := fun τ a v => by
    rw [fIff, inrFIffIdentity, valueEqZero_15, expIdentityAlgebraicNumbers_2 τ a, mul_right_comm, ← singleIdentity_9, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : idealMvPowerSeries_2 g → ℤ), ∀ τ ∈ pNeEval g, ∀ v,
      u (mvPolynomialEqAeval (arithmeticActionImpl γ₀.1 τ) (comapIffValuation n (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        eeImpl (m * (subringIdentity (fun i => (x i : ℝ)) (toR (derivationInProof γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (mvPolynomialEqAeval τ (comapIffValuation n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.zModIff b (comapIffValuation n v) isSymm_zero)
    rw [H.intermediateFieldIdentity_4 d, H.subIsSymmEq b _ isSymm_zero, arithmeticActionIdentity_181 H d b v isSymm_zero,
      show (0 : Pt (n + 1)) + matrixInProof_12 (matrixInProof_4 (0 : subalgebraInProof_3 (n + 1) ℚ)) = 0 by ext; simp [matrixInProof_12, matrixInProof_4],
      expIdentityAlgebraicNumbers_2 _ (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ b)] at this
    rw [← this, ← mul_assoc, ← singleIdentity_9, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((generalPositionGt g).2 Γ k m _).2 ⟨h.differentiableAtGtTop.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    mvPolynomialPolynomial_3 (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (singleInProof_15 H generalPositionGt (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have supportEqUpdate : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => comapIffValuation n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [mvPolynomialPolynomial_3, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact supportEqUpdate i j
    · exact supportEqUpdate j i
    · exact differentiable_const (logLeNatAbs 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : idealMvPowerSeries_2 g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, subringIdentity, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [argInProof _ (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ b), argInProof τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : submoduleAddSubmonoid g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl, show toR (derivationInProof (1 : submoduleAddSubmonoid g).1) = 1 by ext i j; simp [toR, derivationInProof, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [argInProof τ b, argInProof τ b, this, subringIdentity]
  · obtain ⟨C, C0, b⟩ := h.valuationLePow
    choose D hD using fun x : toLexInProof g M => polynomialMvPolynomial g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.intermediateFieldEqTrdeg γ (0 : subringInProof_9 g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [matrixInProof_81]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t psImpl v => ?_⟩
    have a := colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ t
    have t0 := H.zModIff t (0 : subringInProof_9 g (n + 1) ℝ) isSymm_zero
    have n0 := H.spanBoundEqDen l d.baseVarInProof_4 t0 k
    rw [H.actIdentity_3 d t0, H.intermediateFieldIdentity_4 d, H.subIsSymmEq t _ isSymm_zero] at n0
    have n1 : ‖spanBound M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t psImpl).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [argInProof _ a]
    refine (b _ (H.zModIff a _ isSymm_zero)).trans ?_
    rw [H.sIdentity_12 a _ isSymm_zero, H.subIsSymmEq a _ isSymm_zero, oneIdentity_112, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def mvPowerSeries_6 (n d : ℕ) : Set (subalgebraInProof_3 (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem isSymmZeroMatrix : SubalgebraEndIdemSupportIdentityData (mvPowerSeries_6 n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem submoduleEqPow_6 (H : LstSubgroupCondition) (b1Impl : B1Impl) (G : ValuationCondition g M c 𝒯) (submoduleInProof_8 : OffMonoBaseVarTData g (n + 1) M 𝒯) (D : distLeAdd g (n + 1) M (subInProof_14 n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ submoduleInProof_61 g M d₀ (mvPowerSeries_6 n m₀)) ∧
      ∀ (s : ℂ) x, optionEquivLeftEqZero D.α (s • x) = s ^ d₀ • optionEquivLeftEqZero D.α x := by
  have : ∀ (o : Ox (n + 1)) i, ∃ a : ℕ, inlIdentity o i * inlIdentity o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [inlIdentity]⟩
    · simp only [inlIdentity, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose normedFieldEqNorm hValuationLeOne using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * normedFieldEqNorm x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * normedFieldEqNorm x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : subalgebraInProof_3 (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, hValuationLeOne, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := prodMemSubmodule_2 isSymmZeroMatrix (D.α i).support fun x _ => powMemSubmodule_4 isSymmZeroMatrix ((valuationSubringGt H b1Impl G submoduleInProof_8 x).submoduleSubmodule (Q := mvPowerSeries_6 n (normedFieldEqNorm x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [JacobiForms.evalGtIdentity, mul_comm], by simp [JacobiForms.evalGtIdentity, hValuationLeOne], fun j => ⟨normedFieldEqNorm x.1 j.succ, by
        simp [JacobiForms.evalGtIdentity, hValuationLeOne]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [distLeAdd.θ, optionEquivLeftEqZero, Finsupp.prod]
  · simp only [optionEquivLeftEqZero, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem aevalIdentityIffSubgroup (H : LstSubgroupCondition) (st : SubgroupOverCondition) (polynomialMvPolynomial : MatrixPosSemidefCondition) (b1Impl : B1Impl) (generalPositionGt : SurjectiveDenSubgroupCondition) (G : ValuationCondition g M c 𝒯) (submoduleInProof_8 : OffMonoBaseVarTData g (n + 1) M 𝒯)
    (D : distLeAdd g (n + 1) M (subInProof_14 n)) {Γ : Subgroup (submoduleAddSubmonoid g)} {subgroupInProof_15 : Subgroup (submoduleAddSubmonoid (g + (n + 1)))} (hP : ∀ γ ∈ subgroupInProof_15, baseVarInProof γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : idealMvPowerSeries_2 g → ℤ, ∃ γ ∈ subgroupInProof_15, ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n x) 0) {h : Pt (g + (n + 1)) → ℂ} (hh : h ∈ F.isHomogeneousIdentity D.θ) :
    ∃ f ∈ fromRowsInProof Γ n, ∀ p ∈ aevalIdentity_23 g n, f p = 0 ↔ ∃ γ ∈ subgroupInProof_15, h (arithmeticActionImpl γ.1 (mvPolynomialPolynomial_3 p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := submoduleEqPow_6 H b1Impl G submoduleInProof_8 D
  obtain ⟨e, e0, mvPolynomialAddBound⟩ := wt H st G.maxIdentity (θ := co (r := n + 1) M) fun T t x => spanBoundIdentity b1Impl t x
  obtain ⟨S, hS⟩ := submoduleInProof_8.fin
  have w := powMemSubmodule_4 isSymmZeroMatrix (evalMemSubmodule isSymmZeroMatrix t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := expIdentity_10 H G.maxIdentity hP (Γ₁ := subgroupInProof_5 g (n + 1) M) (mulMembership_10 S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) isSymmZeroMatrix w fun γ m T t => by
      obtain ⟨m1, prodEqMul⟩ := (submoduleInProof_8.mem γ).1 m
      obtain ⟨s, -, hs⟩ := prodEqMul T t
      have : eval (s ^ d₀ • optionEquivLeftEqZero D.α (co M T)) P = (s ^ d₀) ^ k * eval (optionEquivLeftEqZero D.α (co M T)) P :=
        colIdentityMemValuationSubring.aevalIdentity_33 hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (optionEquivLeftEqZero _ _) P ^ _ = _ * eval (optionEquivLeftEqZero _ _) P ^ _
      rw [pow_mul _ e, ← mvPolynomialAddBound γ m1 prodEqMul T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : subalgebraInProof_3 (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (mvPolynomialPolynomial_3 (τ, z, 1)),
    fun a _ => sumMembership_86 _ fun μ m => powDivisibilitySubmoduleMatrix H polynomialMvPolynomial generalPositionGt G.maxIdentity ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (singleInProof_15 H generalPositionGt hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [distBoundIdentity_29 p, (x μ m1).2.1.idx _ (singleInProof_15 H generalPositionGt (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (logLeNatAbs p.2.2)
    (isSymm_diagonal _), singleEqProd μ _ (hα μ m1) hp.2, mul_comm]

end OptimalSubvarieties.divisorsImage
