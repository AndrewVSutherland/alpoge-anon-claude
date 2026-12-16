import P.MumfordTateHeights.ThetaFunctions.CenterInvariant
import P.MumfordTateHeights.ThetaFunctions.SubmoduleMatrix4
import P.MumfordTateHeights.ThetaFunctions.AnalyticAtAnalyticAt
import P.MumfordTateHeights.ThetaFunctions.FinBasisUniv
import P.MumfordTateHeights.ThetaFunctions.MvPolynomialSubgroupCondition
import P.MumfordTateHeights.ThetaFunctions.SMembership
import P.MumfordTateHeights.ThetaFunctions.NormOfNatOfNatMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof addSubmonoidInProof Std SubringCondition_5 mulMemOfReal IsRat isAlgebraicIff matrixInProof_4 subalgebraEnd_2 MatrixDerivationCondition polynomialIdentity)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem normEqExp (t : ℝ) : ‖ThetaFunctions.eeImpl t‖ = 1 := by simp [ThetaFunctions.eeImpl, norm_exp]
theorem inrNeZero (t : ℝ) : ThetaFunctions.eeImpl t ≠ 0 := exp_ne_zero _
theorem oneIdentity_19 : ThetaFunctions.eeImpl 0 = 1 := by simp [ThetaFunctions.eeImpl]
theorem symIdentity_6 (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : subringInProof_7 E y (subringInProof_7 E z f) = ThetaFunctions.eeImpl (subringIdentity E z y / 2) • subringInProof_7 E (y + z) f :=
  (ThetaFunctions.submoduleMatrix_30 ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem finrankIdentityIdentity_3 (N : ℕ) (x y : ι → ℤ) : finrankIdentity N (x + y) = finrankIdentity N x + finrankIdentity N y := funext fun i => by simp [finrankIdentity, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem finrankIdentityIdentity {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : finrankIdentity (N * M) (N • x) = finrankIdentity M x := funext fun i => by
  simp [finrankIdentity, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem finrankLeTotalDegree (x : ι → ℤ) : finrankIdentity 1 x = toSubmoduleInProof x := funext fun i => by simp [finrankIdentity, toSubmoduleInProof]
omit [Fintype ι] [DecidableEq ι] in
theorem finrankIdentityEqToSubmodule {N : ℕ} (h : 0 < N) (x : ι → ℤ) : finrankIdentity N (N • x) = toSubmoduleInProof x := by rw [← finrankLeTotalDegree, ← finrankIdentityIdentity h 1, mul_one]
omit [DecidableEq ι] in
theorem subringIdentityIdentity_18 {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : FinrankIdentitySubringIdentity E θ N σ u w c) (a b : ι → ℤ) :
    σ (ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N a) (finrankIdentity N b) / 2)) = ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N (u *ᵥ a)) (finrankIdentity N (u *ᵥ b)) / 2) := by
  simpa only [OptimalSubvarieties.eeImpl, ThetaFunctions.eeImpl, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem symEq_3 (y : ι → ℝ) (s : ℂ) : subringInProof_7 E y (s • θ) = s • subringInProof_7 E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem subringIdentityEqExp (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N a) (finrankIdentity N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : subringIdentity E (finrankIdentity N a) (finrankIdentity N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [subringIdentity, finrankIdentity, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, ThetaFunctions.eeImpl]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem subringIdentityIdentity_12 {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : polynomialIdentity N a = polynomialIdentity N a') (hb : polynomialIdentity N b = polynomialIdentity N b') :
    ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N a) (finrankIdentity N b) / 2) = ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N a') (finrankIdentity N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [subringIdentityEqExp, subringIdentityEqExp, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = polynomialIdentity N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem traceIdentity_4 (T : intermediateFieldInProof E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ subringInProof_7 E (finrankIdentity N a) θ = z • subringInProof_7 E (finrankIdentity N (a + N • l)) θ := by
  have p := ThetaFunctions.D.subringIdentityEqOne_2 E one_pos h l a
  have e := symIdentity_6 (E := E) (finrankIdentity N a) (toSubmoduleInProof l) θ
  rw [finrankIdentityIdentity_3, finrankIdentityEqToSubmodule h]
  rw [one_mul, finrankLeTotalDegree] at p
  obtain t | t := T.mapsToIdentity l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, symEq_3]; simp⟩

theorem powEqSubring (T : intermediateFieldInProof E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, subringInProof_7 E (finrankIdentity N a) θ p = z * isAlgClosedIsLocalRing E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, z1Impl, e⟩ := traceIdentity_4 T h a m
  exact ⟨z, c, z1Impl, fun p => by rw [e, isAlgClosedIsLocalRing, ← funext hc]; rfl⟩

theorem transcendentalResidueField (T : intermediateFieldInProof E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : polynomialIdentity N a = polynomialIdentity N a') :
    subringInProof_7 E (finrankIdentity N a) θ = subringInProof_7 E (finrankIdentity N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : subringInProof_7 E (toSubmoduleInProof (N • m)) (subringInProof_7 E (toSubmoduleInProof (N • m)) θ) = θ := by
    obtain t | t := T.mapsToIdentity (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, symEq_3, t]; simp]
  have e1 : toSubmoduleInProof (N • m) = finrankIdentity N (N • N • m) := by rw [← finrankLeTotalDegree, ← finrankIdentityIdentity h, mul_one]
  have r : ∀ b, ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N (N • N • m + N • N • m)) (finrankIdentity N b) / 2) = 1 := fun b => by
    rw [subringIdentityIdentity_12 h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      subringIdentityEqExp, zero_dotProduct, zpow_zero]
  have s : subringIdentity E (toSubmoduleInProof (N • m)) (toSubmoduleInProof (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.mNePolynomial.equivPerm_3, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [subringIdentity, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [symIdentity_6, s, zero_div, oneIdentity_19, one_smul, e1, ← finrankIdentityIdentity_3] at e0
  conv_lhs => rw [← e0, symIdentity_6, r, one_smul, ← finrankIdentityIdentity_3]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem oneIdentity_103 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem mBound_3 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, z1Impl, e⟩ := h i
  rw [e, map_mul, oneIdentity_103 ν n0 z1Impl, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem xDistinct_2 {κ : Type} [Fintype κ] {x : κ → ℂ} (h : AlgImpl x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ IsAlgebraicSubringCondition (s • x) := by
  obtain ⟨t, K, _, y, s, s0, y0Impl, e, -⟩ := h
  refine ⟨fun h => y0Impl (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem finrankBound_50 (k K : snocLast) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end OptimalSubvarieties.ThetaValueBounds
