import P.MixedShimuraVarieties.MixedShimuraData.ToRowsPosSemidef

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : subalgebraInProof_3 r ℚ} {f : Pt (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem invNeZeroSmulSmul {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem mulNeZeroSmulSmul {κ : Type} {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem LstSubgroupCondition.isAlgebraicValuation (H : LstSubgroupCondition) {γ : submoduleAddSubmonoid (g + r)} {T : Pt (g + r)} (a : baseVarInProof γ) (t : T ∈ detEqUniv g r) :
    arithmeticActionImpl γ.1 (arithmeticActionImpl γ⁻¹.1 T) = T ∧ arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 T) = T :=
  ⟨by rw [← H.addMemIsUnitNonsingInvIff (baseVarInProof.fderivIdentity a) a t, mul_inv_cancel, colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl],
    by rw [← H.addMemIsUnitNonsingInvIff a (baseVarInProof.fderivIdentity a) t, inv_mul_cancel, colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl]⟩
def aevalEqU (H : LstSubgroupCondition) {κ : Type} (θ : Pt (g + r) → κ → ℂ) : Subgroup (submoduleAddSubmonoid (g + r)) where
  carrier := {γ | baseVarInProof γ ∧ ∀ T ∈ detEqUniv g r, IdealIndRenameBindData (θ T) (θ (arithmeticActionImpl γ.1 T))}
  one_mem' := ⟨baseVarInProof.ackMembership, fun T _ => by rw [colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl]; exact oneNeZeroOneSmul _⟩
  mul_mem' := fun a b => ⟨baseVarInProof.mul a.1 b.1, fun T t => by
    rw [H.addMemIsUnitNonsingInvIff b.1 a.1 t]; exact mulNeZeroSmulSmul (b.2 T t) (a.2 _ (H.aevalMemO b.1 t))⟩
  inv_mem' := fun a => ⟨baseVarInProof.fderivIdentity a.1, fun T t => invNeZeroSmulSmul (by
    have := a.2 _ (H.aevalMemO (baseVarInProof.fderivIdentity a.1) t); rwa [(H.isAlgebraicValuation a.1 t).1] at this)⟩
theorem mulMembership_10 {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def matrixInProof_104 (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def aevalEqPolynomial_2 (t : ℚ) (T : Pt (g + r)) : Pt (g + r) := Matrix.of fun i j => matrixInProof_104 g t i * matrixInProof_104 g t j * T i j
theorem matrixIdentity_155 {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : matrixInProof_12 (t • A) = (t : ℂ) • matrixInProof_12 A := by ext i j; simp [matrixInProof_12]
theorem matrixIdentity_93 {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : matrixInProof_4 (t • A) = (t : ℝ) • matrixInProof_4 A := by ext i j; simp [matrixInProof_4]
theorem mulIdentity_574 (t : ℚ) (τ : Pt g) (v : subringInProof_9 g r ℝ) (s : Pt r) :
    aevalEqPolynomial_2 t (mvPolynomialEqAeval τ v s) = mvPolynomialEqAeval τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [mvPolynomialEqAeval, e, matrixIdentity_155, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [aevalEqPolynomial_2, matrixInProof_104, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem tIdentity_3 {t u : ℚ} (h : t * u = 1) (T : Pt (g + r)) : aevalEqPolynomial_2 t (aevalEqPolynomial_2 u T) = T := by
  have : ∀ i : Fin (g + r), matrixInProof_104 g t i * matrixInProof_104 g u i = 1 := fun i => by
    unfold matrixInProof_104; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [aevalEqPolynomial_2, Matrix.of_apply]
  linear_combination (matrixInProof_104 g t j * matrixInProof_104 g u j * T i j) * this i + T i j * this j
theorem castMatrixEq (t : ℚ) (μ : subalgebraInProof_3 r ℚ) (S : Pt r) : charPIsLocalRing μ ((t : ℂ) • S) = charPIsLocalRing (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [charPIsLocalRing, charPIsLocalRing, this, Matrix.mul_smul, Matrix.smul_mul]
theorem LstSubgroupCondition.pullIdentity_8 (H : LstSubgroupCondition) (t : ℚ) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : aevalEqPolynomial_2 t T ∈ detEqUniv g r ∧ rankLeMinpoly (aevalEqPolynomial_2 t T) = rankLeMinpoly T ∧
    ssImpl (aevalEqPolynomial_2 t T) = ((t * t : ℚ) : ℂ) • ssImpl T ∧ aevalEqPolynomial_2 t T = pull (t • 1) T ∧
    ∀ S, aevalEqPolynomial_2 t (T + distBound_6 g S) = aevalEqPolynomial_2 t T + distBound_6 g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have q1Impl : matrixInProof_12 (matrixInProof_4 (1 : subalgebraInProof_3 r ℚ)) = 1 ∧ matrixInProof_4 (1 : subalgebraInProof_3 r ℚ) = 1 := by simp [matrixInProof_12, matrixInProof_4]
  rw [pull, mulIdentity_574, H.subIsSymmEq hτ v hs, H.morGtEqV hτ v hs, H.sIdentity_12 hτ v hs]
  refine ⟨H.zModIff hτ _ (hs.smul _), H.subIsSymmEq hτ _ (hs.smul _), H.sIdentity_12 hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [matrixIdentity_93, matrixIdentity_155, q1Impl.1, q1Impl.2]; simp [smul_smul]
  · rw [← H.addIdentity_49 hτ v hs, mulIdentity_574, smul_add, H.addIdentity_49 hτ _ (hs.smul _)]
theorem valuationSubringInProof_5.aevalEqPolynomial_2 (H : LstSubgroupCondition) (t : ℚ) (h : valuationSubringInProof_5 M k μ f) : valuationSubringInProof_5 M k ((t * t) • μ) fun T => f (aevalEqPolynomial_2 t T) := by
  obtain ⟨C, p, b⟩ := h.valuationLePow
  refine ⟨h.differentiableAtGtTop.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => matrixInProof_104 g t i * matrixInProof_104 g t j * T i j)
    (by fun_prop) fun T a => (H.pullIdentity_8 t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.pullIdentity_8 t a).2.2.2.2, h.idx _ (H.pullIdentity_8 t a).1 _ (s.smul _), castMatrixEq]
  · have := b _ (H.pullIdentity_8 t a).1
    rwa [(H.pullIdentity_8 t a).2.1, (H.pullIdentity_8 t a).2.2.1, castMatrixEq] at this
theorem LstSubgroupCondition.arithmeticActionIdentity_132 (H : LstSubgroupCondition) (t : ℚ) {γ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) {τ : Pt g} (hτ : τ ∈ pNeEval g)
    (v : subringInProof_9 g r ℝ) {s : Pt r} (hs : s.IsSymm) : aevalEqPolynomial_2 t (arithmeticActionImpl γ.1 (mvPolynomialEqAeval τ v s)) = mvPolynomialEqAeval (arithmeticActionImpl γ₀.1 τ)
      (toR (derivationInProof γ₀.1) * ((t : ℝ) • v) + matrixInProof_4 (t • matrixInProof_81 b))
      (((t * t : ℚ) : ℂ) • s + matrixInProof_12 (mvPolynomialPolynomial_2 (derivationInProof γ₀.1) (t • matrixInProof_81 b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.mulMembershipEqToR hτ v hs d, mulIdentity_574, smul_add, smul_add, matrixIdentity_93, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← matrixIdentity_155]
  congr 3
  simp only [mvPolynomialPolynomial_2, bkImpl, matrixIdentity_93, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem matrixIdentity_978 {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : matrixInProof_81 ((N : ℤ) • b) = (N : ℚ) • matrixInProof_81 b := by
  ext i j; simp only [matrixInProof_81, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem LstSubgroupCondition.integralIdentityIdentity_2 (H : LstSubgroupCondition) {N : ℕ} (inlInr_2 : 0 < N) {γ δ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 δ γ₀ b c)
    (e : ProjectiveVarietiesCondition_5 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T) = arithmeticActionImpl δ.1 (aevalEqPolynomial_2 (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  rw [H.arithmeticActionIdentity_132 _ e hτ v hs, mulIdentity_574, H.mulMembershipEqToR hτ _ (hs.smul _) d, matrixIdentity_978, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem submoduleMemSubring (N : ℕ) (b : subringInProof_9 g r ℤ) (c : subalgebraInProof_3 r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((matrixInProof_81 ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    matrixInProof_81 ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((matrixInProof_81 b)ᵀ * J (Fin g) ℚ * matrixInProof_81 b)) := by
  simp only [matrixIdentity_978, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem LstSubgroupCondition.lift (H : LstSubgroupCondition) (N : ℕ) {δ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 δ γ₀ b c) :
    ∃ γ, ProjectiveVarietiesCondition_5 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (CoreCondition N γ₀.1 1 → CoreCondition N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.intermediateFieldEqTrdeg γ₀ ((N : ℤ) • b) (d.subIsSymm.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j))), by
      rw [submoduleMemSubring, Matrix.smul_apply, d.homogeneousComponentEqBind, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  have a : ((γ.1 (e3Impl g r i) (e3Impl g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (e3Impl g r i) (e3Impl g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [mulMembership, submoduleMemSubring, matrixIdentity_978, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [mulMembership] at b'
  simp only [detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (e3Impl g r i) (e3Impl g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (e3Impl g r i) (e3Impl g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [derivationInProof, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem LstSubgroupCondition.drop (H : LstSubgroupCondition) {N : ℕ} (inlInr_2 : 0 < N) {γ : submoduleAddSubmonoid (g + r)} (p : baseVarInProof γ) (h : CoreCondition (N * N) γ.1 1) :
    ∃ δ, baseVarInProof δ ∧ ∀ T ∈ detEqUniv g r, aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T) = arithmeticActionImpl δ.1 (aevalEqPolynomial_2 (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (e3Impl g r i) (e3Impl g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (e3Impl g r i) (e3Impl g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.intermediateFieldEqTrdeg γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.subIsSymm.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.homogeneousComponentEqBind i j
    rw [submoduleMemSubring, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.baseVarInProof_4, fun T t => H.integralIdentityIdentity_2 inlInr_2 e d t⟩

def subringIdentity (x y : idealMvPowerSeries_2 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem subringIdentityEqInr (x y : idealMvPowerSeries_2 g → ℝ) : subringIdentity x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [subringIdentity, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem subringIdentityIdentity_3 (x y : idealMvPowerSeries_2 g → ℝ) : subringIdentity y x = -subringIdentity x y := by
  rw [subringIdentityEqInr, subringIdentityEqInr, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem intermediateFieldEqSubringIdentity_2 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) (m : idealMvPowerSeries_2 g → ℤ) : intermediateFieldInProof_9 τ (y + fun i => (m i : ℝ)) =
    ex ((subringIdentity (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * intermediateFieldInProof_9 τ y := by
  unfold intermediateFieldInProof_9
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← colIdentityMemValuationSubring.addEqMul, ← mul_one (ex (_ + (_ - _))), ← colIdentityMemValuationSubring.mulEqPow (∑ j, n j * m (.inl j)), ← colIdentityMemValuationSubring.addEqMul, subringIdentityEqInr]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem subringIdentityEqMul (hM : 0 < M) (w : idealMvPowerSeries_2 g → ℤ) (x : toLexInProof g M) : ∃ (x' : toLexInProof g M) (ζ : ℂ), ∀ (τ : Pt g) y,
    ringHomBound M τ (y + fun i => (w i : ℝ) / M) x * ex (-(subringIdentity (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * ringHomBound M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : toLexInProof g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : idealMvPowerSeries_2 g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold ringHomBound valuationStrictBound_2
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((subringIdentity (fun i => l i) q - subringIdentity p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, intermediateFieldEqSubringIdentity_2, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← colIdentityMemValuationSubring.addEqMul, ← colIdentityMemValuationSubring.addEqMul, ← colIdentityMemValuationSubring.addEqMul]
  congr 2
  simp only [subringIdentity, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem matrixEqSubringIdentity_3 (o : Ox r) (β v : subringInProof_9 g r ℝ) : charPIsLocalRing (evalGtIdentity o) (matrixInProof_12 ((2 : ℝ)⁻¹ • bkImpl β v)) =
    ex (-(subringIdentity (β *ᵥ fun j => inlIdentity o j) (v *ᵥ fun j => inlIdentity o j) : ℂ) / 2) := by
  have a : ∀ A : subalgebraInProof_3 r ℝ, (fun j => (inlIdentity o j : ℂ)) ⬝ᵥ matrixInProof_12 A *ᵥ (fun j => (inlIdentity o j : ℂ)) =
      ((fun j => (inlIdentity o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (inlIdentity o j : ℝ)) : ℝ) := fun A => by
    simp [matrixInProof_12, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : subringInProof_9 g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = subringIdentity (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [subringIdentity, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [inlIdentityIdentity_5, a, bkImpl, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, subringIdentityIdentity_3]
  congr 2; simp; ring

end OptimalSubvarieties.JacobiForms
