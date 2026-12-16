import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
import P.MixedShimuraVarieties.LieAlgebraLifts.KillToR

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel.NumberFieldFinrankCondition_4
open Matrix PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.arithmeticActionSubring
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData derivationInProof toR)
open OptimalSubvarieties (analyticAtIdentity bkImpl mulMembership detEqFromCols e3Impl subringInProof_9 subalgebraInProof_3 LowLieCondition SubringSubalgebraCondition CharZeroSymplecticGroupCondition DetMatrixCondition low baseVarInProof submatrixIdentity_2 coeffMembership detEqUniv toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : matrixSymplecticGroup g ℚ} {v v' u b : subringInProof_9 g r ℚ} {S S' : subalgebraInProof_3 r ℚ}

theorem addIdentity_21 (j : Fin r) (h : ∀ u : subringInProof_9 g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem mulEqZero (h : ∀ q : subringInProof_9 g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem trdegEqCardinal (h : S.IsSymm) (p q : subringInProof_9 g r ℚ) : (S * bkImpl p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [bkImpl, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem natDegreeNeEval (j : Fin r) (α : subringInProof_9 g r ℚ →ₗ[ℚ] subringInProof_9 g r ℚ) (h : ∀ m : subalgebraInProof_3 r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : subringInProof_9 g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : matrixSymplecticGroup g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : subringInProof_9 g r ℚ), α (p * (single j k 1 : subalgebraInProof_3 r ℚ)) = α p * (single j k 1 : subalgebraInProof_3 r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : subalgebraInProof_3 r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : subringInProof_9 g r ℚ) = x • ((single i j 1 : subringInProof_9 g r ℚ) * (single j k 1 : subalgebraInProof_3 r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def idealSpan : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] subringInProof_9 g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => e3Impl g r (.inl i)) fun j => e3Impl g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] subalgebraInProof_3 r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => e3Impl g r (.inr (.inl i))) fun j => e3Impl g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem idealSpanEqV : idealSpan (analyticAtIdentity c a v S) = v := by ext; change analyticAtIdentity c a v S _ _ = _; simp [analyticAtIdentity, detEqFromCols]
theorem sIdentity_55 : pS (analyticAtIdentity c a v S) = S := by ext; change analyticAtIdentity c a v S _ _ = _; simp [analyticAtIdentity, detEqFromCols]
theorem valueEqZero_104 : bkImpl v 0 = 0 := by simp [bkImpl]
theorem submoduleInProof_50 : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℚ) := by simp [SubringIsHomogeneousOneData]
structure MvPolynomialIsHomogeneousCondition (φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) : Prop where
  par : ∀ A, LowLieCondition A → LowLieCondition (φ A)
  colIdentity : ∀ A B, LowLieCondition A → LowLieCondition B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  surjectiveMulVec : ∀ B, LowLieCondition B → ∃ A, LowLieCondition A ∧ φ A = B
  fix : ∀ S : subalgebraInProof_3 r ℚ, S.IsSymm → φ (analyticAtIdentity 0 0 0 S) = analyticAtIdentity 0 0 0 S
section
variable (M : SubringSubalgebraCondition)
include M
theorem inj : analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem subIsSymm (v v' : subringInProof_9 g r ℚ) : (bkImpl v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem colIdentity (p : SubringIsHomogeneousOneData a) (p' : SubringIsHomogeneousOneData a') : analyticAtIdentity c a v S * analyticAtIdentity c' a' v' S' - analyticAtIdentity c' a' v' S' * analyticAtIdentity c a v S =
    analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem b1Impl (p : SubringIsHomogeneousOneData a) : analyticAtIdentity t a v S * analyticAtIdentity 0 0 u S' - analyticAtIdentity 0 0 u S' * analyticAtIdentity t a v S = analyticAtIdentity 0 0 (a * u - t • u) (bkImpl v u - (2 * t) • S') := by
  rw [colIdentity M p submoduleInProof_50]; simp
theorem b2Impl (p : SubringIsHomogeneousOneData a) : analyticAtIdentity t a v S * analyticAtIdentity 1 0 b S' - analyticAtIdentity 1 0 b S' * analyticAtIdentity t a v S =
    analyticAtIdentity 0 0 (a * b + v - t • b) (bkImpl v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [colIdentity M p submoduleInProof_50]; simp
theorem add : analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) := by
  have z : analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) (0 : subringInProof_9 g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem evalIffAeval {A : matrixSymplecticGroup (g + r) ℚ} : LowLieCondition A ↔ ∃ c a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : subringInProof_9 g r ℚ) (p : SubringIsHomogeneousOneData a) (q : S.IsSymm) : LowLieCondition (analyticAtIdentity c a v S) := (evalIffAeval M).2 ⟨c, a, v, S, p, q, rfl⟩
def subringInProof_450 : subringInProof_9 g r ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ :=
  ⟨⟨fun v => analyticAtIdentity 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} (h : MvPolynomialIsHomogeneousCondition φ)
include j h
theorem E (c : ℚ) (v : subringInProof_9 g r ℚ) (p : SubringIsHomogeneousOneData a) (q : S.IsSymm) : ∃ a' v' S', SubringIsHomogeneousOneData a' ∧ S'.IsSymm ∧ φ (analyticAtIdentity c a v S) = analyticAtIdentity c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (evalIffAeval M).1 (h.par _ (P M c v p q))
  have := h.colIdentity _ _ (P M c v p q) (P M 0 0 submoduleInProof_50 isSymm_one)
  rw [e, h.fix _ isSymm_one, b1Impl M p, b1Impl M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, valueEqZero_104, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem inlInr_2 (v : subringInProof_9 g r ℚ) : ∃ v' S', φ (analyticAtIdentity 0 0 v 0) = analyticAtIdentity 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v submoduleInProof_50 isSymm_zero
  have D : ∀ b (u : subringInProof_9 g r ℚ), SubringIsHomogeneousOneData b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, pyImpl, eyImpl⟩ := h.surjectiveMulVec _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (evalIffAeval M).1 pyImpl
    have k1Impl := h.colIdentity _ _ pyImpl (P M 0 v submoduleInProof_50 isSymm_zero)
    rw [b1Impl M p₀, smul_zero, sub_zero] at k1Impl
    have k2Impl := h.colIdentity _ _ (P M 0 (a₀ * v - t • v) submoduleInProof_50 (subIsSymm M v₀ v)) (P M 0 v submoduleInProof_50 isSymm_zero)
    rw [b1Impl M submoduleInProof_50, k1Impl, eyImpl, e, colIdentity M pb p, colIdentity M (transposeSubTransposeMul pb p) p] at k2Impl
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at k2Impl
    rw [h.fix _ (subIsSymm M _ _), inj M] at k2Impl
    exact ⟨k2Impl.2.1.symm, k2Impl.2.2.1.symm⟩
  have a2 : a * a = 0 := addIdentity_21 j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u submoduleInProof_50).2
  obtain rfl : a = 0 := normIdentity_5 fun u => by
    have k : a * (a * arithmeticActionSubring.sNeMass u u - arithmeticActionSubring.sNeMass u u * a) - (a * arithmeticActionSubring.sNeMass u u - arithmeticActionSubring.sNeMass u u * a) * a = 0 := by
      rw [← (D _ 0 (subringIffMapAdd u u)).1]; noncomm_ring
    have z : arithmeticActionSubring.sNeMass 0 u = 0 := by simp [arithmeticActionSubring.sNeMass]
    rw [mulEqAdd_37 p, mul_add, add_mul, add_sub_add_comm, mulEqAdd_37 p, mulEqAdd_37 p, mulVec_mulVec, a2, zero_mulVec, sq_comm u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (rEqZero_4 n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem submoduleMatrix : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : subringInProof_9 g r ℚ → subalgebraInProof_3 r ℚ, ∀ v S, S.IsSymm →
    φ (analyticAtIdentity 0 0 v S) = analyticAtIdentity 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : subringInProof_9 g r ℚ →ₗ[ℚ] subringInProof_9 g r ℚ, ∀ v, ∃ S', φ (analyticAtIdentity 0 0 v 0) = analyticAtIdentity 0 0 (α v) S' :=
    ⟨idealSpan ∘ₗ φ ∘ₗ subringInProof_450 M, fun v => by
      obtain ⟨v', S', e⟩ := inlInr_2 M j h v
      exact ⟨S', by rw [show (idealSpan ∘ₗ φ ∘ₗ subringInProof_450 M) v = v' from (congrArg idealSpan e).trans idealSpanEqV]; exact e⟩⟩
  choose σ hα using hα
  have submoduleInProof : ∀ m : subalgebraInProof_3 r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.colIdentity _ _ (P M 0 p submoduleInProof_50 isSymm_zero) (P M 0 q submoduleInProof_50 isSymm_zero)
      rw [hα, hα, b1Impl M submoduleInProof_50, b1Impl M submoduleInProof_50] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (subIsSymm M _ _), inj M] at k
      have := trdegEqCardinal hm (α p) (α q)
      rw [← k.2.2.2, trdegEqCardinal hm] at this
      linarith
  have IdealMvPolynomialCondition_5 := submoduleInProof 1 isSymm_one
  simp only [Matrix.mul_one] at IdealMvPolynomialCondition_5
  have injectiveIdentity : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => mulEqZero fun q => by rw [← IdealMvPolynomialCondition_5, e, IdealMvPolynomialCondition_5]
  obtain ⟨γ, e⟩ : ∃ γ : matrixSymplecticGroup g ℚ, ∀ p, α p = γ * p :=
    ⟨_, natDegreeNeEval j α fun m hm p => mulEqZero fun q => by obtain ⟨q, rfl⟩ := injectiveIdentity q; rw [IdealMvPolynomialCondition_5, submoduleInProof m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (addIdentity_21 j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using IdealMvPolynomialCondition_5 p q
  · rw [show analyticAtIdentity 0 0 v S = analyticAtIdentity 0 0 v 0 + analyticAtIdentity 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem factorialBound (M2 : CharZeroSymplecticGroupCondition) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (submatrixIdentity_2 g r) = analyticAtIdentity 1 0 b S₀ ∧
    (∀ v, idealSpan (φ (analyticAtIdentity 0 0 v 0)) = γ * v) ∧ ∀ A, LowLieCondition A → φ A * mulMembership γ b ((2 : ℚ)⁻¹ • S₀) = mulMembership γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := submoduleMatrix M j h
  have A1 : ∀ {t a v S a' v' S'}, SubringIsHomogeneousOneData a → S.IsSymm → SubringIsHomogeneousOneData a' → φ (analyticAtIdentity t a v S) = analyticAtIdentity t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := addIdentity_21 j fun u => by
        have := h.colIdentity _ _ (P M t v p q) (P M 0 u submoduleInProof_50 isSymm_zero)
        rw [e, N _ _ isSymm_zero, b1Impl M p, b1Impl M p', smul_zero, sub_zero, N _ _ (subIsSymm M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 submoduleInProof_50 isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 submoduleInProof_50 isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, SubringIsHomogeneousOneData a → S.IsSymm → SubringIsHomogeneousOneData a' → φ (analyticAtIdentity t a v S) = analyticAtIdentity t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = bkImpl v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.colIdentity _ _ (P M t v p q) (P M 1 0 submoduleInProof_50 isSymm_zero)
      rw [e, e₀, b2Impl M p, b2Impl M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, valueEqZero_104] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, idealSpanEqV], fun A pAImpl => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (evalIffAeval M).1 pAImpl
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have mvPolynomialInProof := (A2 submoduleInProof_50 isSymm_zero submoduleInProof_50 (N v 0 isSymm_zero)).2
  obtain ⟨k1Impl, k2Impl⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at mvPolynomialInProof k1Impl k2Impl ⊢
  generalize a' * b = z at k1Impl ⊢
  obtain rfl : v' = x - z + t • b := by rw [k1Impl]; abel
  congr 2
  simp only [bkImpl, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at mvPolynomialInProof k2Impl ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • k2Impl + (-(2 : ℚ)⁻¹) • mvPolynomialInProof
end
end MixedShimura.SiegelModel.NumberFieldFinrankCondition_4
