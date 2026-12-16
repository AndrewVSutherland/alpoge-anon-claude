import P.ExplicitAbelianVarieties.ThetaConstants.System
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def detInProof (Ω : Matrix ν ν ℂ) (A : Option ν → FinInProof ν) : ℂ :=
  (of fun i j => elimInProof_18 Ω (A i) j).det

def ArithmeticActionToGrpCondition (n : ℕ) (a a' : FinInProof ν) : Prop := ∃ l, a - a' = nNeValuation n l

noncomputable def matrixInProof_116 (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive MatrixTranslateIsSymmPhaseCases : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : MatrixTranslateIsSymmPhaseCases Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      MatrixTranslateIsSymmPhaseCases Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : MatrixTranslateIsSymmPhaseCases Ω (matrixInProof_116 i Ω)

structure PhaseMapZeroEvenPhaseData (ν : Type) where
  map : FinInProof ν ≃ FinInProof ν
  phase : FinInProof ν → ℂ
  hIff : ∀ n a a', ArithmeticActionToGrpCondition n (map a) (map a') ↔ ArithmeticActionToGrpCondition n a a'
  map_zero : ArithmeticActionToGrpCondition 2 (map 0) 0
  phaseEqOne : ∀ a, ‖phase a‖ = 1
  powEqOne : ∀ M l, Even M → phase (nNeValuation M l) ^ (4 * M) = 1

def PhaseMapZeroEvenPhaseData.NullCondition (γ : PhaseMapZeroEvenPhaseData ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, expInProof_6 Ω a = c * γ.phase a * expInProof_6 Ω' (γ.map a)) ∧ ∀ A, detInProof Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * detInProof Ω' fun i => γ.map (A i)) ^ 4

def PhaseMapZeroEvenPhaseData.NullConditionCondition (γ : PhaseMapZeroEvenPhaseData ν) : Prop :=
  (∀ Ω, IsSymmPosDefCondition Ω → ∃ Ω', IsSymmPosDefCondition Ω' ∧ γ.NullCondition Ω Ω') ∧ ∀ Ω', IsSymmPosDefCondition Ω' →
    ∃ Ω, IsSymmPosDefCondition Ω ∧ γ.NullCondition Ω Ω'

def PhaseCondition_2 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def matrixInProof_94 (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure MatrixReduceRelationPhaseData (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  pNeEval : ∀ Ω ∈ F, IsSymmPosDefCondition Ω
  reduce : ∀ Ω, IsSymmPosDefCondition Ω → ∃ Ω' ∈ F, Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω Ω'
  phaseInProof_3 : ∀ Ω ∈ F, PhaseCondition_2 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, IsSymmPosDefCondition Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : FactorialCarrier ν N, 1 / 2 ≤ ‖expInProof_6 Ω (explicitBounds_4 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → FactorialCarrier ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖detInProof Ω fun i =>
      a + explicitBounds_4 (I i)‖) ∧
      ∃ q, ArithmeticActionToGrpCondition 4 q 0 ∧ ∀ a, ArithmeticActionToGrpCondition 2 a q → ‖expInProof_6 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  matrixIsSymm : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : FactorialCarrier ν N, HasDerivAt (fun t : ℂ => expInProof_6 (Ω + t • Z) (explicitBounds_4 b))
      (c * expInProof_6 Ω (explicitBounds_4 b)) 0) → Z = 0

end

def MatrixIntermediateFieldCondition_5 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsSymmPosDefCondition Ω → ∀ a,
  elimInProof_18 Ω a none = expInProof_6 Ω a ∧
  ∀ m j, elimInProof_18 Ω (a + explicitBounds_2 m) j = expInProof_3 (explicitBounds a (explicitBounds_2 m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * elimInProof_18 Ω a j

def MatrixRelationCondition : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), IsSymmPosDefCondition Ω → Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω Ω' →
  ∃ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition ∧ γ.NullCondition Ω Ω'

def MatrixIntermediateFieldCondition_8 : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsSymmPosDefCondition Ω → ∀ q, ∃ a, ArithmeticActionToGrpCondition 2 a q ∧
  expInProof_6 Ω a ≠ 0

def NumberFieldFinrankCondition : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), MatrixReduceRelationPhaseData (N g) (R g) F

def MatrixCondition_16 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → PhaseCondition_2 (1 / R) Ω →
  ∀ a j, ‖elimInProof_18 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def MatrixElimCondition : Prop := ∀ (g M : ℕ) (b : FactorialCarrier (Fin g) M) (j : Option (Fin g)),
  QExpansionSystems.DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * elimInProof_18 (matrixInProof_94 M ξ) (explicitBounds_4 b) j

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem matrixIdentity_105 (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    matrixInProof_94 M (ξ + t • v) = matrixInProof_94 M ξ + t • matrixInProof_94 M v := by
  ext i j
  simp only [matrixInProof_94, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem matrixIsSymm_2 (ξ : Sym2 (Fin g) → ℂ) : (matrixInProof_94 M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [matrixInProof_94, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def matrixInProof_421 (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := matrixInProof_94 M
  map_add' ξ v := by simpa using matrixIdentity_105 ξ v 1
  map_smul' t v := by
    have h0 : matrixInProof_94 M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [matrixInProof_94]
    simpa [h0] using matrixIdentity_105 (M := M) 0 v t

private theorem matrixPos_10 :
    IsSymmPosDefCondition (matrixInProof_94 M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (matrixInProof_94 M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨matrixIsSymm_2 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((matrixIsSymm_2 ξ).map _)

private theorem matrixIdentity_625 (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrixInProof_94 M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (matrixInProof_94 M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (matrixInProof_94 M fun j => ξ j + t).map Complex.im = (matrixInProof_94 M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [matrixInProof_94, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem valueEqZero_80 (hM : M ≠ 0) (h : matrixInProof_94 M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [matrixInProof_94, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [matrixInProof_94, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem matrixIdentity_89 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, matrixInProof_94 M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [matrixInProof_94, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem isOpenMatrix : IsOpen {ξ : Sym2 (Fin g) → ℂ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (matrixInProof_94 M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => matrixInProof_94 M z.1 :=
      (matrixInProof_421 g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (matrixInProof_94 M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (matrixPos_10.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine matrixPos_10.2 fun x hx => ?_
  have tendstoGtAtTop : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left tendstoGtAtTop).1 ((mul_pos_iff_of_pos_left tendstoGtAtTop).1 h3)

theorem isPreconnectedMatrix :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => matrixPos_10.2 fun x hx => ?_
  have e : (matrixInProof_94 M (a • ξ + b • η)).map Complex.im =
      a • (matrixInProof_94 M ξ).map Complex.im + b • (matrixInProof_94 M η).map Complex.im := by
    have e1 : matrixInProof_94 M (a • ξ + b • η) = (a : ℂ) • matrixInProof_94 M ξ + (b : ℂ) • matrixInProof_94 M η := by
      have := (matrixInProof_421 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (matrixPos_10.1 hξ x hx) (matrixPos_10.1 hη x hx) ha hb hab

theorem matrixMembership_5 (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | matrixInProof_94 M ξ ∈ K} := by
  exact ((matrixInProof_421 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => valueEqZero_80 hM h)).isCompact_preimage hK

theorem matrixGtAdd (h : IsSymmPosDefCondition (matrixInProof_94 M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    IsSymmPosDefCondition (matrixInProof_94 M fun j => ξ j + t) := by
  refine matrixPos_10.2 fun x hx => ?_
  rw [matrixIdentity_625]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (matrixPos_10.1 h x hx) (by positivity)

theorem PhaseCondition_2.mvPolynomialPolynomial_3 {ε : ℝ} (hε : 0 < ε) (h : PhaseCondition_2 ε (matrixInProof_94 M ξ)) :
    IsSymmPosDefCondition (matrixInProof_94 M ξ) := by
  refine matrixPos_10.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem PhaseCondition_2.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : PhaseCondition_2 (2 / R) (matrixInProof_94 M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : PhaseCondition_2 (1 / R) (matrixInProof_94 M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [matrixIdentity_625, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

abbrev PhaseCarrier (g N M : ℕ) : Type :=
  FactorialCarrier (Fin g) M ⊕ FactorialCarrier (Fin g) M ⊕ (Option (Fin g) → FactorialCarrier (Fin g) N) × FactorialCarrier
    (Fin g) M

variable {g : ℕ}

noncomputable def PhaseMapZeroEvenPhaseData.phaseInProof (γ : PhaseMapZeroEvenPhaseData (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : FinInProof (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * elimInProof_18 Ω (γ.map a) j

noncomputable def finsuppMembership (N M : ℕ) (a : FinInProof (Fin g)) (χ : FactorialCarrier (Fin g) 2 →
    FactorialCarrier (Fin g) M)
    (ρ : FinInProof (Fin g) → Option (Fin g) → ℂ) : PhaseCarrier g N M → ℂ
  | .inl b => ρ (explicitBounds_4 b) none ^ phaseInProof_5 g
  | .inr (.inl b) =>
    (∏ c, ρ (explicitBounds_4 (χ c)) none) ^ 4 * ρ
      (explicitBounds_4 b) none ^ ((g + 2) * phaseInProof_4 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * ρ
      (a + explicitBounds_4 (I i)) j).det) ^ phaseInProof_4 g * ρ (explicitBounds_4 b) none

def PhaseCondition {M : ℕ} (χ : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) M) : Prop :=
  ∀ q : FinInProof (Fin g), ArithmeticActionToGrpCondition 4 q 0 → ∃ c, ArithmeticActionToGrpCondition 2 (explicitBounds_4 (χ c)) q

end ExplicitAbelianVarieties

end
