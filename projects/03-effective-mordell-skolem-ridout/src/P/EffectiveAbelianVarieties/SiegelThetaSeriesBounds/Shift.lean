import P.EffectiveAbelianVarieties.QExpansionSystems.MatrixElimCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem matrixIdentity_105 (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) : matrixInProof_94 M (ξ + t • v) = matrixInProof_94 M ξ + t • matrixInProof_94 M v := by
  ext i j
  simp only [matrixInProof_94, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem matrixIsSymm_2 (ξ : Sym2 (Fin g) → ℂ) : (matrixInProof_94 M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [matrixInProof_94, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def matrixInProof_421 (g M : ℕ) : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := matrixInProof_94 M
  map_add' ξ v := by simpa using matrixIdentity_105 ξ v 1
  map_smul' t v := by
    have h0 : matrixInProof_94 M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [matrixInProof_94]
    simpa [h0] using matrixIdentity_105 (M := M) 0 v t

private theorem matrixPos_10 :
    subringMvPolynomial (matrixInProof_94 M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (matrixInProof_94 M ξ).map Complex.im *ᵥ x := by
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
    simp only [matrixInProof_94, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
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

theorem matrixIdentity_89 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) : ∃ ξ, matrixInProof_94 M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i j) / M ^ 2,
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
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2) (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem isOpenMatrix : IsOpen {ξ : Sym2 (Fin g) → ℂ | subringMvPolynomial (matrixInProof_94 M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (matrixInProof_94 M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => matrixInProof_94 M z.1 :=
      (matrixInProof_421 g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (matrixInProof_94 M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (matrixPos_10.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine matrixPos_10.2 fun x hx => ?_
  have tendstoGtAtTop : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left tendstoGtAtTop).1 ((mul_pos_iff_of_pos_left tendstoGtAtTop).1 h3)

theorem isPreconnectedMatrix : IsPreconnected {ξ : Sym2 (Fin g) → ℂ | subringMvPolynomial (matrixInProof_94 M ξ)} := by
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

theorem matrixMembership_5 (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)} (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | matrixInProof_94 M ξ ∈ K} := by
  exact ((matrixInProof_421 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => valueEqZero_80 hM h)).isCompact_preimage hK

theorem matrixGtAdd (h : subringMvPolynomial (matrixInProof_94 M ξ)) {t : ℂ} (ht : 0 ≤ t.im) : subringMvPolynomial (matrixInProof_94 M fun j => ξ j + t) := by
  refine matrixPos_10.2 fun x hx => ?_
  rw [matrixIdentity_625]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (matrixPos_10.1 h x hx) (by positivity)

theorem PhaseCondition_2.mvPolynomialPolynomial_3 {ε : ℝ} (hε : 0 < ε) (h : PhaseCondition_2 ε (matrixInProof_94 M ξ)) : subringMvPolynomial (matrixInProof_94 M ξ) := by
  refine matrixPos_10.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem PhaseCondition_2.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B) (h : PhaseCondition_2 (2 / R) (matrixInProof_94 M ξ))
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
