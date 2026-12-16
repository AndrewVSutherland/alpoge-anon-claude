import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Kappa
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HeightLogHeight

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic


section Field
variable {F : Type} [Field F] [NumberField F]

theorem houseBound_17 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem houseLeFactorial_3 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact houseBound_17 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem subgroupIdentity_5 {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((subgroupInProof_22 y j : 𝓞 F) : F) = subgroupInProof_22 (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [subgroupInProof_22, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem houseLeFactorial_2 {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (subgroupInProof_22 y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold subgroupInProof_22
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (inrCarrier j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := houseLeFactorial_3 _ E fun b i => hE b _

end Field

theorem hsmulHbasic_2 (hMN : LinearIndependentSubgroupCondition) (hPCImpl : NumberFieldAffineHeightCondition_3) (hP : NumberFieldFinrankCondition_64) :
    NumberFieldFinrankCondition_275 kappa27 := by
  intro N q d t u hN F _ _ hd B y hy J hyJImpl hJImpl ξ hξ hMonoIdentity_5 hSupportEqHCJ
  obtain ⟨hsmulImpl, -, -, -, hint, -, hbasic, -⟩ := heightLogHeight_2
  have hcoe : ∀ j, ((subgroupInProof_22 y j : 𝓞 F) : F) = subgroupInProof_22 (fun b i => ((y b i : 𝓞 F) : F)) j := subgroupIdentity_5 y
  obtain ⟨μ, hμ, hSmulNeZeroDistinct⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ hMonoIdentity_5
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = subgroupInProof_22 (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at hSmulNeZeroDistinct
  have hSubgroupIdentity_3 : ∀ j, ((subgroupInProof_22 y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have hXIdentity_7 : X = μ • ξ := funext fun j => by simp [hSmulNeZeroDistinct j]
  have hXne : X ≠ 0 := by rw [hXIdentity_7]; exact smul_ne_zero hμ hξ
  have hSubmoduleSubfieldIdentity_2 : affineHeight X = affineHeight ξ := by rw [hXIdentity_7]; exact hsmulImpl F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, hHLeAdd⟩ := hPCImpl N F hN X hXne
  have hValueEqZero_25 : subgroupInProof_22 y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (hSubgroupIdentity_3 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, jjImpl, hjj, hM0Impl, hHnorm_2, hr1, hr2Impl, hrootsInProof_8, hcc, heightLeFinrank, hg, hnorm⟩ :=
    hP d F hd (subgroupInProof_22 y j₁) (subgroupInProof_22 y j₂) hValueEqZero_25
  have pairInProof_27 : (![((subgroupInProof_22 y j₁ : 𝓞 F) : F), ((subgroupInProof_22 y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [hSubgroupIdentity_3, hSubgroupIdentity_3]
  obtain ⟨H, hH⟩ : ∃ H, H = affineHeight (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [pairInProof_27, ← hH] at heightLeFinrank hnorm
  rw [← hH] at hHLeAdd
  obtain ⟨S, hS⟩ : ∃ S, S = logDiscr_4 F d := ⟨_, rfl⟩
  rw [← hS] at heightLeFinrank hnorm hg hHnorm_2
  have hd0Impl : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd0Impl
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (hbasic F 0 0 (fun _ _ => 0) ∅).1
  have housePhase : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (le_max_left _ _)
  have permInProof_12 : 1 ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold logDiscr_4; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSLeMul : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B := by
    rw [hS]; unfold logDiscr_4 kappa3 logDiscr_3; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (maxHouse B) by linarith) h0
    linarith
  have hc : ((kappa27 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold kappa27; push_cast; ring
  rw [hc] at hJImpl
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at hJImpl
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hPowEqPowLePowRight_24 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) hPowEqPowLePowRight_24
  have hIdealEqBy : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) permInProof_12 (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hdA : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have E1Impl : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * logDiscr_3 B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * logDiscr_3 B ≤
        64 * P * logDiscr_3 B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * logDiscr_3 B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have hY0Impl : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) hIdealEqBy.le
  obtain ⟨hLNonneg, hL0Impl⟩ : ∃ hLNonneg : ℝ, hLNonneg = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have hfac1 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hAddNonnegIdentity_2 : 0 ≤ hLNonneg := by
    rw [hL0Impl]; exact add_nonneg (Real.log_nonneg hfac1) (mul_nonneg (Nat.cast_nonneg _) hY0Impl)
  have isAlgebraicInProof_148 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := hyJImpl b i
    rw [← hY] at h1
    unfold modularFormCard.varLocalHeight at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have hMvPolynomialIdentity_7 : ∀ j, house (X j) ≤ Real.exp hLNonneg := fun j => by
    rw [hX]
    refine (houseLeFactorial_2 _ _ isAlgebraicInProof_148 j).trans (le_of_eq ?_)
    rw [hL0Impl, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, modularFormCard.varLocalHeight (subgroupInProof_22 y j) ≤ hLNonneg := fun j => by
    unfold modularFormCard.varLocalHeight
    rw [hSubgroupIdentity_3]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp hLNonneg)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hMvPolynomialIdentity_7 j))
      _ = hLNonneg := by rw [max_eq_right (Real.one_le_exp hAddNonnegIdentity_2), Real.log_exp]
  have realInProof_55 : H ≤ hLNonneg := by
    rw [hH]
    refine hint F 2 _ hLNonneg (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact hSubgroupIdentity_3 j₁ ▸ RingOfIntegers.isIntegral_coe (subgroupInProof_22 y j₁)
      · show IsIntegral ℤ (X j₂)
        exact hSubgroupIdentity_3 j₂ ▸ RingOfIntegers.isIntegral_coe (subgroupInProof_22 y j₂)
    · intro k
      fin_cases k
      · exact hMvPolynomialIdentity_7 j₁
      · exact hMvPolynomialIdentity_7 j₂
  have E2 : hLNonneg + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hfac1)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hIdealEqBy.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * logDiscr_3 B :=
          le_mul_of_one_le_right (by positivity) permInProof_12
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B ≤ 16 * P * logDiscr_3 B := by gcongr
      have h6Impl : 0 ≤ (N.factorial : ℝ) * logDiscr_3 B := by positivity
      have h7 : 0 ≤ P * logDiscr_3 B := mul_nonneg hP0 (by linarith)
      linarith
    rw [hL0Impl]
    linarith
  have eNNRealOfReal_12 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [hSubmoduleSubfieldIdentity_2.symm] at hSupportEqHCJ
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le hSupportEqHCJ hHLeAdd
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have hSizeIdentity : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have hCoeffInProof_8 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ explicitBounds_29 N q d t := by
    have : N + 1 ≤ explicitBounds_29 N q d t := by unfold explicitBounds_29; omega
    exact_mod_cast this
  have hHJ : H / J * J = H := div_mul_cancel₀ H hIdealEqBy.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], modularFormCard.varLocalHeight x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, hHJ]
    have h1 := heightLeFinrank x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have hCardEqBy_6 : ∀ x ∈ [a, cc, s₀, t₀], modularFormCard.varLocalHeight x ≤ (explicitBounds_29 N q d t : ℝ) * J := fun x hx => by
    have h1 := heightLeFinrank x hx
    have h2 := mul_le_mul_of_nonneg_right hwb hIdealEqBy.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 hM0Impl) hValueEqZero_25 hr1
  refine ⟨j₁, j₂, jjImpl, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { valueNeZero_11 := hj
      valuationNeZeroIffLe := hjj
      hValueNeZero_5 := hM0Impl
      hOBound := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B ≤ 16 * P * logDiscr_3 B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * logDiscr_3 B := by positivity
        have h3 : 0 ≤ P * logDiscr_3 B := mul_nonneg hP0 (by linarith)
        linarith
      pMembership := hr1
      totalDegreeEqZero_2 := hr2Impl
      cardMemIdeal := hrootsInProof_8
      hValueNeZero_2 := hg0
      hCcNeZero := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div hIdealEqBy]
        exact eNNRealOfReal_12
      h_le := by rw [div_le_iff₀ hIdealEqBy]; linarith
      hAddBound_6 := hsize a (by simp)
      hAddBound_5 := hsize cc (by simp)
      hMulBound_5 := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      hMulBound_7 := hCardEqBy_6 s₀ (by simp)
      hMulBound_8 := hCardEqBy_6 t₀ (by simp)
      norm := by
        rw [mul_assoc, hHJ]
        have := mul_le_mul_of_nonneg_right hd1Impl hS0
        linarith }

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
