import P.DiophantineApplications.DirectionalValuations.ArithmeticLevelSevenCondition

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers
open Classical Arithmetic.PadicValuationGraphs Equiv

namespace MulLtMulIffOfPosRightHppTheory

def maxUniv_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k))

theorem leAntisymmUnfoldEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem subringIdentityIdentity_69 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : subringIdentity D x⁻¹ = -subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem unfoldInvDivEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2 : u j * u i * (-subringIdentity D (u i / u j)) ^ 7 = -(u i * u j * subringIdentity D (u i / u j) ^ 7) := by ring
  rw [e, subringIdentityIdentity_69, e2, Valuation.map_neg]

theorem unfoldEqInProof_38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [leAntisymmUnfoldEq_2]
  rfl

theorem unfoldUnfoldEqEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  simp only [unfoldEqInProof_38]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem prodUnivFourEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact unfoldInvDivEq D w u _ _

theorem nonnegativeEqMax_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (a b c d : Fin 4)
    (hT : ∀ j, Equiv.swap (1 : Fin 4) i.succ j = ![a, b, c, d] j) :
    pairedWronskianRatio D w (toFunInvFun i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold pairedWronskianRatio
  rw [show toFunInvFun i u = u ∘ (Equiv.swap (1 : Fin 4) i.succ : Equiv.Perm (Fin 4)) from rfl,
    unfoldEqInProof_38, unfoldEqInProof_38, hT, hT, hT, hT]
  rfl

theorem cDistinct_28 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem notNonnegativeUnfold {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) (σ : Equiv.Perm (Fin 4)) :
    ¬ CondSuccCondition D w (u ∘ σ) := by
  intro hN
  apply hZImpl
  have hlt : pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u := by
    have := hN.1
    rwa [unfoldUnfoldEqEq_4] at this
  unfold pairedWronskianRatio at hlt
  simp only [unfoldEqInProof_38] at hlt
  have h := cDistinct_28 (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [prodUnivFourEq D w u _ _ _ _ h1, prodUnivFourEq D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [nonnegativeEqMax_4 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [nonnegativeEqMax_4 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [nonnegativeEqMax_4 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [nonnegativeEqMax_4 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [nonnegativeEqMax_4 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [nonnegativeEqMax_4 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt

theorem arithmeticLevelSeven_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem powIff_34 {a b : Γ} : a ^ 7 ≤ b ^ 7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem powIff_59 {a b : Γ} : a ^ 7 < b ^ 7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem prodIdentity_172 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (E : F) :
    isUnitIffEval w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold isUnitIffEval
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl

theorem powIdentity_517 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F) :
    w (P * x ^ 7 / y) = w P / w y * w x ^ 7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]

theorem prodLtMaxUniv {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (hNu : HeightOneSpectrumValuationCondition) (hSubMembership : EquivPermCondition_2)
    (hZImpl : ¬ NonnegativeMaxNonnegativeCondition D w u) :
    maxUniv_3 D w δ u ≠ 0 ∧ ∀ (σ : Equiv.Perm (Fin 4)) (E : F), GamEquivCondition D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ maxUniv_3 D w δ u ^ 2 ∧
      (SubmoduleGenCondition D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) = maxUniv_3 D w δ u ^ 2) ∧
      (¬ SubmoduleGenCondition D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) < maxUniv_3 D w δ u ^ 2) := by
  have hS : ∀ σ : Equiv.Perm (Fin 4), Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := arithmeticLevelSeven_28 D u hu
  have hProdUnivFour := hSubMembership K F D u hu w δ q h2 hA hF
  have hCardLeR : Arithmetic.LevelSeven.dEqAdd D w δ u = maxUniv_3 D w δ u ^ 14 := by
    unfold Arithmetic.LevelSeven.dEqAdd
    simp only [hZImpl, ↓reduceDIte]
    rfl
  have depCondition_6 : maxUniv_3 D w δ u ^ 14 = (maxUniv_3 D w δ u ^ 2) ^ 7 := by rw [← pow_mul]
  have hM : maxUniv_3 D w δ u ≠ 0 := by
    intro h
    apply hProdUnivFour.1
    rw [hCardLeR, h]
    exact zero_pow (by norm_num)
  have hM2 : maxUniv_3 D w δ u ^ 2 ≠ 0 := pow_ne_zero _ hM
  have hR : ∀ τ : Equiv.Perm (Fin 4), Arithmetic.LevelSeven.dEqAdd D w δ (u ∘ τ) = (maxUniv_3 D w δ u ^ 2) ^ 7 := by
    intro τ
    rw [hProdUnivFour.2.1 τ, hCardLeR, depCondition_6]
  have hle : ∀ (σ : Equiv.Perm (Fin 4)) (E : F), GamEquivCondition D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ maxUniv_3 D w δ u ^ 2 := by
    intro σ E hE
    have h := ((hNu K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [prodIdentity_172, hR] at h
    exact powIff_34.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, hEImpl, hnuImpl⟩ := hr
    have hT' : w ((∏ i, u i) ^ 2 * E' ^ 7 / u (τ 0)) = maxUniv_3 D w δ u ^ 2 := by
      rw [prodIdentity_172, hCardLeR, depCondition_6] at hnuImpl
      exact le_antisymm (powIff_34.1 hnuImpl.le) (powIff_34.1 hnuImpl.ge)
    have kInProof : (τ⁻¹ * σ : Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have hE2Impl : GamEquivCondition D w δ q ((u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((hNu K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' hEImpl).2 _ E kInProof hE2Impl
    rw [prodIdentity_172, hR, show w 2 ^ 49 = (w 2 ^ 7) ^ 7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := powIff_34.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i) ^ 2) / w (u (σ 0)) with hC
    rw [powIdentity_517] at hT' hd' ⊢
    have memComplSingletonIff_3 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt : C * w (E' - E) ^ 7 < C * w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ memComplSingletonIff_3)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine powIff_59.1 (lt_of_not_ge fun hgeImpl => ?_)
      exact absurd (mul_le_mul_right hgeImpl C) (not_le.2 hlt)
    have hw : w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [prodIdentity_172, h, hCardLeR, depCondition_6]

theorem subringIdentityIdentity_151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem inlInrNotLtOfGeLt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (i j : Fin 4) (hij : i ≠ j)
    (hi : w (u i) < maxCoordinateValuation w u) (hj : w (u j) < maxCoordinateValuation w u) : pp D w u i j < maxWronskianRatio D w u := by
  classical
  have hNeInProof : ∀ m, u m ≠ 0 := hu.ne
  have inlInr : maxCoordinateValuation w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have hkN : w (u k) = maxCoordinateValuation w u := hk.symm
  have hom : subringIdentity D (u i / u j) = subringIdentity D (u i / u k) - subringIdentity D (u j / u k) := by
    have hq : u i / u k = (u i / u j) * (u j / u k) := by
      field_simp [hNeInProof i, hNeInProof j, hNeInProof k]
    have := subringIdentityIdentity_151 D (u i / u j) (u j / u k) (div_ne_zero (hNeInProof i) (hNeInProof j))
      (div_ne_zero (hNeInProof j) (hNeInProof k))
    rw [← hq] at this
    rw [this]
    ring
  have hle : ∀ c : Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ maxWronskianRatio D w u := fun c =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2 : (0 : Γ) < maxCoordinateValuation w u ^ 2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 inlInr).symm
  rcases eq_or_ne (w (subringIdentity D (u i / u j))) 0 with h0 | h0
  ·
    have hDir : pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [hDir]
    obtain ⟨a, b, hab⟩ := hu.atTopAlgebraMap
    have hpab : pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 inlInr)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (hNeInProof a) (hNeInProof b)) (pow_ne_zero 7 ?_)
      unfold subringIdentity
      exact div_ne_zero hab (div_ne_zero (hNeInProof a) (hNeInProof b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have hValuationEqBy_2 : w (subringIdentity D (u i / u j)) ≤ max (w (subringIdentity D (u i / u k))) (w (subringIdentity D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key : ∀ a b : Fin 4, w (u b) < maxCoordinateValuation w u →
        w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u a / u k)) →
        w (u a) * w (u b) = w (u i) * w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, hkN]
      have hx0 : (0 : Γ) < w (subringIdentity D (u i / u j)) ^ 7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have hKeyIdentity_2 : w (subringIdentity D (u i / u j)) ^ 7 ≤ w (subringIdentity D (u a / u k)) ^ 7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0 : (0 : Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (hNeInProof a)).symm
      calc w (u a) * w (u b) * w (subringIdentity D (u i / u j)) ^ 7
          < w (u a) * maxCoordinateValuation w u * w (subringIdentity D (u i / u j)) ^ 7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a) * maxCoordinateValuation w u * w (subringIdentity D (u a / u k)) ^ 7 := mul_le_mul_of_nonneg_left hKeyIdentity_2 zero_le
    rcases le_total (w (subringIdentity D (u j / u k))) (w (subringIdentity D (u i / u k))) with hxy | hxy
    · have hx : w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u i / u k)) := by
        simpa [max_eq_left hxy] using hValuationEqBy_2
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx : w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u j / u k)) := by
        simpa [max_eq_right hxy] using hValuationEqBy_2
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))

theorem prodEqMul_5 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]

theorem gamIdentity_47 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (σ : Equiv.Perm (Fin 4))
    (h0 : w (u (σ 0)) < maxCoordinateValuation w u) (h2 : w (u (σ 2)) = maxCoordinateValuation w u) (h3 : w (u (σ 3)) = maxCoordinateValuation w u)
    (hE : w ((∏ i, u i) ^ 2 * ((u ∘ σ) 0 * prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2) ^ 7 / u (σ 0)) = M ^ 2)
    (hEImpl : w ((∏ i, u i) ^ 2 * (prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2)) ^ 7 / u (σ 2)) ≤
      M ^ 2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i) * gam D (u ∘ σ) ^ 7) / maxCoordinateValuation w u ^ 4 = M := by
  have hP := prodEqMul_5 u σ
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg : gam D (u ∘ σ) = subringIdentity D (u (σ 0) / u (σ 1)) + subringIdentity D (u (σ 2) / u (σ 3)) := rfl
  generalize hH : prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE hEImpl
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0 : Γ) < maxCoordinateValuation w u := zero_lt_iff.2 hN
  have hM' : (0 : Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with hPdef
  set o := subringIdentity D (u (σ 1) / u (σ 3)) with ho
  set oneMemPow := subringIdentity D (u (σ 0) / u (σ 1)) with hPrimrecSuccIdentity
  set powBoundInProof := subringIdentity D (u (σ 2) / u (σ 3)) with hPrimrecSuccIdentity_2
  set N := maxCoordinateValuation w u with hXIdentity_2
  set C : F := P ^ 2 / (u (σ 0) * u (σ 2)) with hC
  have hC0Impl : w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X : F := u (σ 2) * (u (σ 0) * H / u (σ 2) ^ 2 + o * (oneMemPow + powBoundInProof) / u (σ 2)) with hX
  set Y : F := u (σ 0) * (H / u (σ 2)) with hY
  set Z : F := o * (oneMemPow + powBoundInProof) with hZImpl
  have hSubIdentity_37 : X - Y = Z := by
    rw [hX, hY, hZImpl]; field_simp; ring
  have eXImpl : C * X ^ 7 =
      P ^ 2 * (u (σ 0) * H / u (σ 2) ^ 2 + o * (oneMemPow + powBoundInProof) / u (σ 2)) ^ 7 / u (σ 0) *
        u (σ 2) ^ 6 := by
    rw [hC, hX]; field_simp; ring
  have mvPolynomialInProof_12 : C * Y ^ 7 = P ^ 2 * (H / u (σ 2)) ^ 7 / u (σ 2) * u (σ 0) ^ 6 := by
    rw [hC, hY]; field_simp
  have eZ : C * Z ^ 7 = (u (σ 1) * u (σ 3) * o ^ 7) * (P * (oneMemPow + powBoundInProof) ^ 7) := by
    rw [hC, hZImpl, hP]; field_simp
  have hFibIdentity : w (C * X ^ 7) = M ^ 2 * N ^ 6 := by
    rw [eXImpl, map_mul, hE, map_pow, h2]
  have intermediateFieldSubsetAdjoin_3 : w (C * Y ^ 7) < M ^ 2 * N ^ 6 := by
    rw [mvPolynomialInProof_12, map_mul, map_pow]
    calc _ ≤ M ^ 2 * w (u (σ 0)) ^ 6 := mul_le_mul_of_nonneg_right hEImpl zero_le
      _ < M ^ 2 * N ^ 6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX : w Y < w X := by
    have h := intermediateFieldSubsetAdjoin_3
    rw [← hFibIdentity, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have hasStrictFDerivAtInProof : w (u (σ 1) * u (σ 3) * o ^ 7) * w (P * (oneMemPow + powBoundInProof) ^ 7) = M ^ 2 * N ^ 6 := by
    rw [← map_mul, ← eZ, ← hSubIdentity_37, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, hFibIdentity]
  have hPolynomialEqZero_2 : pp D w u (σ 1) (σ 3) * (w (P * (oneMemPow + powBoundInProof) ^ 7) / N ^ 4) = M ^ 2 := by
    unfold pp
    rw [div_mul_div_comm, hasStrictFDerivAtInProof, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have seqInProof : M ≤ w (P * (oneMemPow + powBoundInProof) ^ 7) / N ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M * M = M ^ 2 := (sq M).symm
      _ = _ := hPolynomialEqZero_2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN' _
  have extInProof_11 : (0 : Γ) < N ^ 4 := pow_pos hN' _
  have hLogIdentity_13 : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have e1 : w (P * oneMemPow ^ 7) / N ^ 4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← hXIdentity_2, hP, show u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) * oneMemPow ^ 7 =
      u (σ 0) * u (σ 1) * oneMemPow ^ 7 * (u (σ 2) * u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, hLogIdentity_13, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2 : w (P * powBoundInProof ^ 7) / N ^ 4 =
      pp D w u (σ 2) (σ 3) * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := by
    unfold pp
    rw [← hXIdentity_2, div_mul_div_comm, ← hLogIdentity_13, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx : w (u (σ 0)) * w (u (σ 1)) / N ^ 2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0)) * N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N * N := mul_lt_mul_of_pos_right h0 hN'
      _ = N ^ 2 := (sq N).symm
  have hlt : w (P * powBoundInProof ^ 7) / N ^ 4 < M := by
    rw [e2]
    calc _ ≤ M * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add oneMemPow powBoundInProof
  rcases le_total (w powBoundInProof) (w oneMemPow) with h | h
  · rw [max_eq_left h] at hsum
    have hle1 : w (P * (oneMemPow + powBoundInProof) ^ 7) / N ^ 4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right extInProof_11, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (seqInProof.trans hle1), le_antisymm (hle1.trans (hpp _ _)) seqInProof⟩
  · rw [max_eq_right h] at hsum
    have hle2 : w (P * (oneMemPow + powBoundInProof) ^ 7) / N ^ 4 ≤ w (P * powBoundInProof ^ 7) / N ^ 4 := by
      rw [div_le_div_iff_of_pos_right extInProof_11, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (seqInProof.trans_lt (hle2.trans_lt hlt)) (lt_irrefl _)

theorem mulBoundInProof_346 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh : w g * w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g * h) - g * δ h - h * δ g) / (w g * w h)
      ≤ w 2 * (w g * w h) / (w g * w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]

theorem mulOneOneMulLe_5 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem oneBound_415 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) (e : F)
    (he : w e ≤ w 2) : w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e * (w 2)⁻¹ ≤ w 2 * (w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)

theorem mulBoundInProof_484 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (ha : w a ≤ 1) :
    w (a * b) ≤ w b := by
  rw [map_mul]
  calc w a * w b ≤ 1 * w b := mul_le_mul_left ha _
    _ = w b := one_mul _

theorem maxBound_190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    w (jjImpl D δ (1 / y) (x / y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D (x / y))) (w (subringIdentity D y))) := by
  by_cases hMulMemLattice_2 : (2 : F) = 0
  · have : jjImpl D δ (1 / y) (x / y) = 0 := by simp [jjImpl, hMulMemLattice_2]
    rw [this, map_zero]
    exact zero_le
  have hDa := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at hDa
  have hDb := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hDb
  have hMulMemIdentity_4 : D (x / y) = (D x - x / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -hDa
  have hDb' : D (1 / y) = -(1 / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -hDb
  set e2 := δ (1 / y) / (1 / y) + δ y / y with he2Impl
  set e3Impl := δ (x / y) / (x / y) - δ x / x + δ y / y with hExpIdentity_2
  have hidImpl : jjImpl D δ (1 / y) (x / y) =
      jjImpl D δ x y + e2 / 2 * subringIdentity D (x / y) + e3Impl / 2 * subringIdentity D y := by
    simp only [jjImpl, symbol, subringIdentity, he2Impl, hExpIdentity_2]
    rw [hMulMemIdentity_4, hDb']
    field_simp
    ring
  have b2Impl : w e2 ≤ w 2 := by
    have h1 := mulBoundInProof_346 w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e : e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [he2Impl]; ring
    rw [e]
    exact Valuation.map_sub_le w (mulOneOneMulLe_5 w δ hA) h1
  have b3Impl : w e3Impl ≤ w 2 := by
    have h1 := mulBoundInProof_346 w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e : e3Impl = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [hExpIdentity_2]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [hidImpl]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (mulBoundInProof_484 w _ _ (oneBound_415 w hMulMemLattice_2 e2 b2Impl)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mulBoundInProof_484 w _ _ (oneBound_415 w hMulMemLattice_2 e3Impl b3Impl)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem powLeM_6 (c X A B E M : Γ) (hX : X ≤ max A (max B E)) (hA : c * A ^ 7 ≤ M)
    (hB : c * B ^ 7 ≤ M) (hE : c * E ^ 7 ≤ M) : c * X ^ 7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE

theorem powEqMul_59 (a X N : Γ) (hN : N ≠ 0) (k m : ℕ) (hm : m = k + 1) :
    a * N ^ k * X / N ^ m = a / N * X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a * N ^ k * X * ((N ^ k)⁻¹ * N⁻¹) = N ^ k * (N ^ k)⁻¹ * (a * N⁻¹ * X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]

theorem powEqMul_91 (a X N : Γ) (hN : N ≠ 0) : a * N * X / N ^ 2 = a / N * X := by
  have h := powEqMul_59 a X N hN 1 2 rfl
  rwa [pow_one] at h

theorem unfoldSymbolEq_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (jjImpl D δ g h) = w (jjImpl D δ h g) := by
  have e : jjImpl D δ g h = - jjImpl D δ h g := by unfold jjImpl symbol; ring
  rw [e, Valuation.map_neg]

theorem powLeM_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (M : Γ) (hpp : ∀ i j, pp D w u i j ≤ M)
    (hjk : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l : Fin 4) (hij : i ≠ j) (hilImpl : i ≠ l)
    (hjl : j ≠ l) (hN : ∀ m, m ≠ i → w (u m) = maxCoordinateValuation w u) :
    w (u i) / maxCoordinateValuation w u * w (jjImpl D δ (u l / u j) (u i / u j)) ^ 7 ≤ M := by
  have inlInr : maxCoordinateValuation w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle : w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc : w (u i) / maxCoordinateValuation w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i) * (maxCoordinateValuation w u)⁻¹ ≤ maxCoordinateValuation w u * (maxCoordinateValuation w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ inlInr
  have hprodImpl : w (∏ k, u k) = w (u i) * maxCoordinateValuation w u ^ 3 := by
    have e : ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, maxCoordinateValuation w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have fixInProof_3 : ∀ p q, p ≠ q → w (u i) / maxCoordinateValuation w u * w (subringIdentity D (u p / u q)) ^ 7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp : p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), powEqMul_91 _ _ _ inlInr] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq : q = i
      · rw [hq] at h ⊢
        rw [mul_comm (maxCoordinateValuation w u) (w (u i)), powEqMul_91 _ _ _ inlInr] at h
        exact h
      · rw [hN q hq, ← pow_two (maxCoordinateValuation w u), mul_div_right_comm, div_self (pow_ne_zero 2 inlInr),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base : ∀ m a b d : Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / maxCoordinateValuation w u * w (jjImpl D δ (u a / u d) (u b / u d)) ^ 7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold matrixIdentityEqToP at h
    rw [leAntisymmUnfoldEq_2] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, hprodImpl,
      powEqMul_59 _ _ _ inlInr 3 4 rfl, ha, hb, hd] at h
    exact h
  have equivPerm : ∀ a b d : Fin 4, w (u i) / maxCoordinateValuation w u * w (jjImpl D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / maxCoordinateValuation w u * w (jjImpl D δ (u b / u d) (u a / u d)) ^ 7 ≤ M := by
    intro a b d h
    rwa [unfoldSymbolEq_17]
  have aevalIdentity_12 : ∀ a b d : Fin 4, a ≠ b → b ≠ d →
      w (u i) / maxCoordinateValuation w u * w (jjImpl D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / maxCoordinateValuation w u * w (jjImpl D δ (u d / u b) (u a / u b)) ^ 7 ≤ M := by
    intro a b d hab hbdImpl h
    have e := maxBound_190 D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact powLeM_6 _ _ _ _ _ _ e h (fixInProof_3 a b hab) (fixInProof_3 b d hbdImpl)
  clear hpp hjk hprodImpl hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hilImpl
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| equivPerm _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| equivPerm _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| equivPerm _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact equivPerm _ _ _ <| aevalIdentity_12 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact aevalIdentity_12 _ _ _ (by decide) (by decide) <| equivPerm _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)

theorem equivSumComp_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem maxLeB_2 {c B a b : Γ} (ha : c * a ^ 7 ≤ B) (hb : c * b ^ 7 ≤ B) :
    c * max a b ^ 7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem gamLtPow_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (dualInProof_80 : CenterInvariant) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1 : w (u 1) = maxCoordinateValuation w u) (hu2 : w (u 2) = maxCoordinateValuation w u) (hu3 : w (u 3) = maxCoordinateValuation w u)
    (hT2Impl : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (coefficientNormMvPolynomial : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 1 * (w ((∏ i, u i) * gam D u ^ 7) / maxCoordinateValuation w u ^ 4) < M ^ 2 := by
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hw0 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have hNpos : 0 < maxCoordinateValuation w u := hu1 ▸ hw0 _ (hNeInProof 1)
  have hMPos : 0 < M := zero_lt_iff.mpr hM
  have ha0 : w (u 0) ≤ maxCoordinateValuation w u := by
    unfold maxCoordinateValuation
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have hNi : ∀ m, m ≠ (0 : Fin 4) → w (u m) = maxCoordinateValuation w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have hjj : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (jjImpl D δ (u l / u 1) (u 0 / u 1)) ^ 7 ≤ M * maxCoordinateValuation w u := by
    intro l hAlgebraMapNeZero hl1Impl
    have h := powLeM_14 D w δ u hNeInProof h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm hAlgebraMapNeZero)
      (Ne.symm hl1Impl) hNi
    rwa [div_mul_eq_mul_div, div_le_iff₀ hNpos] at h
  have hom : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (subringIdentity D (u l / u 1)) ^ 7 ≤ M * maxCoordinateValuation w u := by
    intro l hAlgebraMapNeZero hl1Impl
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos hNpos 2), map_mul, map_mul, map_pow, hNi l hAlgebraMapNeZero, hu1] at h
    refine (mul_le_mul_iff_of_pos_right hNpos).mp ?_
    calc w (u 0) * w (subringIdentity D (u l / u 1)) ^ 7 * maxCoordinateValuation w u
        ≤ maxCoordinateValuation w u * w (subringIdentity D (u l / u 1)) ^ 7 * maxCoordinateValuation w u := by
          gcongr
      _ = maxCoordinateValuation w u * maxCoordinateValuation w u * w (subringIdentity D (u l / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * maxCoordinateValuation w u ^ 2 := h
      _ = M * maxCoordinateValuation w u * maxCoordinateValuation w u := by rw [pow_two, mul_assoc]
  have hSubringIdentityEqLam_2 : w (u 0) * w (subringIdentity D (u 0 / u 1)) ^ 7 ≤ M * maxCoordinateValuation w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos hNpos 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right hNpos).mp ?_
    calc w (u 0) * w (subringIdentity D (u 0 / u 1)) ^ 7 * maxCoordinateValuation w u
        = w (u 0) * maxCoordinateValuation w u * w (subringIdentity D (u 0 / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * maxCoordinateValuation w u ^ 2 := h
      _ = M * maxCoordinateValuation w u * maxCoordinateValuation w u := by rw [pow_two, mul_assoc]
  set m : Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (subringIdentity D (u 0 / u 1))) with hm
  have hmM : w (u 0) * m ^ 7 ≤ M * maxCoordinateValuation w u := by
    refine maxLeB_2 (maxLeB_2 ?_ ?_) hSubringIdentityEqLam_2
    · exact maxLeB_2 (hjj 3 (by decide) (by decide))
        (maxLeB_2 (hom 3 (by decide) (by decide)) hSubringIdentityEqLam_2)
    · exact maxLeB_2 (hjj 2 (by decide) (by decide))
        (maxLeB_2 (hom 2 (by decide) (by decide)) hSubringIdentityEqLam_2)
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s0 : σ 0 = 2 := by rw [hσ]; decide
  have s1 : σ 1 = 3 := by rw [hσ]; decide
  have s2 : σ 2 = 0 := by rw [hσ]; decide
  have s3Impl : σ 3 = 1 := by rw [hσ]; decide
  have hEquivIdentity_24 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0 : (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1 : (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2 : (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3 : (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, s3Impl]
  have hK := (dualInProof_80 K F D (u ∘ σ) (equivSumComp_15 D u hu σ) w δ q h2 hA hF
    (by rw [leAntisymmUnfoldEq_2, v3]; exact hu1)).2
  simp only [gam, v0, v1, v2, v3] at hK
  set A := prodMemF D δ q (u ∘ σ) with hAEqAdd
  set B := prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with hBdefImpl
  have hEquivIdentity_4 := hT2Impl σ s0
  rw [s0] at hEquivIdentity_4
  have hEquivIdentity_5 := coefficientNormMvPolynomial (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) hEquivIdentity_24
  have hc : u ∘ ⇑(σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, hEquivIdentity_24] at hEquivIdentity_5
  set K0 := u 3 ^ 2 * A + u 2 ^ 2 * B -
    u 2 * u 3 * subringIdentity D (u 0 / u 1) * (subringIdentity D (u 2 / u 3) + subringIdentity D (u 0 / u 1)) with hK0
  have hS : w K0 ≤ w 2 * (maxCoordinateValuation w u * m) ^ 2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := subringIdentity D (u 0 / u 1) * gam D u with hT
  have hTe : T = u 3 * (A / u 2) + u 2 * (B / u 3) - K0 / (u 2 * u 3) := by
    rw [hT, hK0, gam]
    field_simp [hNeInProof 2, hNeInProof 3]
    ring
  have hTleImpl : w T ≤
      max (max (w (u 3 * (A / u 2))) (w (u 2 * (B / u 3)))) (w (K0 / (u 2 * u 3))) := by
    rw [hTe]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos hNpos 2) (pow_pos hNpos 4)), ← map_mul]
  have hZImpl : u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7 * ((∏ i, u i) * gam D u ^ 7) = C * T ^ 7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [hZImpl]
  have hY : ∀ Y, w T ≤ w Y → w (C * Y ^ 7) < M ^ 2 * (maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 4) →
      w (C * T ^ 7) < M ^ 2 * (maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T ^ 7), map_mul w C (Y ^ 7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have hPowEqLeTrans_9 : maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u ^ 6 := by rw [← pow_add]
  rw [hPowEqLeTrans_9] at hY ⊢
  rcases le_max_iff.mp hTleImpl with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e : C * (u 3 * (A / u 2)) ^ 7 = (∏ i, u i) ^ 2 * (A / u 2) ^ 7 / u 2 * u 3 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [hNeInProof 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos hNpos 6)).mpr hEquivIdentity_4
    · refine hY _ h ?_
      have e : C * (u 2 * (B / u 3)) ^ 7 = (∏ i, u i) ^ 2 * (B / u 3) ^ 7 / u 3 * u 2 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [hNeInProof 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos hNpos 6)).mpr hEquivIdentity_5
  · refine hY _ h ?_
    have e : C * (K0 / (u 2 * u 3)) ^ 7 * (u 2 ^ 6 * u 3 ^ 6) = u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7 := by
      rw [hC]
      field_simp [hNeInProof 2, hNeInProof 3]
    have hw : w (u 2 ^ 6 * u 3 ^ 6) = maxCoordinateValuation w u ^ 6 * maxCoordinateValuation w u ^ 6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C * (K0 / (u 2 * u 3)) ^ 7) * (maxCoordinateValuation w u ^ 6 * maxCoordinateValuation w u ^ 6) =
        w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos hNpos 6) (pow_pos hNpos 6))).mp ?_
    rw [e']
    have h7 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) = w (u 0) ^ 2 * maxCoordinateValuation w u ^ 2 * w K0 ^ 7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0) ^ 2 * maxCoordinateValuation w u ^ 2 * (w 2 * (maxCoordinateValuation w u * m) ^ 2) ^ 7 := by
          gcongr
      _ = w 2 ^ 7 * ((w (u 0) * m ^ 7) ^ 2 * maxCoordinateValuation w u ^ 16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show maxCoordinateValuation w u ^ 16 = maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ (2 * 7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2 ^ 7 * ((M * maxCoordinateValuation w u) ^ 2 * maxCoordinateValuation w u ^ 16) := by
          gcongr
      _ < (M * maxCoordinateValuation w u) ^ 2 * maxCoordinateValuation w u ^ 16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos hMPos hNpos) 2)
            (pow_pos hNpos 16)) h7
      _ = M ^ 2 * maxCoordinateValuation w u ^ 6 * (maxCoordinateValuation w u ^ 6 * maxCoordinateValuation w u ^ 6) := by
          have e1 : (M * maxCoordinateValuation w u) ^ 2 * maxCoordinateValuation w u ^ 16 = M ^ 2 * maxCoordinateValuation w u ^ 18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2 : M ^ 2 * maxCoordinateValuation w u ^ 6 * (maxCoordinateValuation w u ^ 6 * maxCoordinateValuation w u ^ 6) = M ^ 2 * maxCoordinateValuation w u ^ 18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]

theorem equivSumComp_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (τ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem prodIdentity_198 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (ρ : Equiv.Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ ρ) =
      w ((∏ i, u i) * jjImpl D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3)) ^ 7) / maxCoordinateValuation w u ^ 4 := by
  unfold matrixIdentityEqToP
  rw [leAntisymmUnfoldEq_2, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl

theorem subringIdentityBound_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c e : Fin 4)
    (hP : ∏ i, u i = u a * u b * (u c * u e)) :
    w ((∏ i, u i) * subringIdentity D (u a / u b) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ pp D w u a b := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2 by rw [← pow_add],
    show u a * u b * (u c * u e) * subringIdentity D (u a / u b) ^ 7 =
      u a * u b * subringIdentity D (u a / u b) ^ 7 * (u c * u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)

theorem powIdentity_645 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (P : F) (N : Γ) (g h : F) :
    w (P * jjImpl D δ g h ^ 7) / N = w (P * jjImpl D δ h g ^ 7) / N := by
  have e : jjImpl D δ g h = -jjImpl D δ h g := by
    unfold jjImpl symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]

theorem powLeM_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (P : F) (N M : Γ) (a b c : Fin 4)
    (h1 : w (P * jjImpl D δ (u a / u c) (u b / u c) ^ 7) / N ≤ M)
    (h3 : w (P * subringIdentity D (u a / u b) ^ 7) / N ≤ M) (h4 : w (P * subringIdentity D (u b / u c) ^ 7) / N ≤ M) :
    w (P * jjImpl D δ (u c / u b) (u a / u b) ^ 7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := maxBound_190 D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key : ∀ z : F, w (jjImpl D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P * jjImpl D δ (1 / (u b / u c)) (u a / u c / (u b / u c)) ^ 7) / N ≤
        w (P * z ^ 7) / N := by
    intro z hz
    have hmono : ∀ A B : Γ, A ≤ B → w P * A ^ 7 / N ≤ w P * B ^ 7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4

theorem gamLtPow {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (dualInProof_80 : CenterInvariant) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0 : w (u 0) = maxCoordinateValuation w u) (hu2 : w (u 2) = maxCoordinateValuation w u) (hu3 : w (u 3) = maxCoordinateValuation w u)
    (hT2Impl : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (coefficientNormMvPolynomial : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 1 0 * (w ((∏ i, u i) * gam D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 7) /
      maxCoordinateValuation w u ^ 4) < M ^ 2 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hτ
  have e0 : τ 0 = 1 := by rw [hτ]; decide
  have e1 : τ 1 = 0 := by rw [hτ]; decide
  have e2 : τ 2 = 3 := by rw [hτ]; decide
  have e3Impl : τ 3 = 2 := by rw [hτ]; decide
  have hNeInProof := hu.ne
  have hP : ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN : maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := leAntisymmUnfoldEq_2 w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have ModelSpecCondition : ∀ a b c e : Fin 4, ∏ i, u i = u a * u b * (u c * u e) →
      w ((∏ i, u i) * subringIdentity D (u a / u b) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M := fun a b c e h =>
    (subringIdentityBound_32 D w u hNeInProof a b c e h).trans (hpp a b)
  have mvPolynomialInProof : w ((∏ i, u i) * jjImpl D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M := by
    have := hjk 0
    rw [prodIdentity_198] at this
    exact this
  have k1Impl : w ((∏ i, u i) * jjImpl D δ (u 0 / u 3) (u 2 / u 3) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M := by
    have := hjk 1
    rw [prodIdentity_198] at this
    exact this
  have k2Impl : w ((∏ i, u i) * jjImpl D δ (u 0 / u 3) (u 1 / u 3) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M := by
    have := hjk 2
    rw [prodIdentity_198, powIdentity_645] at this
    exact this
  have k3 : w ((∏ i, u i) * jjImpl D δ (u 1 / u 0) (u 2 / u 0) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M := by
    have := hjk 3
    rw [prodIdentity_198] at this
    exact this
  have hEquivEqBy_2 : ∀ k, matrixIdentityEqToP D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ * Equiv.swap 0 k) from rfl, prodIdentity_198]
    fin_cases k
    · show w ((∏ i, u i) * jjImpl D δ (u 0 / u 2) (u 3 / u 2) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M
      rw [powIdentity_645]
      exact powLeM_16 D w δ h2 hA u hNeInProof _ _ M 0 2 3 k1Impl
        (ModelSpecCondition 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (ModelSpecCondition 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * jjImpl D δ (u 1 / u 2) (u 3 / u 2) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M
      rw [powIdentity_645]
      exact powLeM_16 D w δ h2 hA u hNeInProof _ _ M 1 2 3 mvPolynomialInProof
        (ModelSpecCondition 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (ModelSpecCondition 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * jjImpl D δ (u 0 / u 2) (u 1 / u 2) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M
      exact powLeM_16 D w δ h2 hA u hNeInProof _ _ M 1 2 0 k3
        (ModelSpecCondition 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (ModelSpecCondition 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * jjImpl D δ (u 0 / u 1) (u 3 / u 1) ^ 7) / maxCoordinateValuation w u ^ 4 ≤ M
      rw [powIdentity_645]
      exact powLeM_16 D w δ h2 hA u hNeInProof _ _ M 0 1 3 k2Impl
        (ModelSpecCondition 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (ModelSpecCondition 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have hEquivIdentity_4 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (prodMemF D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := coefficientNormMvPolynomial (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have hEquivIdentity_5 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (prodMemF D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := hT2Impl (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e3Impl])
    rw [hP]
    exact this
  have hv1 : w ((u ∘ τ) 1) = maxCoordinateValuation w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have hv2Impl : w ((u ∘ τ) 2) = maxCoordinateValuation w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have hOneIdentity_14 : w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e3Impl]; exact hu2
  have f := gamLtPow_2 D (u ∘ τ) (equivSumComp_13 D u hu τ) w δ q h2 hA hF dualInProof_80 M hM hpp' hEquivEqBy_2 hv1 hv2Impl
    hOneIdentity_14 hEquivIdentity_4 hEquivIdentity_5
  have hp : pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f

theorem subringIdentityIdentity_170 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem equivSumComp_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem prodEqPow_8 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (hN : ∀ i, w (u i) = maxCoordinateValuation w u) (k : Fin 4) (E : F) :
    w ((∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k) = w E ^ 7 := by
  have hk0Impl : w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1 : ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self hk0Impl]
  have h2 : (∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k = E ^ 7 * (∏ i, (u i / u k)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]

theorem maxLeC_4 (a b c : Γ) (ha : a ^ 7 ≤ c) (hb : b ^ 7 ≤ c) : max a b ^ 7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem gamEqPow {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (dualInProof_80 : CenterInvariant) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN : ∀ i, w (u i) = maxCoordinateValuation w u)
    (coefficientNormInProof : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) = M ^ 2)
    (hT2Impl : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 3 * (w ((∏ i, u i) * gam D u ^ 7) / maxCoordinateValuation w u ^ 4) = M ^ 2 := by
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have inlInr : maxCoordinateValuation w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (hNeInProof 0)
  have hM0Impl : 0 < M := zero_lt_iff.2 hM
  have hSubringIdentityIdentity_29 : ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 inlInr)
  have hom : ∀ i j, w (subringIdentity D (u i / u j)) ^ 7 ≤ M := fun i j => by rw [← hSubringIdentityIdentity_29]; exact hpp i j
  have hjj : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → w (jjImpl D δ (u l / u 3) (u 0 / u 3)) ^ 7 ≤ M := by
    intro l hAlgebraMapNeZero realInProof_36
    have := powLeM_14 D w δ u hNeInProof h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm hAlgebraMapNeZero) (Ne.symm realInProof_36)
      (fun m _ => hN m)
    rwa [hN 0, div_self inlInr, one_mul] at this
  have heightLeFinrank : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3) ^ 7 ≤ M :=
    fun l hAlgebraMapNeZero realInProof_36 => maxLeC_4 _ _ _ (hjj l hAlgebraMapNeZero realInProof_36) (maxLeC_4 _ _ _ (hom _ _) (hom _ _))
  have hs0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have hs2Impl : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have hEquivIdentity : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have ht0Impl : (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (dualInProof_80 K F D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)))
    (equivSumComp_4 D u hu _) w δ q h2 hA hF (by rw [leAntisymmUnfoldEq_2]; exact hN _)).2
  have hMulBound_26 := coefficientNormInProof (Equiv.swap 0 1 * Equiv.swap 1 2) hs0
  have hEquivIdentity_4 := hT2Impl (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) ht0Impl
  rw [hs0, prodEqPow_8 w u hNeInProof hN] at hMulBound_26
  rw [ht0Impl, prodEqPow_8 w u hNeInProof hN] at hEquivIdentity_4
  have e2 : prodMemF D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      prodMemF D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at hEquivIdentity_4
  simp only [Function.comp_apply, hs0, hs1, hs2Impl, hEquivIdentity, gam] at hK
  generalize prodMemF D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) = A1 at hK hMulBound_26
  generalize prodMemF D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK hEquivIdentity_4
  have hT : max (max (w (u 2) * size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1) * size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3 * subringIdentity D (u 0 / u 3))) ^ 7 ≤
      maxCoordinateValuation w u ^ 7 * M := by
    refine maxLeC_4 _ _ _ (maxLeC_4 _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (heightLeFinrank 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (heightLeFinrank 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have hw2Impl : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM : 0 < maxCoordinateValuation w u ^ 7 * M := mul_pos (pow_pos (zero_lt_iff.2 inlInr) 7) hM0Impl
  have hX : w (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
      u 1 * u 2 * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3))) <
      maxCoordinateValuation w u ^ 2 * w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2 ^ 7 * (maxCoordinateValuation w u ^ 7 * M) ^ 2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (maxCoordinateValuation w u ^ 7 * M) ^ 2 := mul_lt_of_lt_one_left (pow_pos hNM 2) hw2Impl
      _ = (maxCoordinateValuation w u ^ 2 * w A1) ^ 7 := by rw [mul_pow, mul_pow, hMulBound_26, ← pow_mul, ← pow_mul]
  have hPowEqHBdef : w (u 1 ^ 2 * A2) < maxCoordinateValuation w u ^ 2 * w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (hMulBound_26 ▸ hEquivIdentity_4))
      (pow_pos (zero_lt_iff.2 inlInr) 2)
  have hsplit : u 1 * u 2 * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) =
      u 2 ^ 2 * A1 + (u 1 ^ 2 * A2 - (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
        u 1 * u 2 * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)))) := by ring
  have hMvPolynomialGt := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at hMvPolynomialGt
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w hPowEqHBdef hX
  simp only [map_mul, map_pow, hN] at hMvPolynomialGt
  rw [← sq, mul_assoc] at hMvPolynomialGt
  have subringIdentity_58 : w (subringIdentity D (u 0 / u 3)) * w (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 inlInr) hMvPolynomialGt
  have hSubringIdentityEqPow : w (subringIdentity D (u 0 / u 3)) ^ 7 * w (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) ^ 7 = M ^ 2 := by
    rw [← mul_pow, subringIdentity_58, hMulBound_26]
  have hg' : M ≤ w (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) ^ 7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt hM0Impl)
    rw [hSubringIdentityEqPow, ← sq] at this
    exact lt_irrefl _ this
  have hgam : gam D u = (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) - 2 * subringIdentity D (u 1 / u 2) := by
    unfold gam
    rw [subringIdentityIdentity_170 D _ _ (hNeInProof 0) (hNeInProof 1), subringIdentityIdentity_170 D _ _ (hNeInProof 2) (hNeInProof 3),
      subringIdentityIdentity_170 D _ _ (hNeInProof 1) (hNeInProof 2), subringIdentityIdentity_170 D _ _ (hNeInProof 0) (hNeInProof 3)]
    ring
  have finsuppSingle_53 : w (2 * subringIdentity D (u 1 / u 2)) < w (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left hM0Impl hw2Impl)
  have hMem_25 : w (gam D u) = w (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) := by
    rw [hgam]; exact Valuation.map_sub_eq_of_lt_left w finsuppSingle_53
  have hP : w (∏ i, u i) = maxCoordinateValuation w u ^ 4 := by
    rw [map_prod]; simp [hN]
  rw [hSubringIdentityIdentity_29 0 3, map_mul, map_pow, hP, hMem_25, mul_div_cancel_left₀ _ (pow_ne_zero 4 inlInr)]
  exact hSubringIdentityEqPow

theorem subringIdentityStrictBound_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hN : ∀ i, w (u i) = maxCoordinateValuation w u) (hu : ∀ i, u i ≠ 0)
    (G : Γ) (h : pp D w u 0 1 * G < pp D w u 0 3 * G) :
    w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 0 / u 3)) := by
  have hn : maxCoordinateValuation w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key : ∀ j, pp D w u 0 j = w (subringIdentity D (u 0 / u j)) ^ 7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show maxCoordinateValuation w u * maxCoordinateValuation w u * w (subringIdentity D (u 0 / u j)) ^ 7 =
        w (subringIdentity D (u 0 / u j)) ^ 7 * maxCoordinateValuation w u ^ 2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'

end MulLtMulIffOfPosRightHppTheory

theorem prodUnivFour : LocValCondition_3 := by
  intro hLoc K F _ _ _ _ _ D u hu w δ q hw2Impl hA hF hZImpl tendstoGtAtTop r1 hMulEqNorm prodUnivFour_3
  obtain ⟨⟨_, _, dualInProof_80, _⟩, hSubMembership, _, hNu, _, _⟩ := hLoc
  have hLogBound := MulLtMulIffOfPosRightHppTheory.notNonnegativeUnfold D w u hZImpl
  obtain ⟨hM, hB⟩ := MulLtMulIffOfPosRightHppTheory.prodLtMaxUniv D u hu w δ q hw2Impl hA hF hNu hSubMembership hZImpl
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep : maxWronskianRatio D w u ≤ MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u := le_max_left _ _
  have hpp : ∀ i j, pp D w u i j ≤ MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have hNoetherian := MulLtMulIffOfPosRightHppTheory.leAntisymmUnfoldEq_2 w u
  have ty1 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) = maxCoordinateValuation w u →
      GamEquivCondition D w δ q (u ∘ σ) (prodMemF D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => hLogBound (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inl ⟨by rw [hNoetherian]; exact h, rfl⟩⟩
  have lo : ∀ k : Fin 4, w (u k) = maxCoordinateValuation w u → ¬ SubmoduleGenCondition D w δ q u k → ∀ σ : Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i) ^ 2 * (prodMemF D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u ^ 2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have hAlgebraMapEqBy_35 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) < maxCoordinateValuation w u → w (u (σ 2)) = maxCoordinateValuation w u →
      w (u (σ 3)) = maxCoordinateValuation w u → SubmoduleGenCondition D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u ∧
        w ((∏ i, u i) * gam D (u ∘ σ) ^ 7) / maxCoordinateValuation w u ^ 4 = MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs : GamEquivCondition D w δ q (u ∘ σ) ((u ∘ σ) 0 * prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => hLogBound (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inr ⟨by rw [hNoetherian]; exact h0,
        by rw [hNoetherian]; exact h2, by rw [hNoetherian]; exact h3, rfl⟩⟩
    have e2 : (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have hEImpl := (hB (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) _ (ty1 (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) (by rw [e2]; exact h2))).1
    rw [e2] at hEImpl
    exact MulLtMulIffOfPosRightHppTheory.gamIdentity_47 D w δ q u hNeInProof _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) hEImpl
  have hValuePos_12 : ∀ σ : Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have factorialBound : ∀ k : Fin 4, w (u k) < maxCoordinateValuation w u → SubmoduleGenCondition D w δ q u k → ∀ j, j ≠ k → w (u j) = maxCoordinateValuation w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, hnuImpl⟩ := hr
    subst hσ
    have hr' : SubmoduleGenCondition D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, hnuImpl⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (hLogBound σ)
    · rw [hNoetherian] at h1; exact absurd h1 hk.ne
    · rw [hNoetherian] at h2 h3
      have hp := (hAlgebraMapEqBy_35 σ hk h2 h3 hr').1
      have h1 : w (u (σ 1)) = maxCoordinateValuation w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := MulLtMulIffOfPosRightHppTheory.inlInrNotLtOfGeLt D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases hValuePos_12 σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0 : w (u 0) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := factorialBound 0 h0 tendstoGtAtTop
    have p := hAlgebraMapEqBy_35 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) tendstoGtAtTop
    have p1 : pp D w u 0 1 = MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u := p.1
    have p2 : w ((∏ i, u i) * gam D u ^ 7) / maxCoordinateValuation w u ^ 4 = MulLtMulIffOfPosRightHppTheory.maxUniv_3 D w δ u := p.2
    have f := MulLtMulIffOfPosRightHppTheory.gamLtPow_2 D u hu w δ q hw2Impl hA hF dualInProof_80 _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) hMulEqNorm) (lo 3 (hb 3 (by decide)) prodUnivFour_3)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1 : w (u 1) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := factorialBound 1 h1 r1
    have t0 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have t3Impl : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := hAlgebraMapEqBy_35 (Equiv.swap 0 1 * Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [t3Impl]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := MulLtMulIffOfPosRightHppTheory.gamLtPow D u hu w δ q hw2Impl hA hF dualInProof_80 _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) hMulEqNorm) (lo 3 (hb 3 (by decide)) prodUnivFour_3)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN : ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := MulLtMulIffOfPosRightHppTheory.gamLtPow_2 D u hu w δ q hw2Impl hA hF dualInProof_80 _ hM hpp hjk hu1 hu2 hu3 (lo 2 hu2 hMulEqNorm)
    (lo 3 hu3 prodUnivFour_3)
  have h := MulLtMulIffOfPosRightHppTheory.gamEqPow D u hu w δ q hw2Impl hA hF dualInProof_80 _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 hMulEqNorm)
  exact MulLtMulIffOfPosRightHppTheory.subringIdentityStrictBound_7 D w u hN hNeInProof _ (by rw [h]; exact f)

end Arithmetic.LevelSeven
