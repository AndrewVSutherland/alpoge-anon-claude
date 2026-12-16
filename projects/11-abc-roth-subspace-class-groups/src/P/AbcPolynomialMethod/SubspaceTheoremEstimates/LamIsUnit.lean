import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ArithmeticRothCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa32
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open _root_.NumberField Matrix NormedAddCommGroupInnerProduct_5

namespace NormedAddCommGroupInnerProduct_5

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem expBound_20 (A : EvenAevalIdentityValuationData K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ infinitePlaceExp A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem valueNonneg_182 (A : EvenAevalIdentityValuationData K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ infinitePlaceExp A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem lamBound_43 {A : EvenAevalIdentityValuationData K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : LinearIndependentLamCondition A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ maximalIdealMembership x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem matrixPolyLeMin (A : EvenAevalIdentityValuationData K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : LinearIndependentLamCondition A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, ArithmeticRothCondition_30 (matrixPoly A b w) (fun l => embeddingInProof_3 w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ weierstrassPIdentity A a ∧ g l - x l ∈ isIntegralInProof_34 x l.val ∧
      ∀ w i, ‖(matrixPoly A b w *ᵥ embeddingInProof_3 w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have hLamNonneg_2 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact valueNonneg_182 A b _
  have mulLeAdd : ∀ w r l, ‖(matrixPoly A b w *ᵥ embeddingInProof_3 w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [matrixPolyEqExp, (hx.2 l).2.1]; exact expBound_20 A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have hq1Impl : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ weierstrassPIdentity A a ∧ G l - x l ∈ isIntegralInProof_34 x l.val ∧
      ∀ w i, ‖(matrixPoly A b w *ᵥ embeddingInProof_3 w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have aevalElim_16 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (matrixPoly A b w *ᵥ
            (embeddingInProof_3 w (x J) + ∑ l, τ l • embeddingInProof_3 w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(matrixPoly A b w *ᵥ (embeddingInProof_3 w (x J) + ∑ l, τ l • embeddingInProof_3 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, hlowImpl, hbdImpl⟩ := aevalIdentity_30 (isUnitMatrixPoly A b w (hA w))
          (linearIndependentGtEmbedding hx.1 w) (hπ w) J (hLamNonneg_2 J) (fun r => mulLeAdd w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then embeddingInProof_3 w (G l) else embeddingInProof_3 w (x l) := ⟨_, fun _ => rfl⟩
        have htriImpl : ∀ l : Fin n,
            Y l - embeddingInProof_3 w (x l) ∈ submoduleInProof_282 (fun l => embeddingInProof_3 w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, ht0Impl, ht⟩ := (hG l hl).2.1
            rw [← embeddingIdentity, ht, embeddingIdentity_2]
            exact sumMemSubmodule_4 _ _ fun i hi => by rw [ht0Impl i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, inlInProof_57, hτ⟩ :=
          sumIdentity_143 (submoduleBound_23 _ Y htriImpl j hu)
        have inrInProof_39 : ∑ l, τ l • Y l = ∑ l, τ l • embeddingInProof_3 w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [inlInProof_57 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, inlInProof_57, ?_, ?_⟩
        · rw [← inrInProof_39, ← hτ]; exact hlowImpl
        · rw [← inrInProof_39, ← hτ]; exact hbdImpl
      choose τ inlInProof_57 hsintInProof_3 hsintInProof using aevalElim_16
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have hIsReal : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint hsintInProof_2 using fun l => hcov (ξ l) (hIsReal l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have hIsIntegralIdentity_33 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have hFinitePlaceIdentity_2 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have aevalInProof_80 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact hsintInProof_2 l w
        · have hValueNeZero_17 : ξ l w = 0 := by
            rw [hξ, inlInProof_57 w l (not_lt.mp hl)]; simp
          rw [hFinitePlaceIdentity_2 l (not_lt.mp hl), hValueNeZero_17, map_zero, sub_zero, norm_zero]; exact hE
      have hGj : ∀ l : Fin n, l.val < j → G l ∈ isIntegralInProof_34 x j := fun l hl => by
        have h1 := isIntegralInclusion (show l.val + 1 ≤ j by omega) (isIntegralMembership_3 x l)
        have h2 := isIntegralInclusion (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using addMemIsIntegral h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have hByIdentity_31 : g ∈ weierstrassPIdentity A a := by
        refine addMembership_9 (hx.2 J).1 (sumMembership_20 _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact imageMembership (hIsIntegralIdentity_33 l) (hG l hl).1
        · rw [hFinitePlaceIdentity_2 l (not_lt.mp hl), zero_smul]; exact isIntegralZeroMulVecZeroMem A a
      have hIsIntegralEqBy_21 : g - x J ∈ isIntegralInProof_34 x j := by
        rw [hg, add_sub_cancel_left]
        refine sumMemIsIntegral _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact isIntegralMembership_2 (hIsIntegralIdentity_33 l) (hGj l hl)
        · rw [hFinitePlaceIdentity_2 l (not_lt.mp hl), zero_smul]; exact isIntegralMembership x j
      have hMatrixPolyBound : ∀ w i, ‖(matrixPoly A b w *ᵥ embeddingInProof_3 w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := matrixPoly A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (hLamNonneg_2 i) (hLamNonneg_2 J)
        obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [hBdefImpl]; positivity
        have hy : ‖(M *ᵥ (embeddingInProof_3 w (x J) + ∑ l, ξ l w • embeddingInProof_3 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (embeddingInProof_3 w (x J) + ∑ l, ξ l w • embeddingInProof_3 w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (embeddingInProof_3 w (x J) + ∑ l, τ w l • embeddingInProof_3 w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have hreImpl := sumIdentity_172 (M := M) (Y := embeddingInProof_3 w (x J))
                (V := fun l => embeddingInProof_3 w (G l)) (τ w) (matrixPolyEqZero A b hw)
                (fun k => embeddingEqZero hw _) (fun l k => embeddingEqZero hw _) (π w i)
              beta_reduce at hreImpl
              rw [hreImpl, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [hsintInProof_3 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              lamBound_43 hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact hsintInProof w i
        have hsplit : embeddingInProof_3 w g = (embeddingInProof_3 w (x J) + ∑ l, ξ l w • embeddingInProof_3 w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • embeddingInProof_3 w (G l) := by
          rw [hg, embeddingIdentity_3, embeddingIdentity_2]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have hErrBound : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embeddingInProof_3 w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (aevalInProof_80 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← hBdefImpl]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (lamBound_43 hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [hFinitePlaceIdentity_2 l (not_lt.mp hl), map_zero, zero_sub, hξ, inlInProof_57 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (embeddingInProof_3 w (x J) + ∑ l, ξ l w • embeddingInProof_3 w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embeddingInProof_3 w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => hErrBound l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [hBdefImpl]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ hq1Impl)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [hBdefImpl, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases hLamEqDivEqMulInv : l = J
      · subst hLamEqDivEqMulInv
        rw [Function.update_self]
        exact ⟨hByIdentity_31, hIsIntegralEqBy_21, hMatrixPolyBound⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => hLamEqDivEqMulInv (Fin.ext h)
          omega
        rw [Function.update_of_ne hLamEqDivEqMulInv]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (hLamNonneg_2 i) (hLamNonneg_2 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1Impl (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end NormedAddCommGroupInnerProduct_5

namespace NormedAddCommGroupInnerProduct_5

theorem discrBound (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem expBound_95 (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (kappa33 C n R d * logDiscr_5 K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (discrBound K)
  have hs1 : 1 ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  have hs2Impl : 1 + Real.log |(discr K : ℝ)| ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  obtain ⟨D, denInProof_12⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← denInProof_12] at hD hs2Impl ⊢
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← hBallIdentity_2]
  have hE1 : 1 ≤ E := by rw [hBallIdentity_2]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← hBallIdentity_2]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [kappa33]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * logDiscr_5 K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * logDiscr_5 K h₁ :=
        mul_le_mul_of_nonneg_left hs2Impl (by positivity)
      nlinarith [a1, a2]

end NormedAddCommGroupInnerProduct_5

theorem lamIsUnit {C : ℕ → ℕ} (hP : MatrixEquivCondition_2) (hC :
    NumberFieldFinrankCondition_189 C) :
    NumberFieldFinrankCondition_38 (kappa33 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hF a b x lam hx
  have hA : ∀ w, IsUnit ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (matrixPoly (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) b w) (fun l => embeddingInProof_3 w (x l))
  obtain ⟨g, hg⟩ := matrixPolyLeMin (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, ht0Impl, hteqImpl⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => ht0Impl i (Fin.le_def.mp hi), by rw [← hteqImpl]; abel⟩
  · rw [← matrixPolyEqExp]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact expBound_95 C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact valueNonneg_182 _ _ _
    · rw [(hx.2 j).2.1]; exact valueNonneg_182 _ _ _

end ExplicitBounds.SubspaceTheorem
