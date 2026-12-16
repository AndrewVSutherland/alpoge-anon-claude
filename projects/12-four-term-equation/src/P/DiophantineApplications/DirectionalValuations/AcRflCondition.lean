import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical


namespace PowLeftMonoUnivMapEquivToEmbeddingTheory

theorem valueNeZero_344 {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (hvImpl : ∀ k, v k ≠ 0) : maxCoordinateValuation w v ≠ 0 := by
  have hle : w (v 0) ≤ maxCoordinateValuation w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (hvImpl 0)) (le_antisymm hle zero_le)

theorem valueNeZero_351 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : maxCoordinateValuation w v ≠ 0) :
    maxWronskianRatio D w v ≠ 0 := by
  have hom : subringIdentity D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem maxNonnegativeNeZero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (hvImpl : ∀ k, v k ≠ 0) (h01Impl : v 0 + v 1 ≠ 0) (he : maxWronskianRatio D w v ≠ 0) : maxNonnegative_2 D w δ v ≠ 0 := by
  have hn := valueNeZero_344 w v hvImpl
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (hvImpl k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have hscImpl : smallerPairValuationRatio w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr h01Impl) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ hscImpl))
  have hle : ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7 ≤ maxNonnegative_2 D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem maxNonnegativeIdentity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u)
    (hB : ∀ i j : Fin 3, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u → pairedWronskianRatio D w (toFunInvFun j u) < maxWronskianRatio D w u → i = j) :
    dEqAdd D w δ u ≠ 0 ∧ (pairedWronskianRatio D w u < maxWronskianRatio D w u → dEqAdd D w δ u = maxNonnegative_2 D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
  have hNeInProof := hu.ne
  have hu0 := valueNeZero_344 w u hNeInProof
  have hep : maxWronskianRatio D w u ≠ 0 := valueNeZero_351 D w u i j (hNeInProof i) (hNeInProof j) hij hu0
  have t0 : toFunInvFun 0 u = u := by
    funext k
    simp [toFunInvFun]
  refine ⟨?_, ?_⟩
  · unfold dEqAdd
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, toFunInvFun c u (σ k) = u k := by
        intro k
        simp [toFunInvFun, σ]
      have hvImpl : ∀ k, toFunInvFun c u k ≠ 0 := fun k => by
        simp only [toFunInvFun, Function.comp_apply]
        exact hNeInProof _
      have h0 : toFunInvFun c u 0 = u 0 := by
        simp only [toFunInvFun, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : toFunInvFun c u 1 = u c.succ := by
        simp only [toFunInvFun, Function.comp_apply, Equiv.swap_apply_left]
      have h01Impl : toFunInvFun c u 0 + toFunInvFun c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have logHeightLeFinrank : maxWronskianRatio D w (toFunInvFun c u) ≠ 0 := by
        apply valueNeZero_351 D w (toFunInvFun c u) (σ i) (σ j) (hvImpl _) (hvImpl _)
        · rw [hσ, hσ]
          exact hij
        · exact valueNeZero_344 w _ hvImpl
      exact maxNonnegativeNeZero D w δ (toFunInvFun c u) hvImpl h01Impl logHeightLeFinrank
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have hn0Impl : pairedWronskianRatio D w (toFunInvFun 0 u) < maxWronskianRatio D w u := by
      rw [t0]
      exact hn
    have hz : NonnegativeMaxNonnegativeCondition D w u := ⟨0, hn0Impl⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec hn0Impl
    unfold dEqAdd
    split_ifs
    rw [hc, t0]

theorem subringIdentityIdentity_134 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem unfoldConvRhsEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem unfoldEqInProof_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [unfoldConvRhsEq]
  rfl

theorem subringIdentityIdentity_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7) / maxCoordinateValuation w u ^ 2 := by
  unfold pp
  rw [subringIdentityIdentity_134 D _ _ hi hj]

theorem subringIdentityValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [subringIdentityIdentity_136 D w u i j hi hj, subringIdentityIdentity_136 D w u j i hj hi]
  congr 1
  rw [show u j * u i * (subringIdentity D (u j) - subringIdentity D (u i)) ^ 7 =
    -(u i * u j * (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem valueEqZero_1178 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, subringIdentity, div_self hi]

theorem submoduleZeroLtIff (submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition hAddNeOff hMapDivIdentity_11 submoduleInProof_700 mvPolynomialBound_5 hSubringIdentityEqBy : Γ)
    (h0 : submoduleInProof_24 ≠ 0) (h3 : InlIdentityReprCondition ≠ 0)
    (t1 : submoduleInProof_700 ≤ max hAddNeOff mvPolynomialBound_5) (t2 : submoduleInProof_700 ≤ max hMapDivIdentity_11 hSubringIdentityEqBy)
    (s3Impl : submoduleInProof_24 * submoduleInProof_700 ≤ max (uniformPointsIffValuationSubring * mvPolynomialBound_5) (IsOpenConvexCondition * hSubringIdentityEqBy)) (s0 : InlIdentityReprCondition * submoduleInProof_700 ≤ max (uniformPointsIffValuationSubring * hAddNeOff) (IsOpenConvexCondition * hMapDivIdentity_11))
    (h01Impl : submoduleInProof_24 * uniformPointsIffValuationSubring * hAddNeOff ^ 7 < submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) (hAddSubgroupBound : submoduleInProof_24 * IsOpenConvexCondition * hMapDivIdentity_11 ^ 7 < submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7)
    (h13 : uniformPointsIffValuationSubring * InlIdentityReprCondition * mvPolynomialBound_5 ^ 7 < submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) (h23 : IsOpenConvexCondition * InlIdentityReprCondition * hSubringIdentityEqBy ^ 7 < submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) :
    False := by
  have p0 : 0 < submoduleInProof_24 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have p3Impl : 0 < InlIdentityReprCondition ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : uniformPointsIffValuationSubring < InlIdentityReprCondition ∨ uniformPointsIffValuationSubring < submoduleInProof_24 := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd h01Impl (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : IsOpenConvexCondition < InlIdentityReprCondition ∨ IsOpenConvexCondition < submoduleInProof_24 := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd hAddSubgroupBound (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : submoduleInProof_24 < uniformPointsIffValuationSubring ∨ submoduleInProof_24 < IsOpenConvexCondition := by
    rcases le_max_iff.mp s3Impl with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc submoduleInProof_24 ^ 6 * (submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) = InlIdentityReprCondition * (submoduleInProof_24 * submoduleInProof_700) ^ 7 := by
            rw [mul_pow, pow_succ submoduleInProof_24 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ InlIdentityReprCondition * (uniformPointsIffValuationSubring * mvPolynomialBound_5) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = uniformPointsIffValuationSubring ^ 6 * (uniformPointsIffValuationSubring * InlIdentityReprCondition * mvPolynomialBound_5 ^ 7) := by
            rw [mul_pow, pow_succ uniformPointsIffValuationSubring 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ submoduleInProof_24 ^ 6 * (uniformPointsIffValuationSubring * InlIdentityReprCondition * mvPolynomialBound_5 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc submoduleInProof_24 ^ 6 * (submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) = InlIdentityReprCondition * (submoduleInProof_24 * submoduleInProof_700) ^ 7 := by
            rw [mul_pow, pow_succ submoduleInProof_24 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ InlIdentityReprCondition * (IsOpenConvexCondition * hSubringIdentityEqBy) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = IsOpenConvexCondition ^ 6 * (IsOpenConvexCondition * InlIdentityReprCondition * hSubringIdentityEqBy ^ 7) := by
            rw [mul_pow, pow_succ IsOpenConvexCondition 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ submoduleInProof_24 ^ 6 * (IsOpenConvexCondition * InlIdentityReprCondition * hSubringIdentityEqBy ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have e3Impl : InlIdentityReprCondition < uniformPointsIffValuationSubring ∨ InlIdentityReprCondition < IsOpenConvexCondition := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h01Impl (not_lt.mpr ((mul_le_mul_iff_right₀ p3Impl).mp ?_))
      calc InlIdentityReprCondition ^ 6 * (submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) = submoduleInProof_24 * (InlIdentityReprCondition * submoduleInProof_700) ^ 7 := by
            rw [mul_pow, pow_succ InlIdentityReprCondition 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ submoduleInProof_24 * (uniformPointsIffValuationSubring * hAddNeOff) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = uniformPointsIffValuationSubring ^ 6 * (submoduleInProof_24 * uniformPointsIffValuationSubring * hAddNeOff ^ 7) := by
            rw [mul_pow, pow_succ uniformPointsIffValuationSubring 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ InlIdentityReprCondition ^ 6 * (submoduleInProof_24 * uniformPointsIffValuationSubring * hAddNeOff ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd hAddSubgroupBound (not_lt.mpr ((mul_le_mul_iff_right₀ p3Impl).mp ?_))
      calc InlIdentityReprCondition ^ 6 * (submoduleInProof_24 * InlIdentityReprCondition * submoduleInProof_700 ^ 7) = submoduleInProof_24 * (InlIdentityReprCondition * submoduleInProof_700) ^ 7 := by
            rw [mul_pow, pow_succ InlIdentityReprCondition 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ submoduleInProof_24 * (IsOpenConvexCondition * hMapDivIdentity_11) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = IsOpenConvexCondition ^ 6 * (submoduleInProof_24 * IsOpenConvexCondition * hMapDivIdentity_11 ^ 7) := by
            rw [mul_pow, pow_succ IsOpenConvexCondition 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ InlIdentityReprCondition ^ 6 * (submoduleInProof_24 * IsOpenConvexCondition * hMapDivIdentity_11 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases e3Impl with d | d <;> order

theorem nonnegativeEqMax_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    pairedWronskianRatio D w (toFunInvFun k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold pairedWronskianRatio toFunInvFun
  rw [unfoldEqInProof_44, unfoldEqInProof_44]

theorem zeroLtIffPowNeZero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have hNeInProof := hu.ne
  have hN : 0 < maxCoordinateValuation w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => hNeInProof a ?_)
    have hle : w (u a) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7 / maxCoordinateValuation w u ^ 2 := fun i j => by
    rw [subringIdentityIdentity_136 D w u i j (hNeInProof i) (hNeInProof j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * subringIdentity D (u i) := fun i => by
    unfold subringIdentity
    field_simp [hNeInProof i]
  have hD : u a * subringIdentity D (u a) + u b * subringIdentity D (u b) + u c * subringIdentity D (u c) + u d * subringIdentity D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (subringIdentity D (u a) - subringIdentity D (u b))) (w (subringIdentity D (u b) - subringIdentity D (u d))) := by
    rw [show subringIdentity D (u a) - subringIdentity D (u d) = (subringIdentity D (u a) - subringIdentity D (u b)) + (subringIdentity D (u b) - subringIdentity D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (subringIdentity D (u a) - subringIdentity D (u c))) (w (subringIdentity D (u c) - subringIdentity D (u d))) := by
    rw [show subringIdentity D (u a) - subringIdentity D (u d) = (subringIdentity D (u a) - subringIdentity D (u c)) + (subringIdentity D (u c) - subringIdentity D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have s3Impl : w (u a) * w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (u b) * w (subringIdentity D (u b) - subringIdentity D (u d))) (w (u c) * w (subringIdentity D (u c) - subringIdentity D (u d))) := by
    have e : u a * (subringIdentity D (u a) - subringIdentity D (u d)) =
        -(u b * (subringIdentity D (u b) - subringIdentity D (u d))) + -(u c * (subringIdentity D (u c) - subringIdentity D (u d))) := by
      linear_combination hD - subringIdentity D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (subringIdentity D (u a) - subringIdentity D (u d)) ≤
      max (w (u b) * w (subringIdentity D (u a) - subringIdentity D (u b))) (w (u c) * w (subringIdentity D (u a) - subringIdentity D (u c))) := by
    have e : u d * (subringIdentity D (u a) - subringIdentity D (u d)) =
        -(u b * (subringIdentity D (u a) - subringIdentity D (u b))) + -(u c * (subringIdentity D (u a) - subringIdentity D (u c))) := by
      linear_combination subringIdentity D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact submoduleZeroLtIff (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (hNeInProof a)) ((Valuation.ne_zero_iff w).mpr (hNeInProof d))
    t1 t2 s3Impl s0 h1 h2 h3 h4

theorem absurdNotLt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (a b c d : Fin 4)
    (hallImpl : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases hallImpl c1 with e | e | e | e <;> rcases hallImpl c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [valueEqZero_1178] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [subringIdentityValuationEq D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [subringIdentityValuationEq D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [subringIdentityValuationEq D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [subringIdentityValuationEq D w u]; exact lt_irrefl _)
      | exact zeroLtIffPowNeZero D w u hu a c d b h1 h2 (by rw [subringIdentityValuationEq D w u c b]; exact h3)
          (by rw [subringIdentityValuationEq D w u d b]; exact h4) (by linear_combination hs)
      | exact zeroLtIffPowNeZero D w u hu b c d a h3 h4 (by rw [subringIdentityValuationEq D w u c a]; exact h1)
          (by rw [subringIdentityValuationEq D w u d a]; exact h2) (by linear_combination hs)
      | exact zeroLtIffPowNeZero D w u hu c a b d (by rw [subringIdentityValuationEq D w u c a]; exact h1)
          (by rw [subringIdentityValuationEq D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact zeroLtIffPowNeZero D w u hu d a b c (by rw [subringIdentityValuationEq D w u d a]; exact h2)
          (by rw [subringIdentityValuationEq D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem iEqJ_19 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (i j : Fin 3)
    (hi : pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u) (hj : pairedWronskianRatio D w (toFunInvFun j u) < maxWronskianRatio D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : maxWronskianRatio D w u = pp D w u c.1 c.2 := hc
  rw [hep, nonnegativeEqMax_2, max_lt_iff] at hi hj
  obtain ⟨hi1, hi2Impl⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 hi2Impl hj1 hj2
  · exact absurdNotLt D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [subringIdentityValuationEq D w u 3 2]; exact hi2Impl)
      (by rw [subringIdentityValuationEq D w u 3 1]; exact hj2)
  · exact absurdNotLt D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      hi2Impl
  · exact absurdNotLt D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [subringIdentityValuationEq D w u 3 2]; exact hj2)
      (by rw [subringIdentityValuationEq D w u 3 1]; exact hi2Impl)
  · exact absurdNotLt D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [subringIdentityValuationEq D w u 1 2]; exact hj2)
      hi2Impl
  · exact absurdNotLt D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      hi2Impl
      hj2
  · exact absurdNotLt D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [subringIdentityValuationEq D w u 1 2]; exact hi2Impl)
      hj2

theorem subringIdentityIdentity_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  by_cases hg : g = 0
  · simp [subringIdentity, hg]
  · unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem arithmeticIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], subringIdentityIdentity_35, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem arithmeticIdentity_26 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w (u ∘ σ) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem arithmeticIdentity_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : Arithmetic.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [arithmeticIdentity_26]
  rfl

theorem arithmeticIdentity_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [arithmeticIdentity_48]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def AcRflCondition (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem maxIdentity_293 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : AcRflCondition a b c d a' b' c' d') :
    max (Arithmetic.LevelSeven.pp D w u a b) (Arithmetic.LevelSeven.pp D w u c d) =
      max (Arithmetic.LevelSeven.pp D w u a' b') (Arithmetic.LevelSeven.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [arithmeticIdentity_46 D w u, max_comm]

theorem cNeEquiv : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, AcRflCondition
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold AcRflCondition
  decide

theorem arithmeticIdentity_57 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      Arithmetic.LevelSeven.pairedWronskianRatio D w (Arithmetic.FourTermSeventhPowers.toFunInvFun i (u ∘ σ)) =
        Arithmetic.LevelSeven.pairedWronskianRatio D w (Arithmetic.FourTermSeventhPowers.toFunInvFun j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := cNeEquiv (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold Arithmetic.LevelSeven.pairedWronskianRatio Arithmetic.FourTermSeventhPowers.toFunInvFun
  rw [arithmeticIdentity_48 D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    arithmeticIdentity_48 D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, arithmeticIdentity_48 D w u σ,
    arithmeticIdentity_48 D w u σ, arithmeticIdentity_48 D w u (Equiv.swap 1 j.succ) 0 1,
    arithmeticIdentity_48 D w u (Equiv.swap 1 j.succ) 2 3]
  exact maxIdentity_293 D w u _ _ _ _ _ _ _ _ hj

theorem iffArithmeticIdentityHback {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u ∧ (NonnegativeMaxNonnegativeCondition D w (u ∘ σ) ↔ NonnegativeMaxNonnegativeCondition D w u) ∧ (SubMatrixRelEqCases D u → SubMatrixRelEqCases D (u ∘ σ)) := by
  refine ⟨arithmeticIdentity_28 D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := arithmeticIdentity_57 D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← arithmeticIdentity_28 D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := arithmeticIdentity_57 D w (u ∘ σ) σ⁻¹ i
      have hback : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [hback] at hj
      refine ⟨j, ?_⟩
      rw [← hj, arithmeticIdentity_28 D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem symbolEqSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * subringIdentity D h - δ h / h * subringIdentity D g := by
  unfold symbol subringIdentity
  field_simp

theorem subringIdentityIdentity_159 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem mulBoundInProof_311 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem oneBound_286 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem subLeMax_27 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
      max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => mulBoundInProof_311 w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have e3Impl := E (b / a) a (div_ne_zero hb ha) ha
  have e4 := E (c / a) a (div_ne_zero hc ha) ha
  have q1Impl : a / c * c = a := by field_simp
  have q2Impl : b / c * c = b := by field_simp
  have q3Impl : b / a * a = b := by field_simp
  have q4Impl : c / a * a = c := by field_simp
  rw [q1Impl] at e1
  rw [q2Impl] at e2
  rw [q3Impl] at e3Impl
  rw [q4Impl] at e4
  obtain ⟨E1Impl, hE1, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, hE2Impl, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨E3, hMap_3, e3Impl⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, e3Impl⟩
  obtain ⟨SubPairwiseCondition, hMap_7, e4⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, e4⟩
  have key : jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a) =
      -E1Impl / 2 * subringIdentity D (b / c) + (E3 - E2) / 2 * subringIdentity D (c / a) + SubPairwiseCondition / 2 * subringIdentity D (a / b) := by
    unfold jjImpl
    rw [symbolEqSubringIdentity D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      symbolEqSubringIdentity D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      subringIdentityIdentity_159 D a c ha hc, subringIdentityIdentity_159 D b c hb hc,
      subringIdentityIdentity_159 D b a hb ha, subringIdentityIdentity_159 D c a hc ha,
      subringIdentityIdentity_159 D a b ha hb, hE1, hE2Impl, hMap_3, hMap_7]
    ring
  have hb1 : w (-E1Impl / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact oneBound_286 w E1Impl e1
  have hb2 : w ((E3 - E2) / 2) ≤ 1 :=
    oneBound_286 w _ ((Valuation.map_sub w _ _).trans (max_le e3Impl e2))
  have coeffInProof_53 : w (SubPairwiseCondition / 2) ≤ 1 := oneBound_286 w SubPairwiseCondition e4
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' coeffInProof_53).trans (le_max_left _ _)

theorem maxIdentity_289 (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem unfoldArithmeticEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring

theorem unfoldArithmeticEq_15 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ π) = maxCoordinateValuation w u := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem prodIdentity_121 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : matrixIdentityEqToP D w δ (u ∘ π) =
      w ((∏ i, u i) * jjImpl D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / maxCoordinateValuation w u ^ 4 := by
  unfold Arithmetic.LevelSeven.matrixIdentityEqToP
  rw [unfoldArithmeticEq_15]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem subringIdentityBound_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (subringIdentity D (u a / u b)) ^ 7 / maxCoordinateValuation w u ^ 4 ≤ maxWronskianRatio D w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * maxCoordinateValuation w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (subringIdentity D (u a / u b)) ^ 7 / maxCoordinateValuation w u ^ 4
      ≤ w (u a) * w (u b) * maxCoordinateValuation w u ^ 2 * w (subringIdentity D (u a / u b)) ^ 7 / maxCoordinateValuation w u ^ 4 := by
        rw [div_eq_mul_inv _ (maxCoordinateValuation w u ^ 4), div_eq_mul_inv _ (maxCoordinateValuation w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = maxCoordinateValuation w u ^ 2 * (w (u a) * w (u b) * w (subringIdentity D (u a / u b)) ^ 7) /
        (maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold Arithmetic.LevelSeven.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ maxWronskianRatio D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem addIdentity_788 {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (charZeroSubEqZero : m ≠ a) (hmb : m ≠ b)
    (hmcImpl : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have s3Impl : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have s4Impl : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (s3Impl a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have cardGt : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl charZeroSubEqZero | exact absurd rfl hmb | exact absurd rfl hmcImpl
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact s3Impl _ _ _ (by decide) (by decide) (by decide)
    | exact s4Impl _ _ _ (by decide) (by decide) (by decide)
    | exact cardGt _ _ _ (by decide) (by decide) (by decide)

theorem maxEq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
      max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a)))))
    (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) (hep : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u)
    (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) (hz' : ¬ NonnegativeMaxNonnegativeCondition D w (u ∘ σ)) : dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := by
  have hNeInProof := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (maxWronskianRatio D w u) (w ((∏ i, u i) * jjImpl D δ (u a / u c) (u b / u c) ^ 7) / maxCoordinateValuation w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [unfoldArithmeticEq_2 D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (hNeInProof a) (hNeInProof b) (hNeInProof c)
    simp only [map_mul, map_pow]
    apply maxIdentity_289
    · calc w (jjImpl D δ (u a / u c) (u b / u c))
          = w (jjImpl D δ (u b / u a) (u c / u a) +
            (jjImpl D δ (u a / u c) (u b / u c) - jjImpl D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (jjImpl D δ (u b / u a) (u c / u a))
          = w (jjImpl D δ (u a / u c) (u b / u c) +
            (jjImpl D δ (u b / u a) (u c / u a) - jjImpl D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (subringIdentity D (u a / u b))) (max (w (subringIdentity D (u b / u c))) (w (subringIdentity D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact subringIdentityBound_35 D w u hNeInProof a b hab
      · rcases max_choice (w (subringIdentity D (u b / u c))) (w (subringIdentity D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact subringIdentityBound_35 D w u hNeInProof b c hbc
        · exact subringIdentityBound_35 D w u hNeInProof c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [prodIdentity_121]
    exact addIdentity_788 G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ π)) = max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc matrixIdentityEqToP D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold Arithmetic.LevelSeven.dEqAdd
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem unfoldInvDivEq_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, subringIdentity D x⁻¹ = -subringIdentity D x := by
    intro x
    by_cases hx : x = 0
    · simp [subringIdentity, hx]
    · unfold subringIdentity
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-subringIdentity D (v i / v j)) ^ 7 = -(v i * v j * subringIdentity D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem unfoldUnivEq {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (v ∘ π) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem unfoldEqInProof_28 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [unfoldUnivEq]
  rfl

theorem acRflEq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact unfoldInvDivEq_6 D w v _ _

theorem equivIdentity_49 : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem equivPerm_49 : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem nonnegativeIdentity_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    pairedWronskianRatio D w (toFunInvFun 0 v) = pairedWronskianRatio D w v ∧ pairedWronskianRatio D w (toFunInvFun 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      pairedWronskianRatio D w (toFunInvFun 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : toFunInvFun 0 v = v := by
      funext x
      simp [toFunInvFun]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [unfoldEqInProof_28, unfoldEqInProof_28]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [unfoldEqInProof_28, unfoldEqInProof_28]
    simp [Equiv.swap_apply_def]

theorem equivEqMaxNonnegative {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)))
    (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v) (x : Fin 3) :
    SubMatrixRelEqCases D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      pairedWronskianRatio D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        maxWronskianRatio D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      maxNonnegative_2 D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        maxNonnegative_2 D w δ v := by
  refine ⟨(hC v _).2.2 hvImpl, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold pairedWronskianRatio
    rw [unfoldEqInProof_28, unfoldEqInProof_28]
    fin_cases x
    · simp [Equiv.swap_apply_def, unfoldInvDivEq_6 D w v 1 0]
    · simp [Equiv.swap_apply_def, unfoldInvDivEq_6 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v hvImpl hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = existsFrameFlat v := by
        funext i
        fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
      show maxNonnegative_2 D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = maxNonnegative_2 D w δ v
      rw [hac]
      exact h3

theorem nonnegativeEqMaxNonnegative {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = maxNonnegative_2 D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v hvImpl hn
    obtain ⟨hv', hn', hz'⟩ := equivEqMaxNonnegative D w δ hgen hC v hvImpl hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem maxNonnegativeIdentity_15 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → ∀ i j : Fin 3, pairedWronskianRatio D w (toFunInvFun i v) < maxWronskianRatio D w v →
      pairedWronskianRatio D w (toFunInvFun j v) < maxWronskianRatio D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)))
    (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v) (π : Equiv.Perm (Fin 4))
    (hπ : pairedWronskianRatio D w (v ∘ π) < maxWronskianRatio D w v) : maxNonnegative_2 D w δ (v ∘ π) = maxNonnegative_2 D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := equivIdentity_49 π hP
    rw [← hl]
    exact nonnegativeEqMaxNonnegative D w δ hgen hC l v hvImpl hn
  · exfalso
    obtain ⟨ht0Impl, ht1Impl, ht2Impl⟩ := nonnegativeIdentity_24 D w v
    have h0 : pairedWronskianRatio D w (toFunInvFun 0 v) < maxWronskianRatio D w v := by rwa [ht0Impl]
    have hnn : pairedWronskianRatio D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold pairedWronskianRatio
      rw [unfoldEqInProof_28, unfoldEqInProof_28]
    rcases equivPerm_49 π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : pairedWronskianRatio D w (toFunInvFun 1 v) < maxWronskianRatio D w v := by
        rwa [ht1Impl, ← acRflEq D w v _ _ _ _ ha, ← acRflEq D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v hvImpl 0 1 h0 h1) (by decide)
    · have h1 : pairedWronskianRatio D w (toFunInvFun 1 v) < maxWronskianRatio D w v := by
        rwa [ht1Impl, ← acRflEq D w v _ _ _ _ ha, ← acRflEq D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v hvImpl 0 1 h0 h1) (by decide)
    · have h2 : pairedWronskianRatio D w (toFunInvFun 2 v) < maxWronskianRatio D w v := by
        rwa [ht2Impl, ← acRflEq D w v _ _ _ _ ha, ← acRflEq D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v hvImpl 0 2 h0 h2) (by decide)
    · have h2 : pairedWronskianRatio D w (toFunInvFun 2 v) < maxWronskianRatio D w v := by
        rwa [ht2Impl, ← acRflEq D w v _ _ _ _ ha, ← acRflEq D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v hvImpl 0 2 h0 h2) (by decide)

theorem difPosHzEq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → ∀ i j : Fin 3, pairedWronskianRatio D w (toFunInvFun i v) < maxWronskianRatio D w v →
      pairedWronskianRatio D w (toFunInvFun j v) < maxWronskianRatio D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)))
    (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) (hz : NonnegativeMaxNonnegativeCondition D w u) (hz' : NonnegativeMaxNonnegativeCondition D w (u ∘ σ)) :
    dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u := by
  rw [dEqAdd, dEqAdd, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), maxWronskianRatio D w (toFunInvFun i a) = maxWronskianRatio D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have hvImpl : SubMatrixRelEqCases D (toFunInvFun hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : pairedWronskianRatio D w (toFunInvFun hz.choose u) < maxWronskianRatio D w (toFunInvFun hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : toFunInvFun hz'.choose (u ∘ σ) =
      toFunInvFun hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [toFunInvFun]
  rw [heq]
  refine maxNonnegativeIdentity_15 D w δ hB hgen hC _ hvImpl hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem subringIdentityIdentity_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D g⁻¹ = - subringIdentity D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [subringIdentity]
  · unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem subIdentity_193 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ g h = - jjImpl D δ h g := by
  unfold jjImpl symbol
  rw [mul_comm h g]
  ring

theorem maxIdentity_134 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem maxIdentity_67 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := maxIdentity_134 w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem maxIdentity_206 {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem maxIdentity_185 {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem maxIdentity_212 {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem maxIdentity_63 (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (hJImpl : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have hMaxEqBy_24 : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have constantZeroNumberField : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ hMaxEqBy_24) (le_trans (pow_le_pow_left' hX 14) hMaxEqBy_24)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' constantZeroNumberField 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases hJLeIsLocalRing : J ≤ m
  · by_cases hMBound_18 : J' ≤ m
    · rw [max_eq_left (small J hJLeIsLocalRing), max_eq_left (small J' hMBound_18)]
    · exfalso
      rw [max_eq_right hJLeIsLocalRing, max_eq_left (le_of_lt (not_le.mp hMBound_18))] at hJImpl
      exact hMBound_18 (le_of_eq hJImpl.symm)
  · have hlt := not_le.mp hJLeIsLocalRing
    rw [max_eq_left hlt.le] at hJImpl
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at hJImpl; exact absurd hJImpl (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at hJImpl; exact hJImpl.symm
    rw [this]

theorem addLeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hNa : w a ≤ N) (hMulIdentityEqSqrt : w b ≤ N) (hNBound_5 : w c ≤ N) (hNdImpl : w d ≤ N) :
    w (b * jjImpl D δ (b / d) (c / d) + a * jjImpl D δ (a / d) (c / d)) ≤ N * w (subringIdentity D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = y0Impl at e0 ⊢
  generalize b / d = y1Impl at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : y0Impl ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : y1Impl ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : y0Impl + y1Impl + r = -1 := by
    have : (y0Impl + y1Impl + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D y0Impl + D y1Impl + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D y1Impl = - D y0Impl - D r := by linear_combination hD0
  have hidImpl : y1Impl * d * jjImpl D δ y1Impl r + y0Impl * d * jjImpl D δ y0Impl r =
      d * ((δ y0Impl + δ y1Impl + δ r) / 2) * subringIdentity D r := by
    unfold jjImpl symbol subringIdentity
    rw [hD1]
    field_simp
    ring
  rw [hidImpl]
  have hValueNonneg : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have hInlIdentity_5 : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, hValueNonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w y0Impl)) (max (w y1Impl) (w r)) with hM'
  have hE : w (δ y0Impl + δ y1Impl + δ r) ≤ w 2 * M' := by
    have eq : δ y0Impl + δ y1Impl + δ r = δ (-1) - (δ (y0Impl + y1Impl) - δ y0Impl - δ y1Impl)
        - (δ (y0Impl + y1Impl + r) - δ (y0Impl + y1Impl) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans hInlIdentity_5 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (y0Impl + y1Impl) - δ y0Impl - δ y1Impl) ≤ w 2 * M' := by
      refine le_trans (hap.add y0Impl y1Impl) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (y0Impl + y1Impl + r) - δ (y0Impl + y1Impl) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (y0Impl + y1Impl) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have hw2Impl : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have hE2Impl : w ((δ y0Impl + δ y1Impl + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ hw2Impl, mul_comm]; exact hE
  have hMulBound_28 : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le hNdImpl ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact hNa
    · rw [← map_mul, mul_comm]; exact hMulIdentityEqSqrt
    · rw [← map_mul, mul_comm]; exact hNBound_5
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right hE2Impl _) hMulBound_28) _

theorem maxIdentity_161 (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem maxPowBound (N a1 a2 hAddNeOff hMapDivIdentity_11 submoduleInProof_700 powBoundInProof_122 mvPolynomialBound_5 hSubringIdentityEqBy : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * hMapDivIdentity_11 ≤ max (a1 * powBoundInProof_122) (N * hSubringIdentityEqBy)) (hb : powBoundInProof_122 ≤ max hAddNeOff hMapDivIdentity_11)
    (hc : N * mvPolynomialBound_5 ≤ max (N * hAddNeOff) (a2 * powBoundInProof_122)) (hd : N * submoduleInProof_700 ≤ max (a1 * mvPolynomialBound_5) (a2 * hSubringIdentityEqBy)) :
    let n := max (N * a1 * hAddNeOff ^ 7) (a2 * N * hSubringIdentityEqBy ^ 7)
    N * a2 * hMapDivIdentity_11 ^ 7 ≤ n ∧ a1 * a2 * powBoundInProof_122 ^ 7 ≤ n ∧ a1 * N * mvPolynomialBound_5 ^ 7 ≤ n ∧ N * N * submoduleInProof_700 ^ 7 ≤ n := by
  intro n
  have hPowEqLeTrans_9 : 0 < N ^ 6 := pow_pos hN 6
  have expInProof_148 : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have memComplSingletonIff_7 : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have mulBoundInProof : N ^ 6 * (N * a2 * hMapDivIdentity_11 ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * powBoundInProof_122 ^ 7)) (N ^ 6 * (a2 * N * hSubringIdentityEqBy ^ 7)) := by
    calc N ^ 6 * (N * a2 * hMapDivIdentity_11 ^ 7) = a2 * (N * hMapDivIdentity_11) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * powBoundInProof_122) (N * hSubringIdentityEqBy)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * powBoundInProof_122 ^ 7)) (N ^ 6 * (a2 * N * hSubringIdentityEqBy ^ 7)) := by
          rw [maxIdentity_161, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have constantCoeffEqAdd : N * (a1 * a2 * powBoundInProof_122 ^ 7) ≤ max (a2 * (N * a1 * hAddNeOff ^ 7)) (a1 * (N * a2 * hMapDivIdentity_11 ^ 7)) := by
    calc N * (a1 * a2 * powBoundInProof_122 ^ 7) ≤ N * (a1 * a2 * (max hAddNeOff hMapDivIdentity_11) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * hAddNeOff ^ 7)) (a1 * (N * a2 * hMapDivIdentity_11 ^ 7)) := by
          rw [maxIdentity_161, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * mvPolynomialBound_5 ^ 7) ≤
      max (N ^ 6 * (N * a1 * hAddNeOff ^ 7)) (a2 ^ 6 * (a1 * a2 * powBoundInProof_122 ^ 7)) := by
    calc N ^ 6 * (a1 * N * mvPolynomialBound_5 ^ 7) = a1 * (N * mvPolynomialBound_5) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * hAddNeOff) (a2 * powBoundInProof_122)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * hAddNeOff ^ 7)) (a2 ^ 6 * (a1 * a2 * powBoundInProof_122 ^ 7)) := by
          rw [maxIdentity_161, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * submoduleInProof_700 ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * mvPolynomialBound_5 ^ 7)) (a2 ^ 6 * (a2 * N * hSubringIdentityEqBy ^ 7)) := by
    calc N ^ 6 * (N * N * submoduleInProof_700 ^ 7) = N * (N * submoduleInProof_700) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * mvPolynomialBound_5) (a2 * hSubringIdentityEqBy)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * mvPolynomialBound_5 ^ 7)) (a2 ^ 6 * (a2 * N * hSubringIdentityEqBy ^ 7)) := by
          rw [maxIdentity_161, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * hAddNeOff ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * hSubringIdentityEqBy ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * hMapDivIdentity_11 ^ 7) (a1 * a2 * powBoundInProof_122 ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * hMapDivIdentity_11 ^ 7) (a1 * a2 * powBoundInProof_122 ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * powBoundInProof_122 ^ 7) (N * a2 * hMapDivIdentity_11 ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * powBoundInProof_122 ^ 7) < N ^ 6 * (N * a2 * hMapDivIdentity_11 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right expInProof_148 hpos)
      have e2 : N ^ 6 * (a2 * N * hSubringIdentityEqBy ^ 7) < N ^ 6 * (N * a2 * hMapDivIdentity_11 ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) hPowEqLeTrans_9
      exact absurd mulBoundInProof (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * hAddNeOff ^ 7) < N * (a1 * a2 * powBoundInProof_122 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * hMapDivIdentity_11 ^ 7) < N * (a1 * a2 * powBoundInProof_122 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd constantCoeffEqAdd (not_le.mpr (max_lt e1 e2))
  have hAlgebraMapAlgebraicClosure_2 := le_trans (le_max_left _ _) hX
  have hLeTransIdentity_58 := le_trans (le_max_right _ _) hX
  have hPowIdentity_46 : a1 * N * mvPolynomialBound_5 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h hPowEqLeTrans_9)
    · exact lt_of_le_of_lt (mul_le_mul' memComplSingletonIff_7 hLeTransIdentity_58) (mul_lt_mul_of_pos_left h hPowEqLeTrans_9)
  have hByIdentity_105 : N * N * submoduleInProof_700 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' expInProof_148.le hPowIdentity_46) (mul_lt_mul_of_pos_left h hPowEqLeTrans_9)
    · exact lt_of_le_of_lt (mul_le_mul' memComplSingletonIff_7 hn2) (mul_lt_mul_of_pos_left h hPowEqLeTrans_9)
  exact ⟨hAlgebraMapAlgebraicClosure_2, hLeTransIdentity_58, hPowIdentity_46, hByIdentity_105⟩

theorem unfoldLeAntisymmEq_16 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem leSupMemUnivLe_14 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem existsExistsMemEqSupUniv_7 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = maxCoordinateValuation w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem subringIdentityIdentity_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7 / maxCoordinateValuation w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem subringIdentityIdentity_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (subringIdentity D (h / g)) = w (subringIdentity D (g / h)) := by
  rw [← inv_div g h, subringIdentityIdentity_211, Valuation.map_neg]

theorem mulCommEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [subringIdentityIdentity_42, subringIdentityIdentity_42, subringIdentityIdentity_246 D w (u i) (u j), mul_comm (w (u j))]

theorem valueEqZero_917 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [subringIdentityIdentity_42, div_self (hNeInProof i)]
  simp [subringIdentity]

theorem leSupMemUnivLe_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ maxWronskianRatio D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem maxBound_71 {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem absurdMaxBound {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (maxBound_71 w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem ltOrGtOfNeValuationEq {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem maxLeAdd_12 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := ltOrGtOfNeValuationEq w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem subringIdentityEqZero_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (hNeInProof : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * subringIdentity D (u 0 / u b) + u 1 * subringIdentity D (u 1 / u b) + u 2 * subringIdentity D (u 2 / u b) +
      u 3 * subringIdentity D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * subringIdentity D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [subringIdentityIdentity_118 D (hNeInProof i) (hNeInProof b)]
    unfold subringIdentity
    rw [mul_sub, mul_div_cancel₀ _ (hNeInProof i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem sumUnivFourZeroLtIff {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (h0 : w (v 0) = maxCoordinateValuation w v) (h3 : w (v 3) = maxCoordinateValuation w v) (h1 : w (v 1) < maxCoordinateValuation w v)
    (h2 : w (v 2) < maxCoordinateValuation w v) : False := by
  have hNeInProof := hvImpl.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  set N := maxCoordinateValuation w v with hNdImpl
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0))
  have starIdentitySubEqAddNeg : ∀ i, w (subringIdentity D (v i / v i)) = 0 := by
    intro i; rw [div_self (hNeInProof i)]; simp [subringIdentity]
  have weightInProof : ∀ i j, w (v i * subringIdentity D (v i / v j)) = w (v i) * w (subringIdentity D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (subringIdentity D (v 0 / v 2)) ≤
      max (w (v 1) * w (subringIdentity D (v 1 / v 2))) (N * w (subringIdentity D (v 2 / v 3))) := by
    have := maxBound_71 w (subringIdentityEqZero_10 D v hs hNeInProof 2)
    rw [weightInProof, weightInProof, weightInProof, weightInProof, starIdentitySubEqAddNeg, mul_zero, h0, h3, subringIdentityIdentity_246 D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (subringIdentity D (v 1 / v 2)) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 0 / v 2))) := by
    have e : subringIdentity D (v 1 / v 2) = subringIdentity D (v 1 / v 0) + subringIdentity D (v 0 / v 2) := by
      rw [subringIdentityIdentity_118 D (hNeInProof 1) (hNeInProof 2), subringIdentityIdentity_118 D (hNeInProof 1) (hNeInProof 0),
        subringIdentityIdentity_118 D (hNeInProof 0) (hNeInProof 2)]; ring
    rw [e, ← subringIdentityIdentity_246 D w (v 0) (v 1)]
    exact w.map_add _ _
  have isIntegrallyClosedMvPolynomial : N * w (subringIdentity D (v 1 / v 3)) ≤
      max (N * w (subringIdentity D (v 0 / v 1))) (w (v 2) * w (subringIdentity D (v 1 / v 2))) := by
    have hb1 := subringIdentityEqZero_10 D v hs hNeInProof 1
    have := maxBound_71 w (x := v 3 * subringIdentity D (v 3 / v 1)) (y := v 0 * subringIdentity D (v 0 / v 1))
      (z := v 2 * subringIdentity D (v 2 / v 1)) (t := v 1 * subringIdentity D (v 1 / v 1)) (by linear_combination hb1)
    rw [weightInProof, weightInProof, weightInProof, weightInProof, starIdentitySubEqAddNeg, mul_zero, h0, h3, subringIdentityIdentity_246 D w (v 1) (v 3),
      subringIdentityIdentity_246 D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (subringIdentity D (v 0 / v 3)) ≤
      max (w (v 1) * w (subringIdentity D (v 1 / v 3))) (w (v 2) * w (subringIdentity D (v 2 / v 3))) := by
    have := maxBound_71 w (subringIdentityEqZero_10 D v hs hNeInProof 3)
    rw [weightInProof, weightInProof, weightInProof, weightInProof, starIdentitySubEqAddNeg, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨hAlgebraMapAlgebraicClosure_2, hLeTransIdentity_58, hPowIdentity_46, hByIdentity_105⟩ := maxPowBound N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib isIntegrallyClosedMvPolynomial id
  have hnn : pairedWronskianRatio D w v = max (N * w (v 1) * w (subringIdentity D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (subringIdentity D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold pairedWronskianRatio; rw [subringIdentityIdentity_42, subringIdentityIdentity_42, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (subringIdentity D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (subringIdentity D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ pairedWronskianRatio D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have invPosCastPosLt : pp D w v 0 1 ≤ pairedWronskianRatio D w v := le_max_left _ _
  have hNonnegativeEqLeMaxRight : pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
  have hNonnegativeEqKey_2 : pp D w v 0 2 ≤ pairedWronskianRatio D w v := by rw [subringIdentityIdentity_42, h0]; exact key _ hAlgebraMapAlgebraicClosure_2
  have nonnegativeIdentity_3 : pp D w v 1 2 ≤ pairedWronskianRatio D w v := by rw [subringIdentityIdentity_42]; exact key _ hLeTransIdentity_58
  have hNonnegativeEqKey : pp D w v 1 3 ≤ pairedWronskianRatio D w v := by rw [subringIdentityIdentity_42, h3]; exact key _ hPowIdentity_46
  have addIdentity_62 : pp D w v 0 3 ≤ pairedWronskianRatio D w v := by rw [subringIdentityIdentity_42, h0, h3]; exact key _ hByIdentity_105
  have subIsSymm : ∀ i j, pp D w v i j ≤ pairedWronskianRatio D w v → pp D w v j i ≤ pairedWronskianRatio D w v := by
    intro i j h; rw [mulCommEq_2]; exact h
  have dg : ∀ i, pp D w v i i ≤ pairedWronskianRatio D w v := by
    intro i; rw [valueEqZero_917 D w v hNeInProof]; exact zero_le
  have hNonnegativeEqBy_14 : ∀ i j, pp D w v i j ≤ pairedWronskianRatio D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact invPosCastPosLt | exact hNonnegativeEqKey_2 | exact addIdentity_62 | exact nonnegativeIdentity_3 | exact hNonnegativeEqKey | exact hNonnegativeEqLeMaxRight
      | exact subIsSymm _ _ invPosCastPosLt | exact subIsSymm _ _ hNonnegativeEqKey_2 | exact subIsSymm _ _ addIdentity_62 | exact subIsSymm _ _ nonnegativeIdentity_3
      | exact subIsSymm _ _ hNonnegativeEqKey | exact subIsSymm _ _ hNonnegativeEqLeMaxRight
  have hep : maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := Finset.sup_le fun c _ => hNonnegativeEqBy_14 c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem powIdentity_1169 (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1826 (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [powIdentity_1169 x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem powBoundInProof_1318 (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [powIdentity_1169 x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem prodIdentity_179 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    matrixIdentityEqToP D w δ u = w (∏ i, u i) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / maxCoordinateValuation w u ^ 4 := by
  unfold matrixIdentityEqToP; rw [map_mul, map_pow]

theorem prodIdentity_192 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem unfoldEqInProof_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [unfoldLeAntisymmEq_16]; rfl

theorem maxLeC_2 (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem equivIdentity_37 {F : Type} (u : Fin 4 → F) :
    existsFrameFlat u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem equivIdentity_54 {F : Type} (u : Fin 4 → F) :
    existsFrameFlat (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem maxIdentity_213 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : ¬ CondSuccCondition D w v) (hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = maxCoordinateValuation w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
        max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a))))) :
    max (maxNonnegative D w δ (v ∘ Equiv.swap 0 1)) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) := by
  have hNeInProof := hvImpl.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  set N := maxCoordinateValuation w v with hNdImpl
  have inlInr : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => leSupMemUnivLe_14 w v i
  set P := w (∏ i, v i) with hNatDegreeLeN
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [hNatDegreeLeN, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos inlInr 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hOneBound_32 : maxNonnegative D w δ v = P * w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold maxNonnegative; rw [if_neg hN, if_pos h0, prodIdentity_179]
  have hNonnegativeEqLeMaxRight_3 : pairedWronskianRatio D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (subringIdentity D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => subringIdentityIdentity_42 D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
        P * w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold maxNonnegative
      rw [if_neg hN', if_pos (by rw [unfoldLeAntisymmEq_16]; exact h1), prodIdentity_179,
        prodIdentity_192, unfoldLeAntisymmEq_16]
      rfl
    have k := addLeSubringIdentity D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (hNeInProof 0) (hNeInProof 1) (hNeInProof 2) (hNeInProof 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := maxIdentity_134 w k
    rw [map_mul, map_mul, h1, h0] at e1
    have e3Impl := maxIdentity_212 _ hf (maxIdentity_206 inlInr.ne' e1)
    have hb : P * w (subringIdentity D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (powBoundInProof_1826 _ _ _ _ _ _ inlInr (hle 0) (hle 1)) (le_trans ?_ hNonnegativeEqLeMaxRight_3)
      rw [← hpp]; unfold pairedWronskianRatio; exact le_max_right _ _
    rw [hjs, hOneBound_32]
    exact (maxIdentity_185 e3Impl hb).symm
  · have h1Impl : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
        P * w (jjImpl D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold maxNonnegative
      rw [if_neg hN', if_neg (by rw [unfoldLeAntisymmEq_16]; exact h1), equivIdentity_54,
        prodIdentity_179, prodIdentity_192, unfoldLeAntisymmEq_16]
      rfl
    by_cases h2' : w (v 2) = N
    · have hscImpl : smallerPairValuationRatio w v = 1 := by
        unfold smallerPairValuationRatio
        rw [← hNdImpl, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self inlInr.ne']
      have hOneMulIdentity_2 : maxWronskianRatio D w v ≤ m := by rw [hm, hscImpl, one_mul]; exact le_max_left _ _
      have k := addLeSubringIdentity D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (hNeInProof 2) (hNeInProof 0) (hNeInProof 1) (hNeInProof 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [subIdentity_193 D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := maxIdentity_134 w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := maxIdentity_206 inlInr.ne' e1
      have ddImpl := hD (v 0) (v 1) (v 3) (hNeInProof 0) (hNeInProof 1) (hNeInProof 3)
      rw [subIdentity_193 D δ (v 1 / v 0) (v 3 / v 0)] at ddImpl
      have eB := maxIdentity_67 w ddImpl
      rw [Valuation.map_neg] at eB
      have eCImpl := (maxIdentity_185 eA (le_max_left _ (max (w (subringIdentity D (v 0 / v 1)))
        (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 3 / v 0))))))).symm.trans
        (maxIdentity_185 eB (le_max_right (w (subringIdentity D (v 1 / v 3))) _))
      have e3Impl := maxIdentity_212 _ hf eCImpl
      have matrixInProof_154 : P * w (subringIdentity D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (powBoundInProof_1826 _ _ _ _ _ _ inlInr (hle 0) (hle 2)) (le_trans ?_ hOneMulIdentity_2)
        rw [← hpp]; exact leSupMemUnivLe_11 D w v 1 3
      have matrixInProof_123 : P * w (subringIdentity D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (powBoundInProof_1826 _ _ _ _ _ _ inlInr (hle 2) (hle 3)) (le_trans ?_ hOneMulIdentity_2)
        rw [← hpp]; exact leSupMemUnivLe_11 D w v 0 1
      have hSubringIdentityEqBy_28 : P * w (subringIdentity D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (powBoundInProof_1826 _ _ _ _ _ _ inlInr (hle 1) (hle 2)) (le_trans ?_ hOneMulIdentity_2)
        rw [← hpp]; exact leSupMemUnivLe_11 D w v 3 0
      have hb := maxLeC_2 _ hf matrixInProof_154 (maxLeC_2 _ hf matrixInProof_123 (maxLeC_2 _ hf matrixInProof_154 hSubringIdentityEqBy_28))
      rw [hjs, hOneBound_32]
      exact (maxIdentity_185 e3Impl hb).symm
    · have hPowEqH2 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact absurdMaxBound w hs (by rw [h0]; exact h1Impl) (by rw [h0]; exact hPowEqH2)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (sumUnivFourZeroLtIff D w v hvImpl hn h0 h3 h1Impl hPowEqH2).elim

theorem maxIdentity_156 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v)
    (hN : ¬ CondSuccCondition D w v) (hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < maxCoordinateValuation w v)
    (h1 : w (v 1) < maxCoordinateValuation w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
        max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a))))) :
    max (maxNonnegative D w δ (v ∘ Equiv.swap 0 1)) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) := by
  have hNeInProof := hvImpl.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  set N := maxCoordinateValuation w v with hNdImpl
  have inlInr : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => leSupMemUnivLe_14 w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv_7 w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact absurdMaxBound w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact absurdMaxBound w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with hNatDegreeLeN
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [hNatDegreeLeN, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos inlInr 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (subringIdentity D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => subringIdentityIdentity_42 D w v i j
  have hOneBound_32 : maxNonnegative D w δ v = P * w (jjImpl D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold maxNonnegative
    rw [if_neg hN, if_neg h0.ne, equivIdentity_37, prodIdentity_179, prodIdentity_192,
      unfoldLeAntisymmEq_16]
    rfl
  have hjs : maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
      P * w (jjImpl D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold maxNonnegative
    rw [if_neg hN', if_neg (by rw [unfoldLeAntisymmEq_16]; exact h1.ne), equivIdentity_54,
      prodIdentity_179, prodIdentity_192, unfoldLeAntisymmEq_16]
    rfl
  have hscImpl : smallerPairValuationRatio w v = max (w (v 0)) (w (v 1)) / N := by
    unfold smallerPairValuationRatio
    rw [← hNdImpl, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (hNeInProof 3) (hNeInProof 0) (hNeInProof 1)
  have d2 := hD (v 0) (v 1) (v 3) (hNeInProof 0) (hNeInProof 1) (hNeInProof 3)
  rw [subIdentity_193 D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := maxIdentity_67 w d1
  have eB := maxIdentity_67 w d2
  rw [Valuation.map_neg] at eB
  have eCImpl := (maxIdentity_185 eA (le_max_left _ (max (w (subringIdentity D (v 0 / v 1)))
    (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 3 / v 0))))))).trans
    (maxIdentity_185 eB (le_max_right (max (w (subringIdentity D (v 3 / v 0)))
      (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))))) _))
  have e3Impl := maxIdentity_212 _ hf eCImpl
  have hSubringIdentityEqBy_28 : P * w (subringIdentity D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (powBoundInProof_1318 _ _ _ _ _ _ inlInr (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, hscImpl]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right inlInr).mpr (le_max_right _ _))
      (leSupMemUnivLe_11 D w v 3 0)
  have matrixInProof_154 : P * w (subringIdentity D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (powBoundInProof_1318 _ _ _ _ _ _ inlInr (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, hscImpl]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right inlInr).mpr (le_max_left _ _))
      (leSupMemUnivLe_11 D w v 1 3)
  have matrixInProof_123 : P * w (subringIdentity D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (powBoundInProof_1826 _ _ _ _ _ _ inlInr (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold pairedWronskianRatio; exact le_max_left _ _
  have hb := maxLeC_2 _ hf (maxLeC_2 _ hf hSubringIdentityEqBy_28 (maxLeC_2 _ hf matrixInProof_123 matrixInProof_154))
    (maxLeC_2 _ hf matrixInProof_123 (maxLeC_2 _ hf matrixInProof_154 hSubringIdentityEqBy_28))
  rw [hjs, hOneBound_32]
  exact (maxIdentity_185 e3Impl hb).symm

theorem maxNonnegativeIdentity_8 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : AlgImpl) (hvImpl : SubMatrixRelEqCases D v)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : ¬ CondSuccCondition D w v) : maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v := by
  have hNeInProof := hvImpl.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (jjImpl D δ (a / c) (b / c) - jjImpl D δ (b / a) (c / a)) ≤
        max (w (subringIdentity D (a / b))) (max (w (subringIdentity D (b / c))) (w (subringIdentity D (c / a)))) :=
    fun a b c ha hb hc => subLeMax_27 D w δ hw hap a b c ha hb hc
  have inlInr : 0 < maxCoordinateValuation w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0)))
    (leSupMemUnivLe_14 w v 0)
  have hnA : maxCoordinateValuation w (v ∘ Equiv.swap 0 1) = maxCoordinateValuation w v := unfoldLeAntisymmEq_16 w v _
  have hep : maxWronskianRatio D w (v ∘ Equiv.swap 0 1) = maxWronskianRatio D w v := (iffArithmeticIdentityHback D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have s3Impl : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : pairedWronskianRatio D w (v ∘ Equiv.swap 0 1) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio
    rw [unfoldEqInProof_27, unfoldEqInProof_27, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, s3Impl,
      mulCommEq_2]
  have hscImpl : smallerPairValuationRatio w (v ∘ Equiv.swap 0 1) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, hl1Impl, realInProof_36⟩
    change w (v 1 + v 0) < w (v 0) at hl1Impl
    change w (v 1 + v 0) < w (v 3) at realInProof_36
    rw [add_comm] at hl1Impl realInProof_36
    have := ltOrGtOfNeValuationEq w hl1Impl
    exact hN ⟨hn, this ▸ hl1Impl, realInProof_36⟩
  have hsN : smallerPairValuationRatio w v ≤ w (v 0 + v 1) / maxCoordinateValuation w v := by
    unfold smallerPairValuationRatio
    refine (div_le_div_iff_of_pos_right inlInr).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have coeffInProof_53 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at coeffInProof_53 ⊢; exact maxLeAdd_12 w coeffInProof_53
    · exact min_le_of_left_le (maxLeAdd_12 w (not_lt.mp hb1))
  have hs0 : 0 < smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) inlInr.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 2)))
        (le_max_left _ _)
  have hT : (smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 14 ≤
      ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7 := by
    rw [show (smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 14 = ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2 = smallerPairValuationRatio w v ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have hJImpl : max (maxNonnegative D w δ (v ∘ Equiv.swap 0 1)) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) := by
    by_cases h0 : w (v 0) = maxCoordinateValuation w v
    · exact maxIdentity_213 D w δ v hvImpl hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = maxCoordinateValuation w v
      · have hu : SubMatrixRelEqCases D (v ∘ Equiv.swap 0 1) := (iffArithmeticIdentityHback D w v _).2.2 hvImpl
        have hvv : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := maxIdentity_213 D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [hvv]; exact hN) (by rw [hnA]; exact h1) hD
        rw [hvv, hscImpl, hep, hnn] at this
        exact this.symm
      · exact maxIdentity_156 D w δ v hvImpl hN hN' (lt_of_le_of_ne (leSupMemUnivLe_14 w v 0) h0)
          (lt_of_le_of_ne (leSupMemUnivLe_14 w v 1) h1) hD
  unfold maxNonnegative_2
  rw [hep, hnn, hscImpl, hbe, hnA]
  exact maxIdentity_63 _ _ _ _ _ _ hn.le hT hJImpl

theorem powBoundInProof_1958 (maxWronskianRatio nn sc j : Γ) (hNeInProof : nn ≤ maxWronskianRatio) (hscImpl : sc ≤ 1) (hj : j ≤ nn) :
    (sc * maxWronskianRatio) ^ 6 * j ^ 8 ≤ (maxWronskianRatio * nn) ^ 7 ∧ j ^ 14 ≤ (maxWronskianRatio * nn) ^ 7 := by
  constructor
  · calc (sc * maxWronskianRatio) ^ 6 * j ^ 8 ≤ (1 * maxWronskianRatio) ^ 6 * nn ^ 8 := by gcongr
      _ = maxWronskianRatio ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ maxWronskianRatio ^ 6 * nn ^ 7 * maxWronskianRatio := by gcongr
      _ = (maxWronskianRatio * nn) ^ 7 := by rw [mul_pow, pow_succ maxWronskianRatio 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ maxWronskianRatio ^ 7 * nn ^ 7 := by gcongr
      _ = (maxWronskianRatio * nn) ^ 7 := by rw [mul_pow]

theorem powBoundInProof_1491 (maxWronskianRatio sc j γ : Γ) (hscImpl : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * maxWronskianRatio) :
    (sc * maxWronskianRatio) ^ 6 * j ^ 8 ≤ (γ ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 hscImpl
  have dualCondition_5 : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * maxWronskianRatio ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ dualCondition_5]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * maxWronskianRatio) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = maxWronskianRatio ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ maxWronskianRatio ^ 6 * (γ ^ 7 * maxWronskianRatio) ^ 8 := by gcongr
      _ = γ ^ 49 * maxWronskianRatio ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * maxWronskianRatio ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ dualCondition_5]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * maxWronskianRatio) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * maxWronskianRatio ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * maxWronskianRatio ^ 14 := by gcongr
      _ = γ ^ 49 * maxWronskianRatio ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem univIdentity_93 {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem subringIdentityEqSub_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem mulOneOneMulLe_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem addLeMul_37 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (mulOneOneMulLe_3 w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem wittVectorBound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (u0 u1 wittVector : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : wittVector ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * jjImpl D δ (u0 / wittVector) ((u1 + u0) / wittVector) / (u0 * wittVector) +
      (u1 / u0) ^ 2 * ((u0 + u1) * jjImpl D δ (u1 / wittVector) ((u0 + u1) / wittVector) / (u1 * wittVector))) * w u1 ≤
      w (D ((u0 + u1) / wittVector)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / wittVector) ≤ w (u1 / wittVector) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / wittVector = (u0 + u1) / wittVector - u1 / wittVector := by ring
  have hErrBound := addLeMul_37 w δ hap _ _ hbg
  rw [← hh] at hErrBound
  have hD : D (u0 / wittVector) = D ((u0 + u1) / wittVector) - D (u1 / wittVector) := by rw [hh, map_sub]
  have hδ : δ (u0 / wittVector) = (δ (u0 / wittVector) - δ ((u0 + u1) / wittVector) + δ (u1 / wittVector)) +
      δ ((u0 + u1) / wittVector) - δ (u1 / wittVector) := by ring
  have key : (u0 + u1) * jjImpl D δ (u0 / wittVector) ((u0 + u1) / wittVector) / (u0 * wittVector) +
      (u1 / u0) ^ 2 * ((u0 + u1) * jjImpl D δ (u1 / wittVector) ((u0 + u1) / wittVector) / (u1 * wittVector)) =
      (δ (u0 / wittVector) - δ ((u0 + u1) / wittVector) + δ (u1 / wittVector)) * D ((u0 + u1) / wittVector) * wittVector /
        (2 * u0 ^ 2) := by
    unfold jjImpl symbol
    rw [hD]
    generalize δ (u0 / wittVector) - δ ((u0 + u1) / wittVector) + δ (u1 / wittVector) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / wittVector) = P
    generalize δ (u1 / wittVector) = Q
    generalize D ((u0 + u1) / wittVector) = R
    generalize D (u1 / wittVector) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / wittVector) - δ ((u0 + u1) / wittVector) + δ (u1 / wittVector) = e at hErrBound ⊢
  have hw2Impl : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have hPowIdentity_11 : (0 : Γ) < w wittVector := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w wittVector ≤ w 2 * w u1 := by
    rw [map_div₀] at hErrBound
    have := mul_le_mul' hErrBound (le_refl (w wittVector))
    rwa [mul_assoc, div_mul_cancel₀ _ hPowIdentity_11.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos hw2Impl (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / wittVector)) * w wittVector * w u1 =
        (w e * w wittVector) * (w (D ((u0 + u1) / wittVector)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / wittVector)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / wittVector)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem maxIdentity_248 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) ∧ smallerPairValuationRatio w v = min (w (v 1)) (w (v 3)) / maxCoordinateValuation w v := by
  have hnA : maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [h01Impl]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold smallerPairValuationRatio; rw [h01Impl, h23, max_self, max_self]

theorem mapMulOneMulEq_3 {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem powBoundInProof_1196 {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem addEqSubringIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * subringIdentity D (a1 / a3) + a0 * subringIdentity D (a0 / a1) := by
  rw [subringIdentityEqSub_10 D h1 h3, subringIdentityEqSub_10 D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem addEqSubringIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * subringIdentity D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, subringIdentityEqSub_10 D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem prodLeNonnegative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (h01Impl : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * maxCoordinateValuation w v ^ 3 ≤ pairedWronskianRatio D w v ∨
      w ((∏ i, v i) * y ^ 7) * maxCoordinateValuation w v ^ 3 * smallerPairValuationRatio w v ^ 6 ≤
        (w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v := by
  have n0 := hvImpl.ne 0
  have n1 := hvImpl.ne 1
  have n2Impl := hvImpl.ne 2
  have toNNRealSubmodule := hvImpl.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  have hprodImpl : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, hscImpl⟩ := maxIdentity_248 w v h01Impl h23
  have hpp : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hFinCasesIdentity : w (v 0 / v 1) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have hDistIdentity_14 : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have p3Impl : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)
  have hDb := addEqSubringIdentity_7 D n2Impl toNNRealSubmodule hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold pairedWronskianRatio
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            powBoundInProof_1196 w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) := by
            apply mapMulOneMulEq_3 w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, hFinCasesIdentity, hDistIdentity_14, one_pow, one_mul])
            rw [hDb, hprodImpl]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := addEqSubringIdentity_5 D n0 n1 toNNRealSubmodule
    have hy3Impl : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have hsizeInProof_2 : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * subringIdentity D (v 1 / v 3))) (w (v 0 * subringIdentity D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (hy3Impl.trans hsizeInProof_2) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [hscImpl, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * subringIdentity D (v 1 / v 3)) ^ 7) := powBoundInProof_1196 w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply mapMulOneMulEq_3 w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, hFinCasesIdentity, hDistIdentity_14, one_mul])
              rw [hprodImpl]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold pairedWronskianRatio
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos p3Impl 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * subringIdentity D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * subringIdentity D (v 0 / v 1)) ^ 7) :=
              powBoundInProof_1196 w _ _ _ hi
          _ = w (v 0 * v 1 * subringIdentity D (v 0 / v 1) ^ 7) := by
              apply mapMulOneMulEq_3 w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, hFinCasesIdentity, hDistIdentity_14, one_pow, one_mul])
              rw [hprodImpl]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem maxNonnegativeIdentity_12 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : AlgImpl) (hvImpl : SubMatrixRelEqCases D v)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : CondSuccCondition D w v) : maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v := by
  have n0 := hvImpl.ne 0
  have n1 := hvImpl.ne 1
  have toNNRealSubmodule := hvImpl.ne 3
  have hbe : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have coeffInProof_53 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have h01Impl : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have p3Impl : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)
  obtain ⟨hnA, hscImpl⟩ := maxIdentity_248 w v h01Impl h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have e3Impl : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hEquivIdentity_13 : maxCoordinateValuation w (v ∘ Equiv.swap 0 1) = maxCoordinateValuation w v :=
    univIdentity_93 (fun i => w (v i)) (Equiv.swap 0 1)
  have valuationEp : maxWronskianRatio D w (v ∘ Equiv.swap 0 1) = maxWronskianRatio D w v := (iffArithmeticIdentityHback D w v (Equiv.swap 0 1)).1
  have hEquivIdentity_10 : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [hEquivIdentity_13, e0, e1]
    congr 1
    rw [subringIdentityEqSub_10 D n1 n0, subringIdentityEqSub_10 D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have hEquivIdentity_12 : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [hEquivIdentity_13, e2, e3Impl]
  have hnn' : pairedWronskianRatio D w (v ∘ Equiv.swap 0 1) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio
    rw [hEquivIdentity_10, hEquivIdentity_12]
  have hScIdentity_6 : smallerPairValuationRatio w (v ∘ Equiv.swap 0 1) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    rw [hEquivIdentity_13, e0, e1, e2, e3Impl, max_comm (w (v 1))]
  have hSubEqMvPolynomial : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : CondSuccCondition D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', valuationEp]; exact hn, ?_, ?_⟩
    · rw [hSubEqMvPolynomial, e1, h01Impl]; exact hb1
    · rw [hSubEqMvPolynomial, e3Impl]; exact coeffInProof_53
  have hEquivIdentity_3 : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : maxNonnegative D w δ v = w ((∏ i, v i) * nonnegativeMaxNonnegative D δ v ^ 7) * maxCoordinateValuation w v ^ 3 := by
    unfold maxNonnegative; rw [if_pos hN]
  have hLeAntisymmIdentity : maxNonnegative D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1) ^ 7) * maxCoordinateValuation w v ^ 3 := by
    unfold maxNonnegative; rw [if_pos hN', hEquivIdentity_3, hEquivIdentity_13]
  have hValueIdentity : smallerPairValuationRatio w v ≤ 1 := by
    rw [hscImpl, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have hScNeZero : smallerPairValuationRatio w v ≠ 0 := by
    rw [hscImpl]
    exact div_ne_zero (lt_min p1 p3Impl).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / maxCoordinateValuation w v ≤ smallerPairValuationRatio w v := by
    rw [hscImpl]; exact div_le_div_of_nonneg_right (le_min hb1.le coeffInProof_53.le) zero_le
  have logBound_15 : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * maxCoordinateValuation w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * maxCoordinateValuation w v ^ 3) ^ 14) ≤
      max ((maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7)
        (((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7) := by
    intro y hy
    rcases prodLeNonnegative D w v hvImpl h01Impl h23 y hy with h | h
    · have := powBoundInProof_1958 (maxWronskianRatio D w v) (pairedWronskianRatio D w v) (smallerPairValuationRatio w v) _ hn.le hValueIdentity h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := powBoundInProof_1491 (maxWronskianRatio D w v) (smallerPairValuationRatio w v) _ _ hScNeZero hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : maxNonnegative_2 D w δ v = max (max ((maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7)
      (((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7))
      (max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 6 * (w ((∏ i, v i) * nonnegativeMaxNonnegative D δ v ^ 7) * maxCoordinateValuation w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * nonnegativeMaxNonnegative D δ v ^ 7) * maxCoordinateValuation w v ^ 3) ^ 14)) := by
    unfold maxNonnegative_2; rw [hjs]
  have hz' : maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = max (max ((maxWronskianRatio D w v * pairedWronskianRatio D w v) ^ 7)
      (((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7))
      (max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 6 *
          (w ((∏ i, v i) * nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1) ^ 7) * maxCoordinateValuation w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1) ^ 7) * maxCoordinateValuation w v ^ 3) ^ 14)) := by
    unfold maxNonnegative_2; rw [hLeAntisymmIdentity, valuationEp, hnn', hScIdentity_6, hSubEqMvPolynomial, hEquivIdentity_13]
  by_cases hX : w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)) = w (nonnegativeMaxNonnegative D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * nonnegativeMaxNonnegative D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * jjImpl D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold nonnegativeMaxNonnegative; rw [e0, e1, e3Impl]
      rw [hX']
      exact wittVectorBound D w δ hap (v 0) (v 1) (v 3) n0 n1 toNNRealSubmodule hbe hb1.le h01Impl
    have hLamIdentity_11 : w ((v 1 / v 0) ^ 2 * nonnegativeMaxNonnegative D δ v) = w (nonnegativeMaxNonnegative D δ v) := by
      rw [map_mul, map_pow, map_div₀, h01Impl, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [hLamIdentity_11]; exact hX)] at hk
    have hy' : w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (nonnegativeMaxNonnegative D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← hLamIdentity_11]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (logBound_15 _ hy), max_eq_left (logBound_15 _ hy')]

theorem valueNeZero_348 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem subringIdentityIdentity_47 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityEqZero_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : subringIdentity D (a / a) = 0 := by
  simp [subringIdentity, div_self ha]

theorem unfoldSubringIdentityEq_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [subringIdentityIdentity_47 D (hu i) (hu j), subringIdentityIdentity_47 D (hu j) (hu i),
    show u j * u i * (subringIdentity D (u j) - subringIdentity D (u i)) ^ 7 =
      -(u i * u j * (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem subringIdentityLeMax_8 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (jjImpl D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (subringIdentity D b - subringIdentity D c) -
      (δ b / b - δ c / c) * (subringIdentity D a - subringIdentity D c)) / 2) ≤
      max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := valueNeZero_348 (K := K)
  have hw2Impl : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have hSingleIdentityDivisibility : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have getDInProof_2 : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : jjImpl D δ (a / c) (b / c) - ((δ a / a - δ c / c) * subringIdentity D (b / c) -
      (δ b / b - δ c / c) * subringIdentity D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * subringIdentity D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * subringIdentity D (b / c)) / 2 := by
    unfold jjImpl symbol subringIdentity
    field_simp
    ring
  rw [← subringIdentityIdentity_47 D hb hc, ← subringIdentityIdentity_47 D ha hc, key, map_div₀,
    div_le_iff₀ hw2Impl]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact getDInProof_2
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact hSingleIdentityDivisibility
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (subringIdentity D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (subringIdentity D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem valuePos_209 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < maxCoordinateValuation w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem leSupMemUnivLe_13 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem leAntisymmSupLeEq_16 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => leSupMemUnivLe_13 w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := leSupMemUnivLe_13 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem subringIdentityEqPow_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation w u ^ 4 =
      pp D w u i j * (w (u k * u l) / maxCoordinateValuation w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * subringIdentity D (u i / u j) ^ 7 =
      u i * u j * subringIdentity D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show maxCoordinateValuation w u ^ 4 = maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem powBoundInProof_1664 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / maxCoordinateValuation w u ^ 2 ≤ smallerPairValuationRatio w u := by
  have hn := valuePos_209 w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ maxCoordinateValuation w u :=
    max_le (max_le (leSupMemUnivLe_13 w u 0) (leSupMemUnivLe_13 w u 1))
      (max_le (leSupMemUnivLe_13 w u 2) (leSupMemUnivLe_13 w u 3))
  unfold smallerPairValuationRatio
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * maxCoordinateValuation w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem subringIdentityLeMax_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / maxCoordinateValuation w u ^ 2 ≤ smallerPairValuationRatio w u) :
    w ((∏ m, u m) * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation w u ^ 4 ≤
      max (smallerPairValuationRatio w u * maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  rw [subringIdentityEqPow_6 D w u i j k l hP, mul_comm (smallerPairValuationRatio w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem subringIdentityLeMax_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ pairedWronskianRatio D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation w u ^ 4 ≤
      max (smallerPairValuationRatio w u * maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  rw [subringIdentityEqPow_6 D w u i j k l hP]
  have hn := valuePos_209 w u hu 0
  have hr : w (u k * u l) / maxCoordinateValuation w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (leSupMemUnivLe_13 w u k) (leSupMemUnivLe_13 w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem subringIdentityLeMax_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation w u ^ 4 ≤
      max (smallerPairValuationRatio w u * maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  have h01Impl : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have h10Impl : pp D w u 1 0 ≤ pairedWronskianRatio D w u := (unfoldSubringIdentityEq_7 D w u hu 1 0).trans_le h01Impl
  have h23 : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ pairedWronskianRatio D w u := (unfoldSubringIdentityEq_7 D w u hu 3 2).trans_le h23
  have hLinearCombinationIdentity_2 := powBoundInProof_1664 w u hu 0 2 (by simp) (by simp)
  have hLinearCombinationIdentity := powBoundInProof_1664 w u hu 0 3 (by simp) (by simp)
  have hAddCommIdentity := powBoundInProof_1664 w u hu 1 2 (by simp) (by simp)
  have hAddCommIdentity_2 := powBoundInProof_1664 w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [subringIdentity])
    | (refine subringIdentityLeMax_18 D w u _ _ 2 3 ?_ h01Impl hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_18 D w u _ _ 2 3 ?_ h10Impl hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_18 D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_18 D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_11 D w u _ _ 0 2 ?_ hLinearCombinationIdentity_2; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_11 D w u _ _ 0 3 ?_ hLinearCombinationIdentity; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_11 D w u _ _ 1 2 ?_ hAddCommIdentity; simp only [Fin.prod_univ_four]; ring1)
    | (refine subringIdentityLeMax_11 D w u _ _ 1 3 ?_ hAddCommIdentity_2; simp only [Fin.prod_univ_four]; ring1)

theorem univLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2))) ^ 7 /
      maxCoordinateValuation w u ^ 4 ≤ max (smallerPairValuationRatio w u * maxWronskianRatio D w u) (pairedWronskianRatio D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (subringIdentity D (u c.1 / u c.2)))
  rw [hc]
  have := subringIdentityLeMax_10 D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem maxIdentity_214 {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem maxIdentity_290 (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem valuePos_196 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < smallerPairValuationRatio w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold smallerPairValuationRatio
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (valuePos_209 w u hu 0).ne')

theorem powBoundInProof_1464 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 14 ≤
      ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 := by
  have hscImpl := valuePos_196 w u hu
  have h1 : smallerPairValuationRatio w u ≤ w (u 0 + u 1) / maxCoordinateValuation w u := by
    unfold smallerPairValuationRatio; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : smallerPairValuationRatio w u ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5 = (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 2 := by
    rw [show smallerPairValuationRatio w u ^ 7 = smallerPairValuationRatio w u ^ 5 * smallerPairValuationRatio w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hscImpl.ne'), mul_pow]
  calc (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 14 = ((smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (smallerPairValuationRatio w u ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem maxLeAdd_5 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem ltOrGtOfNeMapAddEqOfLtLeftEq {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem minLeAdd_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (hn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold CondSuccCondition at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := maxLeAdd_5 w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (maxLeAdd_5 w (u 0) (u 1) (not_lt.mp h1))

theorem subringIdentityIdentity_221 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    subringIdentity D (a / c) = subringIdentity D (a / b) * (b / (a + b)) - subringIdentity D (c / d) * (d / (c + d)) := by
  rw [subringIdentityIdentity_47 D ha hc, subringIdentityIdentity_47 D ha hb, subringIdentityIdentity_47 D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold subringIdentity
  simp only [map_neg, map_add]
  field_simp
  ring

theorem oneBound_412 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ maxCoordinateValuation w u) (hs : maxCoordinateValuation w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem maxBound_184 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : maxCoordinateValuation w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := valuePos_209 w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have hAlgebraMapEqValuation : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : maxCoordinateValuation w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (subringIdentity D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * subringIdentity D (u i / u i') ^ 7) := by
    have e : u i * u j * (subringIdentity D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * subringIdentity D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (oneBound_412 w u _ _ (leSupMemUnivLe_13 w u j) hs hab)
      (pow_le_one' (oneBound_412 w u _ _ (leSupMemUnivLe_13 w u i') hs hab) 6)
  have hY : w (u i * u j * (subringIdentity D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * subringIdentity D (u j / u j') ^ 7) := by
    have e : u i * u j * (subringIdentity D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * subringIdentity D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (oneBound_412 w u _ _ (leSupMemUnivLe_13 w u i) hs' hAlgebraMapEqValuation)
      (pow_le_one' (oneBound_412 w u _ _ (leSupMemUnivLe_13 w u j') hs' hAlgebraMapEqValuation) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / maxCoordinateValuation w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [subringIdentityIdentity_221 D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem nonnegativeBound_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (hs : maxCoordinateValuation w u ≤ w (u 0 + u 1)) :
    maxWronskianRatio D w u ≤ pairedWronskianRatio D w u := by
  have hNeInProof := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : maxCoordinateValuation w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have h10Impl : maxCoordinateValuation w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : maxCoordinateValuation w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have invPosCastPosLt : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have hLowerIdentity : pp D w u 1 0 ≤ pairedWronskianRatio D w u := (unfoldSubringIdentityEq_7 D w u hNeInProof 1 0).trans_le invPosCastPosLt
  have hNonnegativeEqLeMaxRight : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have hPowEqPowSucc_3 : pp D w u 3 2 ≤ pairedWronskianRatio D w u := (unfoldSubringIdentityEq_7 D w u hNeInProof 3 2).trans_le hNonnegativeEqLeMaxRight
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (hNeInProof _)]; simp [subringIdentity])
    | exact invPosCastPosLt | exact hLowerIdentity | exact hNonnegativeEqLeMaxRight | exact hPowEqPowSucc_3
    | exact (maxBound_184 D w u hNeInProof 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le invPosCastPosLt hNonnegativeEqLeMaxRight)
    | exact (maxBound_184 D w u hNeInProof 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le invPosCastPosLt hPowEqPowSucc_3)
    | exact (maxBound_184 D w u hNeInProof 1 0 2 3 (by linear_combination heq) h10Impl).trans
        (max_le hLowerIdentity hNonnegativeEqLeMaxRight)
    | exact (maxBound_184 D w u hNeInProof 1 0 3 2 (by linear_combination heq) h10Impl).trans
        (max_le hLowerIdentity hPowEqPowSucc_3)
    | exact (maxBound_184 D w u hNeInProof 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le hNonnegativeEqLeMaxRight invPosCastPosLt)
    | exact (maxBound_184 D w u hNeInProof 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le hNonnegativeEqLeMaxRight hLowerIdentity)
    | exact (maxBound_184 D w u hNeInProof 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le hPowEqPowSucc_3 invPosCastPosLt)
    | exact (maxBound_184 D w u hNeInProof 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le hPowEqPowSucc_3 hLowerIdentity)

theorem subringIdentityLeUniv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (subringIdentity D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem mulBoundInProof_310 {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem addIdentity_1076 {F : Type} [Field F] (a0 a1 a2 a3 hLNonneg L1 L2 SubmoduleFinrankCondition M0 M1Impl M2 M3Impl : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((SubmoduleFinrankCondition - L1) * (M0 - M1Impl) - (hLNonneg - L1) * (M3Impl - M1Impl)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - M1Impl) - (hLNonneg -
        L1) * (M2 - M1Impl)) / 2) =
      (a1 * ((L1 - SubmoduleFinrankCondition) * (M0 - M3Impl) - (hLNonneg - SubmoduleFinrankCondition) * (M1Impl - M3Impl)) / 2 + a2 * ((L2 - SubmoduleFinrankCondition) * (M0 - M3Impl) -
          (hLNonneg - SubmoduleFinrankCondition) * (M2 - M3Impl)) / 2 -
        a0 * ((hLNonneg - SubmoduleFinrankCondition) * (M1Impl - M3Impl) - (L1 - SubmoduleFinrankCondition) * (M0 - M3Impl)) / 2 - a2 * ((L2 - SubmoduleFinrankCondition) * (M1Impl - M3Impl) -
            (L1 - SubmoduleFinrankCondition) * (M2 - M3Impl)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem equivIdentity_45 {F : Type} [Field F] (u : Fin 4 → F) :
    existsFrameFlat u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne]

theorem equivIdentityEq_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
  rw [equivIdentity_45, leAntisymmSupLeEq_16]

theorem prodIdentity_149 {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, existsFrameFlat u m = ∏ m, u m := by
  simp [existsFrameFlat, Fin.prod_univ_four]; ring

theorem maxNonnegativeEqMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (hn : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hN : ¬ CondSuccCondition D w u) :
    maxNonnegative_2 D w δ u = max (max ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
      (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7))
      (max (maxNonnegative D w δ u) (max (smallerPairValuationRatio w u * maxWronskianRatio D w u) (pairedWronskianRatio D w u)) ^ 14) := by
  unfold maxNonnegative_2
  exact maxIdentity_290 _ _ _ _ _ hn.le
    (powBoundInProof_1464 D w u hu.ne (minLeAdd_6 D w u hu hn hN))

theorem addLeE_2 {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 SubmoduleFinrankCondition M1Impl M2 M3Impl : F)
    (E : Γ) (hx : w (x - ((L1 - SubmoduleFinrankCondition) * (M2 - M3Impl) - (L2 - SubmoduleFinrankCondition) * (M1Impl - M3Impl)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (M3Impl - M2) - (SubmoduleFinrankCondition - L2) * (M1Impl - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - SubmoduleFinrankCondition) * (M2 - M3Impl) - (L2 - SubmoduleFinrankCondition) * (M1Impl - M3Impl)) / 2) +
    (y - ((L1 - L2) * (M3Impl - M2) - (SubmoduleFinrankCondition - L2) * (M1Impl - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem addLeE_3 {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 hLNonneg L1 L2 SubmoduleFinrankCondition M0 M1Impl M2 M3Impl : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (ha1Impl : w a1 ≤ w a3) (ha2Impl : w a2 ≤ w a3)
    (hx : w (x - ((SubmoduleFinrankCondition - L1) * (M0 - M1Impl) - (hLNonneg - L1) * (M3Impl - M1Impl)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - M1Impl) - (hLNonneg - L1) * (M2 - M1Impl)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - SubmoduleFinrankCondition) * (M0 - M3Impl) - (hLNonneg - SubmoduleFinrankCondition) * (M1Impl - M3Impl)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - SubmoduleFinrankCondition) * (M0 - M3Impl) - (hLNonneg - SubmoduleFinrankCondition) * (M2 - M3Impl)) / 2) ≤ E)
    (hr1 : w (r1 - ((hLNonneg - SubmoduleFinrankCondition) * (M1Impl - M3Impl) - (L1 - SubmoduleFinrankCondition) * (M0 - M3Impl)) / 2) ≤ E)
    (hr2Impl : w (r2 - ((L2 - SubmoduleFinrankCondition) * (M1Impl - M3Impl) - (L1 - SubmoduleFinrankCondition) * (M2 - M3Impl)) / 2) ≤ E)
    (hk1Impl : w (a1 * p1 + a2 * p2) ≤ E * w a3) (hk2Impl : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have hidImpl := addIdentity_1076 a0 a1 a2 a3 hLNonneg L1 L2 SubmoduleFinrankCondition M0 M1Impl M2 M3Impl h h3
  rw [show x + a2 / a3 * y = (x - ((SubmoduleFinrankCondition - L1) * (M0 - M1Impl) - (hLNonneg - L1) * (M3Impl - M1Impl)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - M1Impl) - (hLNonneg - L1) * (M2 - M1Impl)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - SubmoduleFinrankCondition) * (M0 - M3Impl) - (hLNonneg - SubmoduleFinrankCondition) * (M1Impl - M3Impl)) / 2) -
        a2 * (p2 - ((L2 - SubmoduleFinrankCondition) * (M0 - M3Impl) - (hLNonneg - SubmoduleFinrankCondition) * (M2 - M3Impl)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((hLNonneg - SubmoduleFinrankCondition) * (M1Impl - M3Impl) - (L1 - SubmoduleFinrankCondition) * (M0 - M3Impl)) / 2) +
        a2 * (r2 - ((L2 - SubmoduleFinrankCondition) * (M1Impl - M3Impl) - (L1 - SubmoduleFinrankCondition) * (M2 - M3Impl)) / 2)) / a3 by
      linear_combination hidImpl]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w hk1Impl ?_) ?_) hk2Impl) ?_) ?_
    · exact mulBoundInProof_310 w _ _ _ _ ha1Impl hp1
    · exact mulBoundInProof_310 w _ _ _ _ ha2Impl hp2
    · exact mulBoundInProof_310 w _ _ _ _ ha0 hr1
    · exact mulBoundInProof_310 w _ _ _ _ ha2Impl hr2Impl

theorem maxNonnegativeIdentity_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : AlgImpl) (hvImpl : SubMatrixRelEqCases D v)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : ¬ CondSuccCondition D w v) : maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v := by
  have hNeInProof := hvImpl.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have e3Impl : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : SubMatrixRelEqCases D (v ∘ Equiv.swap 2 3) := (iffArithmeticIdentityHback D w v (Equiv.swap 2 3)).2.2 hvImpl
  have hnA : maxCoordinateValuation w (v ∘ Equiv.swap 2 3) = maxCoordinateValuation w v := leAntisymmSupLeEq_16 w v _
  have hep : maxWronskianRatio D w (v ∘ Equiv.swap 2 3) = maxWronskianRatio D w v := (iffArithmeticIdentityHback D w v (Equiv.swap 2 3)).1
  have hPowBound_94 : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have hPowBound_93 : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← unfoldSubringIdentityEq_7 D w v hNeInProof 3 2]; unfold pp; rw [e2, e3Impl, hnA]
  have hnn : pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) = pairedWronskianRatio D w v := by unfold pairedWronskianRatio; rw [hPowBound_94, hPowBound_93]
  have hscImpl : smallerPairValuationRatio w (v ∘ Equiv.swap 2 3) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio; rw [e0, e1, e2, e3Impl, hnA, max_comm (w (v 3))]
  have hprodImpl : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, e3Impl]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ CondSuccCondition D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold CondSuccCondition at h ⊢
    rw [hnn, hep, e0, e1, e3Impl] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [ltOrGtOfNeMapAddEqOfLtLeftEq w (v 2) (v 3) this]; exact h.2.2
  have hn' : pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) < maxWronskianRatio D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [maxNonnegativeEqMax_3 D w δ _ hv' hn' hN', maxNonnegativeEqMax_3 D w δ v hvImpl hn hN,
    hep, hnn, hscImpl, hnA, e0, e1]
  suffices hjs : max (maxNonnegative D w δ (v ∘ Equiv.swap 2 3)) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) =
      max (maxNonnegative D w δ v) (max (smallerPairValuationRatio w v * maxWronskianRatio D w v) (pairedWronskianRatio D w v)) by rw [hjs]
  have mvPowerSeriesPderiv := univLeMax D w v hNeInProof
  unfold maxNonnegative
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = maxCoordinateValuation w v
  · rw [if_pos h0, if_pos h0]
    unfold matrixIdentityEqToP
    rw [hprodImpl, hnA, e1, e2, e3Impl]
    refine (maxIdentity_214 w _ _ _ _ _ _ 1 (by simp) ?_ mvPowerSeriesPderiv).symm
    have h1 := subringIdentityLeMax_8 D w δ hap (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
    have h2 := subringIdentityLeMax_8 D w δ hap (hNeInProof 1) (hNeInProof 3) (hNeInProof 2)
    exact addLeE_2 w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (subringIdentityLeUniv D w v 1 3) (subringIdentityLeUniv D w v 2 3)))
      (h2.trans (max_le (subringIdentityLeUniv D w v 1 2) (subringIdentityLeUniv D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have hlt0 : w (v 0) < maxCoordinateValuation w v := lt_of_le_of_ne (leSupMemUnivLe_13 w v 0) h0
    have hlt : w (v 0 + v 1) < maxCoordinateValuation w v := by
      by_contra hc
      exact (not_le.mpr hn) (nonnegativeBound_10 D w v hvImpl (not_lt.mp hc))
    have hlt1 : w (v 1) < maxCoordinateValuation w v := by
      refine lt_of_le_of_ne (leSupMemUnivLe_13 w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ hlt0)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have hAddEqValuation_10 : w (v 2 + v 3) < maxCoordinateValuation w v := by rw [h23, Valuation.map_neg]; exact hlt
    have hMapDivIdentity_3 : w (v 2) = maxCoordinateValuation w v ∧ w (v 3) = maxCoordinateValuation w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change maxCoordinateValuation w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt hlt0)
      · exact absurd hi.symm (ne_of_lt hlt1)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have h3Impl : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (leSupMemUnivLe_13 w v 3) h3
        rw [w.map_add_eq_of_lt_left h3Impl, ← hi] at hAddEqValuation_10
        exact lt_irrefl _ hAddEqValuation_10
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (leSupMemUnivLe_13 w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at hAddEqValuation_10
        exact lt_irrefl _ hAddEqValuation_10
    have hValuationIdentity_108 : 0 < w (v 3) := (Valuation.pos_iff w).mpr (hNeInProof 3)
    have singleIdentity : matrixIdentityEqToP D w δ (existsFrameFlat v) =
        w ((∏ m, v m) * jjImpl D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / maxCoordinateValuation w v ^ 4 := by
      unfold matrixIdentityEqToP; rw [prodIdentity_149, equivIdentityEq_3]; rfl
    have ea' : matrixIdentityEqToP D w δ (existsFrameFlat (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * jjImpl D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / maxCoordinateValuation w v ^ 4 := by
      unfold matrixIdentityEqToP; rw [prodIdentity_149, equivIdentityEq_3, hprodImpl, hnA]; rfl
    rw [singleIdentity, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, hMapDivIdentity_3.1, hMapDivIdentity_3.2, div_self (valuePos_209 w v hNeInProof 0).ne']
    refine (maxIdentity_214 w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ mvPowerSeriesPderiv).symm
    have k1Impl : w (v 1 * jjImpl D δ (v 1 / v 3) (v 0 / v 3) + v 2 * jjImpl D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * subringIdentity D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((iffArithmeticIdentityHback D w v _).2.2 hvImpl) w δ q hw hap hfr
        (by rw [leAntisymmSupLeEq_16]; simpa [Equiv.swap_apply_of_ne_of_ne] using hMapDivIdentity_3.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have k2Impl : w (v 0 * jjImpl D δ (v 0 / v 3) (v 1 / v 3) + v 2 * jjImpl D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * subringIdentity D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((iffArithmeticIdentityHback D w v _).2.2 hvImpl) w δ q hw hap hfr
        (by rw [leAntisymmSupLeEq_16]; simpa [Equiv.swap_apply_of_ne_of_ne] using hMapDivIdentity_3.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := subringIdentityLeMax_8 D w δ hap (hNeInProof 3) (hNeInProof 0) (hNeInProof 1)
    have hy := subringIdentityLeMax_8 D w δ hap (hNeInProof 2) (hNeInProof 0) (hNeInProof 1)
    have b1Impl := subringIdentityLeMax_8 D w δ hap (hNeInProof 1) (hNeInProof 0) (hNeInProof 3)
    have b2Impl := subringIdentityLeMax_8 D w δ hap (hNeInProof 2) (hNeInProof 0) (hNeInProof 3)
    have c1 := subringIdentityLeMax_8 D w δ hap (hNeInProof 0) (hNeInProof 1) (hNeInProof 3)
    have c2 := subringIdentityLeMax_8 D w δ hap (hNeInProof 2) (hNeInProof 1) (hNeInProof 3)
    have hPowBound_4 : ∀ i, w (v i) ≤ w (v 3) := fun i => hMapDivIdentity_3.2 ▸ leSupMemUnivLe_13 w v i
    have lo := subringIdentityLeUniv D w v
    exact addLeE_3 w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (hNeInProof 3) hζ
      (hPowBound_4 0) (hPowBound_4 1) (hPowBound_4 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (b1Impl.trans (max_le (lo 1 3) (lo 0 3)))
      (b2Impl.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (k1Impl.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (k2Impl.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem maxBound_104 (maxWronskianRatio normedFieldEqNorm mvPolynomialInProof_9 τ j : Γ) (hNeInProof : normedFieldEqNorm ≤ maxWronskianRatio) (hs1 : mvPolynomialInProof_9 ≤ 1) (hτ : τ ≤ mvPolynomialInProof_9)
    (hs0 : mvPolynomialInProof_9 ≠ 0) (hj : j ≤ max normedFieldEqNorm ((τ / mvPolynomialInProof_9) ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio))) :
    max ((mvPolynomialInProof_9 * maxWronskianRatio) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((maxWronskianRatio * normedFieldEqNorm) ^ 7) ((τ ^ 7 * maxWronskianRatio ^ 2 / mvPolynomialInProof_9 ^ 5) ^ 7) := by
  have h0 : 0 < mvPolynomialInProof_9 := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * mvPolynomialInProof_9 := ⟨τ / mvPolynomialInProof_9, (div_mul_cancel₀ τ hs0).symm⟩
  have algebraMapInProof_148 : ρ ≤ 1 := by
    have : ρ * mvPolynomialInProof_9 ≤ 1 * mvPolynomialInProof_9 := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * mvPolynomialInProof_9 / mvPolynomialInProof_9 = ρ := by field_simp
  have hT : ((ρ * mvPolynomialInProof_9) ^ 7 * maxWronskianRatio ^ 2 / mvPolynomialInProof_9 ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have constantZeroNumberField : mvPolynomialInProof_9 * maxWronskianRatio ≤ maxWronskianRatio := by simpa using mul_le_mul_left hs1 maxWronskianRatio
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (mvPolynomialInProof_9 * maxWronskianRatio) ^ 6 * j ^ 8 ≤ maxWronskianRatio ^ 6 * (normedFieldEqNorm ^ 7 * normedFieldEqNorm) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' constantZeroNumberField 6) (pow_le_pow_left' h 8)
        _ ≤ maxWronskianRatio ^ 6 * (normedFieldEqNorm ^ 7 * maxWronskianRatio) := mul_le_mul_right (mul_le_mul_right hNeInProof _) _
        _ = (maxWronskianRatio * normedFieldEqNorm) ^ 7 := by field_simp
    · calc j ^ 14 ≤ normedFieldEqNorm ^ 7 * normedFieldEqNorm ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ maxWronskianRatio ^ 7 * normedFieldEqNorm ^ 7 := mul_le_mul_left (pow_le_pow_left' hNeInProof 7) _
        _ = (maxWronskianRatio * normedFieldEqNorm) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' algebraMapInProof_148 7
    apply max_le
    · calc (mvPolynomialInProof_9 * maxWronskianRatio) ^ 6 * j ^ 8 ≤ (mvPolynomialInProof_9 * maxWronskianRatio) ^ 6 * (ρ ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (mvPolynomialInProof_9 * maxWronskianRatio) ^ 14 := one_mul _

theorem powLeMax_60 (a c t n acRflInProof acRflInProof_2 acRflInProof_6 acRflInProof_3 W maxWronskianRatio normedFieldEqNorm : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (hPowBound_94 : a * a * acRflInProof ^ 7 / n ^ 2 ≤ normedFieldEqNorm)
    (hPowBound_93 : c * c * acRflInProof_2 ^ 7 / n ^ 2 ≤ normedFieldEqNorm) (coprimeInProof_18 : a * c * acRflInProof_6 ^ 7 / n ^ 2 ≤ maxWronskianRatio)
    (hPowBound_90 : a * c * acRflInProof_3 ^ 7 / n ^ 2 ≤ maxWronskianRatio) (hr1 : a * acRflInProof ≤ max (c * acRflInProof_2) (t * acRflInProof_3))
    (hr2Impl : c * acRflInProof_2 ≤ max (a * acRflInProof) (t * acRflInProof_3))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * acRflInProof) (c ^ 2 * acRflInProof_2)) (max (t * c * acRflInProof_3) (t * c * acRflInProof_6))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max normedFieldEqNorm ((t / n / (min a c / n)) ^ 7 * (min a c / n * maxWronskianRatio)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have hn0Impl : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have hPowLeMul_8 : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ maxWronskianRatio → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * maxWronskianRatio) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * maxWronskianRatio * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * maxWronskianRatio) := by rw [hm]; field_simp
  have generalType_3 : n = c → c * W ≤ acRflInProof → a * a * c * c * W ^ 7 * n ^ 3 ≤ normedFieldEqNorm := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * acRflInProof ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ normedFieldEqNorm := hPowBound_94
  have generalType : n = a → a * W ≤ acRflInProof_2 → a * a * c * c * W ^ 7 * n ^ 3 ≤ normedFieldEqNorm := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * acRflInProof_2 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ normedFieldEqNorm := hPowBound_93
  have isAdicCompleteIdeal_2 : a * c ^ 2 * W ≤ c * a * acRflInProof → c * W ≤ acRflInProof := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * acRflInProof := h
            _ = acRflInProof * (a * c) := by ac_rfl)
  have cBImpl : a * c ^ 2 * W ≤ c ^ 2 * acRflInProof_2 → a * W ≤ acRflInProof_2 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * acRflInProof_2 := h
            _ = acRflInProof_2 * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (generalType_3 (by rw [hn, max_eq_right hac]) (isAdicCompleteIdeal_2 h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (generalType hna (cBImpl ?_))
          calc a * c ^ 2 * W ≤ c * a * acRflInProof := h
            _ = c * (a * acRflInProof) := mul_assoc _ _ _
            _ ≤ c * (c * acRflInProof_2) := mul_le_mul_right r _
            _ = c ^ 2 * acRflInProof_2 := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (hPowLeMul_8 acRflInProof_3 hPowBound_90 ?_)
          calc a * c ^ 2 * W ≤ c * a * acRflInProof := h
            _ = c * (a * acRflInProof) := mul_assoc _ _ _
            _ ≤ c * (t * acRflInProof_3) := mul_le_mul_right r _
            _ = t * c * acRflInProof_3 := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (generalType (by rw [hn, max_eq_left hca]) (cBImpl h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 hr2Impl with r | r
        · refine le_max_of_le_left (generalType_3 hnc (isAdicCompleteIdeal_2 ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * acRflInProof_2 := h
            _ = c * (c * acRflInProof_2) := by rw [sq, mul_assoc]
            _ ≤ c * (a * acRflInProof) := mul_le_mul_right r _
            _ = c * a * acRflInProof := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (hPowLeMul_8 acRflInProof_3 hPowBound_90 ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * acRflInProof_2 := h
            _ = c * (c * acRflInProof_2) := by rw [sq, mul_assoc]
            _ ≤ c * (t * acRflInProof_3) := mul_le_mul_right r _
            _ = t * c * acRflInProof_3 := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (hPowLeMul_8 acRflInProof_3 hPowBound_90 h)
    · exact le_max_of_le_right (hPowLeMul_8 acRflInProof_6 coprimeInProof_18 h)

theorem mulEqSubringIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * subringIdentity D (x / y)) := by
  unfold subringIdentity; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem subringIdentityIdentity_157 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (y / x) = -subringIdentity D (x / y) := by
  unfold subringIdentity; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem subringIdentityEqZero_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (hNeInProof : ∀ i, u i ≠ 0) :
    u 0 * subringIdentity D (u 0 / u 1) + u 2 * subringIdentity D (u 2 / u 3) + (u 0 + u 1) * subringIdentity D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have key : u 0 * subringIdentity D (u 0 / u 1) + u 2 * subringIdentity D (u 2 / u 3) + (u 0 + u 1) * subringIdentity D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold subringIdentity; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem powEqAdd_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (hZImpl : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * jjImpl D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * jjImpl D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold jjImpl symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem addLeMax_57 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem mulBoundInProof_352 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (X Z : F) (hZImpl : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X hZImpl, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 hZImpl)] at h
  simpa using h

theorem unfoldLeAntisymmEq_4 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem maxNonnegativeIdentity_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : AlgImpl) (hvImpl : SubMatrixRelEqCases D v)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : CondSuccCondition D w v) : maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  obtain ⟨hn', h01Impl, hAddNeZero_2⟩ := hN
  have hNeInProof := hvImpl.ne
  have hS0 : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have e3Impl : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at h01Impl
    exact (not_lt.2 (le_max_right _ _)) h01Impl
  have hAddEqLinearCombination : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have hMapDivIdentity_3 : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [hAddEqLinearCombination, Valuation.map_neg] at this
    rw [this] at hAddNeZero_2
    exact (not_lt.2 (le_max_right _ _)) hAddNeZero_2
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  have hnA : maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, hMapDivIdentity_3]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have hn0Impl : maxCoordinateValuation w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have hEquivIdentity_13 : maxCoordinateValuation w (v ∘ Equiv.swap 2 3) = maxCoordinateValuation w v := unfoldLeAntisymmEq_4 w v _
  have valuationEp : maxWronskianRatio D w (v ∘ Equiv.swap 2 3) = maxWronskianRatio D w v := (iffArithmeticIdentityHback D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7 / maxCoordinateValuation w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have hSubringIdentityIdentity_46 : w (subringIdentity D (v 3 / v 2)) = w (subringIdentity D (v 2 / v 3)) := by
    rw [subringIdentityIdentity_157 D (v 2) (v 3) (hNeInProof 2) (hNeInProof 3), Valuation.map_neg]
  have hnn' : pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) = pairedWronskianRatio D w v := by
    unfold pairedWronskianRatio; simp only [hpp]; rw [hEquivIdentity_13, e0, e1, e2, e3Impl, hSubringIdentityIdentity_46, mul_comm (w (v 3))]
  have hScIdentity_6 : smallerPairValuationRatio w (v ∘ Equiv.swap 2 3) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio; rw [hEquivIdentity_13, e0, e1, e2, e3Impl, max_comm (w (v 3))]
  have hscImpl : smallerPairValuationRatio w v = min (w (v 1)) (w (v 3)) / maxCoordinateValuation w v := by
    unfold smallerPairValuationRatio; rw [hw01, hMapDivIdentity_3, max_self, max_self]
  have hN' : CondSuccCondition D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', valuationEp]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact h01Impl
    · rw [e0, e1, e3Impl, hMapDivIdentity_3]; exact hAddNeZero_2
  have hjs : maxNonnegative D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (nonnegativeMaxNonnegative D δ v) ^ 7 *
      maxCoordinateValuation w v ^ 3 := by
    unfold maxNonnegative; rw [if_pos ⟨hn', h01Impl, hAddNeZero_2⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, hMapDivIdentity_3]
  have hLeAntisymmIdentity : maxNonnegative D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) ^ 7 * maxCoordinateValuation w v ^ 3 := by
    unfold maxNonnegative; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, e3Impl, hw01, hMapDivIdentity_3, hEquivIdentity_13]
  have hJ' : nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * jjImpl D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold nonnegativeMaxNonnegative; rw [e0, e1, e3Impl]
  have hJImpl : nonnegativeMaxNonnegative D δ v = (v 0 + v 1) * jjImpl D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have hidImpl := powEqAdd_31 D δ (v 1) (v 0 + v 1) (v 3) (v 2) (hNeInProof 1) hS0 (hNeInProof 3) (hNeInProof 2) h2
    (by linear_combination hs)
  rw [← hJ', ← hJImpl] at hidImpl
  have hLtInProof_14 : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * subringIdentity D (v 0 / v 1)) := by
    rw [← mulEqSubringIdentity_5 D _ _ (hNeInProof 0) (hNeInProof 1), map_add]; ring
  have hAddEqLinearCombination_2 : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have hProdsEqCardImageLe : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * subringIdentity D (v 2 / v 3)) := by
    rw [← mulEqSubringIdentity_5 D _ _ (hNeInProof 2) (hNeInProof 3), hAddEqLinearCombination_2]; simp only [map_neg, map_add]; ring
  have hAddCommIdentity_2 : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * subringIdentity D (v 1 / v 3) := by
    linear_combination -(mulEqSubringIdentity_5 D _ _ (hNeInProof 1) (hNeInProof 3))
  have hAddEqSubringIdentity_2 : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * subringIdentity D (v 2 / v 3) := by
    have h := mulEqSubringIdentity_5 D _ _ (hNeInProof 2) (hNeInProof 3)
    rw [hAddEqLinearCombination_2]; simp only [map_neg, map_add]; linear_combination -h
  have hAddCommIdentity : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * subringIdentity D (v 1 / v 2) := by
    linear_combination -(mulEqSubringIdentity_5 D _ _ (hNeInProof 1) (hNeInProof 2))
  rw [hLtInProof_14, hProdsEqCardImageLe, hAddCommIdentity_2, hAddEqSubringIdentity_2, hAddCommIdentity] at hidImpl
  have hk := addLeMax_57 w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right hAddNeZero_2.le] at hk
  have hm1 := mulBoundInProof_352 w δ hap (v 1) (v 3) (hNeInProof 3)
  have hm2Impl := mulBoundInProof_352 w δ hap (v 0 + v 1) (v 3) (hNeInProof 3)
  have hAStrictBound := mulBoundInProof_352 w δ hap (v 1) (v 2) (hNeInProof 2)
  have hMulLeMulOfNonnegLeftIdentity_9 := mulBoundInProof_352 w δ hap (v 0 + v 1) (v 2) (hNeInProof 2)
  set SSImpl := nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + nonnegativeMaxNonnegative D δ v * v 3 ^ 2 with extInProof_4
  have hG : w (2 * v 1 ^ 2 * SSImpl) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (subringIdentity D (v 0 / v 1))) (w (v 3) ^ 2 * w (subringIdentity D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (subringIdentity D (v 1 / v 2))))) := by
    rw [hidImpl]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (subringIdentity D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (subringIdentity D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hMapDivIdentity_3]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (subringIdentity D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (subringIdentity D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3))) :=
            mul_le_mul_left hm2Impl _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, hMapDivIdentity_3]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (subringIdentity D (v 2 / v 3))) :=
            mul_le_mul_left hAStrictBound _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (subringIdentity D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, hMapDivIdentity_3]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (subringIdentity D (v 1 / v 2))) :=
            mul_le_mul_left hMulLeMulOfNonnegLeftIdentity_9 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (subringIdentity D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (subringIdentity D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (subringIdentity D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (subringIdentity D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w SSImpl ≤ R := by
    have e : w (2 * v 1 ^ 2 * SSImpl) = w (v 1) * w SSImpl * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w SSImpl * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero hw2Impl ha))).1 hG'
  by_cases hbig : R < w (v 1) * (w (nonnegativeMaxNonnegative D δ v) * w (v 3) ^ 2)
  · have hlt : w SSImpl < w (nonnegativeMaxNonnegative D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) hbig) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(nonnegativeMaxNonnegative D δ v * v 3 ^ 2))
      (y := nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, hMapDivIdentity_3] at heq
    have hMulIdentity_14 : w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) = w (nonnegativeMaxNonnegative D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold maxNonnegative_2
    rw [hLeAntisymmIdentity, hjs, hMulIdentity_14, valuationEp, hnn', hScIdentity_6, hEquivIdentity_13, e0, e1]
  · rw [not_lt] at hbig
    have hW : w (v 1) * w (v 3) ^ 2 * w (nonnegativeMaxNonnegative D δ v) ≤ R := by
      calc _ = w (v 1) * (w (nonnegativeMaxNonnegative D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := hbig
    have hW' : w (v 1) * w (v 3) ^ 2 * w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w SSImpl (nonnegativeMaxNonnegative D δ v * v 3 ^ 2)
      have e : SSImpl - nonnegativeMaxNonnegative D δ v * v 3 ^ 2 = nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [extInProof_4]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [hMapDivIdentity_3] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w SSImpl := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (nonnegativeMaxNonnegative D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (nonnegativeMaxNonnegative D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := hbig
    have hPowBound_94 : w (v 1) * w (v 1) * w (subringIdentity D (v 0 / v 1)) ^ 7 / maxCoordinateValuation w v ^ 2 ≤ pairedWronskianRatio D w v := by
      unfold pairedWronskianRatio; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have hPowBound_93 : w (v 3) * w (v 3) * w (subringIdentity D (v 2 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 2 ≤ pairedWronskianRatio D w v := by
      unfold pairedWronskianRatio; rw [hpp, hpp, hw01, hMapDivIdentity_3]; exact le_max_right _ _
    have coprimeInProof_18 : w (v 1) * w (v 3) * w (subringIdentity D (v 1 / v 2)) ^ 7 / maxCoordinateValuation w v ^ 2 ≤ maxWronskianRatio D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, hMapDivIdentity_3]
        _ ≤ maxWronskianRatio D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have hPowBound_90 : w (v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 2 ≤ maxWronskianRatio D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ maxWronskianRatio D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := subringIdentityEqZero_12 D v hs hNeInProof
    have hr1 : w (v 1) * w (subringIdentity D (v 0 / v 1)) ≤
        max (w (v 3) * w (subringIdentity D (v 2 / v 3))) (w (v 0 + v 1) * w (subringIdentity D (v 1 / v 3))) := by
      have h : w (v 0 * subringIdentity D (v 0 / v 1)) ≤ max (w (v 2 * subringIdentity D (v 2 / v 3)))
          (w ((v 0 + v 1) * subringIdentity D (v 1 / v 3))) := by
        rw [show v 0 * subringIdentity D (v 0 / v 1) = -(v 2 * subringIdentity D (v 2 / v 3) +
          (v 0 + v 1) * subringIdentity D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, hMapDivIdentity_3] at h; exact h
    have hr2Impl : w (v 3) * w (subringIdentity D (v 2 / v 3)) ≤
        max (w (v 1) * w (subringIdentity D (v 0 / v 1))) (w (v 0 + v 1) * w (subringIdentity D (v 1 / v 3))) := by
      have h : w (v 2 * subringIdentity D (v 2 / v 3)) ≤ max (w (v 0 * subringIdentity D (v 0 / v 1)))
          (w ((v 0 + v 1) * subringIdentity D (v 1 / v 3))) := by
        rw [show v 2 * subringIdentity D (v 2 / v 3) = -(v 0 * subringIdentity D (v 0 / v 1) +
          (v 0 + v 1) * subringIdentity D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, hMapDivIdentity_3] at h; exact h
    have hb := powLeMax_60 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (maxCoordinateValuation w v) _ _ _ _ _
      (maxWronskianRatio D w v) (pairedWronskianRatio D w v) ha hc hnA hPowBound_94 hPowBound_93 coprimeInProof_18 hPowBound_90 hr1 hr2Impl hW
    have hb' := powLeMax_60 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (maxCoordinateValuation w v) _ _ _ _ _
      (maxWronskianRatio D w v) (pairedWronskianRatio D w v) ha hc hnA hPowBound_94 hPowBound_93 coprimeInProof_18 hPowBound_90 hr1 hr2Impl hW'
    have hs1 : smallerPairValuationRatio w v ≤ 1 := by
      rw [hscImpl, div_le_iff₀ (zero_lt_iff.2 hn0Impl), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / maxCoordinateValuation w v ≤ smallerPairValuationRatio w v := by
      rw [hscImpl, div_le_div_iff₀ (zero_lt_iff.2 hn0Impl) (zero_lt_iff.2 hn0Impl)]
      exact mul_le_mul_left (le_min h01Impl.le hAddNeZero_2.le) _
    have hs0 : smallerPairValuationRatio w v ≠ 0 := by
      rw [hscImpl]; refine div_ne_zero ?_ hn0Impl
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := maxBound_104 (maxWronskianRatio D w v) (pairedWronskianRatio D w v) (smallerPairValuationRatio w v) (w (v 0 + v 1) / maxCoordinateValuation w v)
      (maxNonnegative D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, hscImpl]; exact hb)
    have hab' := maxBound_104 (maxWronskianRatio D w v) (pairedWronskianRatio D w v) (smallerPairValuationRatio w v) (w (v 0 + v 1) / maxCoordinateValuation w v)
      (maxNonnegative D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [hLeAntisymmIdentity, hscImpl]; exact hb')
    unfold maxNonnegative_2
    rw [valuationEp, hnn', hScIdentity_6, hEquivIdentity_13, e0, e1, max_eq_left hab, max_eq_left hab']

theorem subringIdentityEqSub_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = D x / x - D y / y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * subringIdentity D (x / y) ^ 7) = w (y * x * subringIdentity D (y / x) ^ 7) := by
  rw [subringIdentityEqSub_5 D x y hx hy, subringIdentityEqSub_5 D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem subringIdentityBound_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (haW : w a ≤ W) (hbW : w b ≤ W)
    (hcWImpl : w c ≤ W) (distInProof_16 : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * subringIdentity D (a / c) ^ 7) ≤ w (a * b * subringIdentity D (a / b) ^ 7) ∨
      w (a * c * subringIdentity D (a / c) ^ 7) ≤ w (c * d * subringIdentity D (c / d) ^ 7) := by
  have hidImpl : (a + b) * subringIdentity D (a / c) = b * subringIdentity D (a / b) + d * subringIdentity D (c / d) := by
    rw [subringIdentityEqSub_5 D a c ha hc, subringIdentityEqSub_5 D a b ha hb, subringIdentityEqSub_5 D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have hvImpl : w (a + b) * w (subringIdentity D (a / c)) ≤
      max (w b * w (subringIdentity D (a / b))) (w d * w (subringIdentity D (c / d))) := by
    rw [← map_mul, hidImpl, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hPowNePowNeZero_20 : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ hPowNePowNeZero_20 x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ hPowNePowNeZero_20 y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) hvImpl) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (subringIdentity D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (subringIdentity D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (subringIdentity D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (subringIdentity D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (subringIdentity D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' hcWImpl (pow_le_pow_left' hbW 6)
  · right
    apply cancel
    calc w a * w c * w (subringIdentity D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (subringIdentity D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (subringIdentity D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (subringIdentity D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (subringIdentity D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' haW (pow_le_pow_left' distInProof_16 6)

theorem addStrictBound_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v) :
    w (v 0 + v 1) < maxCoordinateValuation w v := by
  by_contra hgeImpl
  rw [not_lt] at hgeImpl
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have hi : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : maxCoordinateValuation w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hvImpl.ne 0))) (hi 0)).ne'
  have hsq : 0 < maxCoordinateValuation w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have hValueNeZero_23 : maxCoordinateValuation w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have hAddEqValuation_3 : maxCoordinateValuation w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have hLe_89 : maxCoordinateValuation w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [subringIdentityIdentity_41 D w (v i) (v j) (hvImpl.ne i) (hvImpl.ne j)]
  have h01Impl : pp D w v 0 1 ≤ pairedWronskianRatio D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
  have h10Impl : pp D w v 1 0 ≤ pairedWronskianRatio D w v := by rw [hsym]; exact h01Impl
  have h32 : pp D w v 3 2 ≤ pairedWronskianRatio D w v := by rw [hsym]; exact h23
  have hcaseImpl : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → maxCoordinateValuation w v ≤ w (v a + v b) →
      pp D w v a b ≤ pairedWronskianRatio D w v → pp D w v c d ≤ pairedWronskianRatio D w v → pp D w v a c ≤ pairedWronskianRatio D w v := by
    intro a b c d hs hab hb hd
    rcases subringIdentityBound_17 D w (v a) (v b) (v c) (v d) (hvImpl.ne a) (hvImpl.ne b) (hvImpl.ne c) (hvImpl.ne d)
      hs (maxCoordinateValuation w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ pairedWronskianRatio D w v := fun i => by
    simp [pp, subringIdentity, div_self (hvImpl.ne i)]
  have hallImpl : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ pairedWronskianRatio D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact h01Impl
    · exact hcaseImpl 0 1 2 3 (by linear_combination h4) hgeImpl h01Impl h23
    · exact hcaseImpl 0 1 3 2 (by linear_combination h4) hgeImpl h01Impl h32
    · exact h10Impl
    · exact hdiag 1
    · exact hcaseImpl 1 0 2 3 (by linear_combination h4) hValueNeZero_23 h10Impl h23
    · exact hcaseImpl 1 0 3 2 (by linear_combination h4) hValueNeZero_23 h10Impl h32
    · exact hcaseImpl 2 3 0 1 (by linear_combination h4) hAddEqValuation_3 h23 h01Impl
    · exact hcaseImpl 2 3 1 0 (by linear_combination h4) hAddEqValuation_3 h23 h10Impl
    · exact hdiag 2
    · exact h23
    · exact hcaseImpl 3 2 0 1 (by linear_combination h4) hLe_89 h32 h01Impl
    · exact hcaseImpl 3 2 1 0 (by linear_combination h4) hLe_89 h32 h10Impl
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le hallImpl) (not_le.mpr hn)

theorem maxNonnegativeIdentity_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : AlgImpl) (hvImpl : SubMatrixRelEqCases D v)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : ¬ CondSuccCondition D w v) : maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have hi : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hZ1 := addStrictBound_14 D w v hvImpl hn
  have hIsAlgClosedEqAlgebraicClosure : existsFrameFlat v 0 = v 2 := rfl
  have hAcRfl_5 : existsFrameFlat v 1 = v 3 := rfl
  have hAcRfl : existsFrameFlat v 2 = v 0 := rfl
  have hAcRfl_4 : existsFrameFlat v 3 = v 1 := rfl
  have haaImpl : existsFrameFlat (existsFrameFlat v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, permInProof_11⟩ : ∃ σ : Equiv.Perm (Fin 4), existsFrameFlat v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hnA : maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (existsFrameFlat v j) ≤ maxCoordinateValuation w (existsFrameFlat v) := fun j =>
          Finset.le_sup (f := fun j => w (existsFrameFlat v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (existsFrameFlat v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, permInProof_11]
    rfl
  have hep : maxWronskianRatio D w (existsFrameFlat v) = maxWronskianRatio D w v := by
    unfold maxWronskianRatio
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (existsFrameFlat v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : pairedWronskianRatio D w (existsFrameFlat v) = pairedWronskianRatio D w v := by
    simp only [pairedWronskianRatio, pp, hnA, hIsAlgClosedEqAlgebraicClosure, hAcRfl_5, hAcRfl, hAcRfl_4]
    exact max_comm _ _
  have hscImpl : smallerPairValuationRatio w (existsFrameFlat v) = smallerPairValuationRatio w v := by
    simp only [smallerPairValuationRatio, hnA, hIsAlgClosedEqAlgebraicClosure, hAcRfl_5, hAcRfl, hAcRfl_4]
    rw [min_comm]
  have hs : w (existsFrameFlat v 0 + existsFrameFlat v 1) = w (v 0 + v 1) := by
    rw [hIsAlgClosedEqAlgebraicClosure, hAcRfl_5, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have hNa : ¬ CondSuccCondition D w (existsFrameFlat v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, hAcRfl_5] at h1
    rw [hs, hAcRfl_4] at h2
    exact hN ⟨hn, h2, h1⟩
  have aMemB : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : maxCoordinateValuation w v = w (v m) := hm
  have hjs : maxNonnegative D w δ (existsFrameFlat v) = maxNonnegative D w δ v := by
    unfold maxNonnegative
    simp only [hN, hNa, hIsAlgClosedEqAlgebraicClosure, hnA, ↓reduceIte]
    rcases aMemB with h | h
    · have h0 : w (v 0) < maxCoordinateValuation w v := by
        refine lt_of_le_of_lt ?_ hZ1
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = maxCoordinateValuation w v := by
        by_contra hNeInProof
        have isUnitInProof_123 : w (v 2) < maxCoordinateValuation w v := lt_of_le_of_ne (hi 2) hNeInProof
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h hZ1))
        · exact absurd hm' (ne_of_gt isUnitInProof_123)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le isUnitInProof_123 (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt hZ1)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < maxCoordinateValuation w v := by
        refine lt_of_le_of_lt ?_ hZ1
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = maxCoordinateValuation w v := by
        by_contra hNeInProof
        have hLtOfLeOfNeIdentity_3 : w (v 0) < maxCoordinateValuation w v := lt_of_le_of_ne (hi 0) hNeInProof
        fin_cases m
        · exact absurd hm' (ne_of_gt hLtOfLeOfNeIdentity_3)
        · have h01Impl : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le hLtOfLeOfNeIdentity_3 (le_of_eq hm'))
          exact absurd (h01Impl.trans hm'.symm) (ne_of_lt hZ1)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h hZ1))
      simp only [ne_of_lt h2, h0, haaImpl, ↓reduceIte]
  simp only [maxNonnegative_2, hep, hnn, hnA, hscImpl, hs, hjs]

theorem maxBound_125 (nn maxWronskianRatio b sc x : Γ) (h1 : nn < maxWronskianRatio) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * maxWronskianRatio / sc ^ 6)) :
    max ((sc * maxWronskianRatio) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((maxWronskianRatio * nn) ^ 7) ((b ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7) := by
  have hscImpl : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hscImpl), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have hNeInProof : nn ≤ maxWronskianRatio := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * maxWronskianRatio) ^ 6 * x ^ 8 ≤ (1 * maxWronskianRatio) ^ 6 * nn ^ 8 := by gcongr
        _ = maxWronskianRatio ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ maxWronskianRatio ^ 6 * nn ^ 7 * maxWronskianRatio := by gcongr
        _ = (maxWronskianRatio * nn) ^ 7 := by
          rw [mul_pow, pow_succ maxWronskianRatio 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ maxWronskianRatio ^ 7 * nn ^ 7 := by gcongr
        _ = (maxWronskianRatio * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * maxWronskianRatio) ^ 6 * x ^ 8 ≤ (sc * maxWronskianRatio) ^ 6 * (b ^ 7 * maxWronskianRatio / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * maxWronskianRatio / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * maxWronskianRatio ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem symbolEqSubringIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * subringIdentity D h - δ h / h * subringIdentity D g := by
  unfold symbol subringIdentity
  field_simp

theorem subringIdentityIdentity_57 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_226 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem mulBoundInProof_314 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem oneBound_373 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem oneMulMapOneLe_2 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have hd0Impl : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hq0Impl : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, hd0Impl, hq0Impl] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have hq1Impl : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have hw2Impl : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact hw2Impl
  have hPowEqOneLePow_47 : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) hq1Impl) hqm
  have hCardEqBy_4 : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd hPowEqOneLePow_47 (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' hCardEqBy_4
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem mulLeMax_22 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (hNeInProof : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((nonnegativeMaxNonnegative D δ v - nonnegativeMaxNonnegative D δ (existsFrameFlat v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * subringIdentity D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * subringIdentity D (v 1 / v 3))) := by
  have h0 := hNeInProof 0
  have h1Impl := hNeInProof 1
  have h3 := hNeInProof 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero h1Impl h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 h1Impl
  have houseInProof_8 : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) h1Impl
  have e1 := mulBoundInProof_314 w δ hap _ _ hX hg1
  have e2 := mulBoundInProof_314 w δ hap _ _ houseInProof_8 hg1
  have e3Impl := mulBoundInProof_314 w δ hap (-1) _ (by norm_num) hh
  have q1Impl : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have q2Impl : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have q3Impl : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [q1Impl] at e1
  rw [q2Impl] at e2
  rw [q3Impl] at e3Impl
  obtain ⟨E1Impl, hE1, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, hE2Impl, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨E3, hMap_3, e3Impl⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, e3Impl⟩
  have ja : nonnegativeMaxNonnegative D δ (existsFrameFlat v) =
      (v 2 + v 3) * jjImpl D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (nonnegativeMaxNonnegative D δ v - nonnegativeMaxNonnegative D δ (existsFrameFlat v)) * (v 1 * v 3) =
      (v 0 + v 1) * subringIdentity D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - E1Impl) / 2) +
      (v 0 + v 1) * subringIdentity D (v 1 / v 3) * ((E2 + E3 + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold nonnegativeMaxNonnegative jjImpl
    rw [symbolEqSubringIdentity_3 D δ _ _ hX hh, symbolEqSubringIdentity_3 D δ _ _ hg1 hg2, hE1, hE2Impl, hMap_3,
      subringIdentityIdentity_57 D (v 1) (v 3) h1Impl h3, subringIdentityIdentity_57 D (v 0 + v 1) (v 3) hb h3,
      subringIdentityIdentity_57 D (v 3) (v 1) h3 h1Impl,
      subringIdentityIdentity_57 D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) h1Impl, subringIdentityIdentity_226]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - E1Impl) / 2) ≤ 1 := by
    rw [div_one]
    exact oneBound_373 w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + E3 + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine oneBound_373 w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 e3Impl)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem powLeMax_66 (m1 maxLeMaxRightMap A sc j hMap_4 hMap_6 nn maxWronskianRatio b : Γ) (hm1 : m1 ≠ 0) (hMBound : maxLeMaxRightMap ≠ 0)
    (hA : A = max m1 maxLeMaxRightMap) (hscImpl : sc = min m1 maxLeMaxRightMap / A)
    (hj : j * (m1 * maxLeMaxRightMap) ≤ max hMap_4 hMap_6) (hHahnSeriesIdentity : hMap_4 ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (hOneIdentity_12 : hMap_6 ^ 7 ≤ b ^ 7 * maxWronskianRatio / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * maxLeMaxRightMap) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * maxWronskianRatio / sc ^ 6) := by
  have hA0Impl : A ≠ 0 := by rw [hA]; rcases le_total m1 maxLeMaxRightMap with h | h <;> simp [h, hm1, hMBound]
  have hminImpl : min m1 maxLeMaxRightMap ≠ 0 := by rcases le_total m1 maxLeMaxRightMap with h | h <;> simp [h, hm1, hMBound]
  have hScNeZero : sc ≠ 0 := by rw [hscImpl]; exact div_ne_zero hminImpl hA0Impl
  have hm : m1 * maxLeMaxRightMap = sc * A ^ 2 := by
    rw [hscImpl, ← min_mul_max m1 maxLeMaxRightMap, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ hScNeZero) (pow_ne_zero _ hA0Impl)
  have e : (m1 * maxLeMaxRightMap) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * maxLeMaxRightMap)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * maxLeMaxRightMap)) ^ 7 ≤ hMap_4 ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := hHahnSeriesIdentity
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * maxLeMaxRightMap)) ^ 7 ≤ hMap_6 ^ 7 := by gcongr
      _ ≤ b ^ 7 * maxWronskianRatio / sc ^ 6 * (sc ^ 5 * A ^     7) := hOneIdentity_12
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem powBoundInProof_1261 (m A o nn : Γ) (hA0Impl : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem powBoundInProof_1906 (m1 maxLeMaxRightMap A sc o be maxWronskianRatio : Γ) (hA0Impl : A ≠ 0) (hScNeZero : sc ≠ 0)
    (hm : m1 * maxLeMaxRightMap = sc * A ^ 2) (hp : m1 * maxLeMaxRightMap * o ^ 7 / A ^ 2 ≤ maxWronskianRatio) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * maxWronskianRatio / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * maxLeMaxRightMap * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem subringIdentityIdentity_58 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hNeInProof : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * subringIdentity D ((v 0 + v 1) / v 3) = -(v 2 * subringIdentity D (v 2 / v 3)) ∧
    (v 0 + v 1) * subringIdentity D ((v 0 + v 1) / v 3) =
      v 0 * subringIdentity D (v 0 / v 1) + (v 0 + v 1) * subringIdentity D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  rw [subringIdentityIdentity_57 D (v 0 + v 1) (v 3) hb h3, subringIdentityIdentity_57 D (v 2) (v 3) h2 h3,
    subringIdentityIdentity_57 D (v 0) (v 1) h0 h1, subringIdentityIdentity_57 D (v 1) (v 3) h1 h3]
  unfold subringIdentity
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem maxNonnegativeIdentity_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : AlgImpl) (hvImpl : SubMatrixRelEqCases D v)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v)
    (hN : CondSuccCondition D w v) : maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, hInlIdentity_5⟩ := oneMulMapOneLe_2 w δ q hap hfr
  obtain ⟨heq, hNeInProof, hoff, -⟩ := hvImpl
  have hN' := hN
  obtain ⟨hnn, hb1, coeffInProof_53⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have hw2Impl : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 1)
  have hMBound : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 3)
  have hnA : maxCoordinateValuation w v = max (w (v 1)) (w (v 3)) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, hw2Impl]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have hAcRfl_2 : maxCoordinateValuation w (existsFrameFlat v) = maxCoordinateValuation w v := by
    rw [hnA]
    unfold maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [existsFrameFlat, hw0, hw2Impl]
    · exact max_le (Finset.le_sup (f := fun i => w (existsFrameFlat v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (existsFrameFlat v i)) (Finset.mem_univ 1))
  have hA0Impl : maxCoordinateValuation w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, hMBound]
  have hσ : existsFrameFlat v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [existsFrameFlat, Equiv.swap_apply_def]
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w (existsFrameFlat v) = Arithmetic.LevelSeven.maxWronskianRatio D w v := by
    rw [hσ]; exact (iffArithmeticIdentityHback D w v _).1
  have hPosSemidefIdentity : Arithmetic.LevelSeven.pairedWronskianRatio D w (existsFrameFlat v) = Arithmetic.LevelSeven.pairedWronskianRatio D w v := by
    have e : Arithmetic.LevelSeven.pairedWronskianRatio D w (existsFrameFlat v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio pp
      rw [hAcRfl_2]
      rfl
    rw [e, max_comm]
    rfl
  have hscImpl : smallerPairValuationRatio w v = min (w (v 1)) (w (v 3)) / maxCoordinateValuation w v := by
    unfold smallerPairValuationRatio
    rw [hw0, hw2Impl, max_self, max_self]
  have hAcRfl_3 : smallerPairValuationRatio w (existsFrameFlat v) = smallerPairValuationRatio w v := by
    unfold smallerPairValuationRatio
    rw [hAcRfl_2]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / maxCoordinateValuation w v = _
    rw [min_comm]
  have hAddIdentity_310 : w (existsFrameFlat v 0 + existsFrameFlat v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have hNa : CondSuccCondition D w (existsFrameFlat v) := by
    refine ⟨by rw [hPosSemidefIdentity, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact coeffInProof_53
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have hprodImpl : ∏ i, existsFrameFlat v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have hArithmeticEqProd : Arithmetic.LevelSeven.maxNonnegative D w δ v = w ((∏ i, v i) * nonnegativeMaxNonnegative D δ v ^ 7) * maxCoordinateValuation w v ^ 3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos hN']
  have hArithmeticIdentity_34 : Arithmetic.LevelSeven.maxNonnegative D w δ (existsFrameFlat v) =
      w ((∏ i, v i) * nonnegativeMaxNonnegative D δ (existsFrameFlat v) ^ 7) * maxCoordinateValuation w v ^ 3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos hNa, hprodImpl, hAcRfl_2]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, hw2Impl, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have hPowBound_90 : pp D w v 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have hPowBound_93 : pp D w v 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_right _ _
  have hPowBound_94 : pp D w v 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_left _ _
  have hAddEqValuation : pp D w v 1 3 = w (v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have epsInProof_12 : pp D w v 2 3 = w (v 3) * w (v 3) * w (subringIdentity D (v 2 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw2Impl]
  have hPermIdentity : pp D w v 0 1 = w (v 1) * w (v 1) * w (subringIdentity D (v 0 / v 1)) ^ 7 / maxCoordinateValuation w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [hAddEqValuation] at hPowBound_90
  rw [epsInProof_12] at hPowBound_93
  rw [hPermIdentity] at hPowBound_94
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hArithmeticIdentity_34, hArithmeticEqProd, hep, hPosSemidefIdentity, hAcRfl_3, hAddIdentity_310, hAcRfl_2]
  by_cases hJImpl : w (nonnegativeMaxNonnegative D δ (existsFrameFlat v)) = w (nonnegativeMaxNonnegative D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, hJImpl]
  set J := nonnegativeMaxNonnegative D δ v with hJdef
  set J' := nonnegativeMaxNonnegative D δ (existsFrameFlat v) with mulRightInProof_9
  have hIdealEqBy_2 : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne hJImpl with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := mulLeMax_22 D w δ hap hδ1 hInlIdentity_5 v hNeInProof hbe hs
  rw [← hJdef, ← mulRightInProof_9, map_mul, map_mul] at hd
  obtain ⟨hid1, hid2⟩ := subringIdentityIdentity_58 D v hNeInProof hbe hsum
  set A := maxCoordinateValuation w v with hAEqAdd
  set m1 := w (v 1) with acRflInProof_7
  set maxLeMaxRightMap := w (v 3) with acRflInProof_4
  set acRflInProof_8 := smallerPairValuationRatio w v with acRflInProof_5
  set b := w (v 0 + v 1) / A with hBEqMatrix
  set hValuation_8 := Arithmetic.LevelSeven.maxWronskianRatio D w v with arithmeticLevelSeven_36
  set arithmeticLevelSeven_38 := Arithmetic.LevelSeven.pairedWronskianRatio D w v with arithmeticLevelSeven_37
  have hScNeZero : acRflInProof_8 ≠ 0 := by
    rw [hscImpl]
    refine div_ne_zero ?_ hA0Impl
    rcases le_total m1 maxLeMaxRightMap with h | h <;> simp [h, hm1, hMBound]
  have hm : m1 * maxLeMaxRightMap = acRflInProof_8 * A ^ 2 := by
    rw [hscImpl, hnA, ← min_mul_max m1 maxLeMaxRightMap]; field_simp
  have hByIdentity_657 : b < acRflInProof_8 := by
    rw [hscImpl]
    exact div_lt_div_of_pos_right (lt_min hb1 coeffInProof_53) (zero_lt_iff.mpr hA0Impl)
  have hValueIdentity : acRflInProof_8 ≤ 1 := by
    rw [hscImpl, div_le_iff₀ (zero_lt_iff.mpr hA0Impl), one_mul, hnA]
    exact min_le_max
  have hOneIdentity_12 : w ((v 0 + v 1) * subringIdentity D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * hValuation_8 / acRflInProof_8 ^ 6 * (acRflInProof_8 ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact powBoundInProof_1906 m1 maxLeMaxRightMap A acRflInProof_8 _ _ hValuation_8 hA0Impl hScNeZero hm hPowBound_90
  obtain ⟨hMap_4, hHahnSeriesIdentity, hLogHeightIdentity_2⟩ : ∃ hMap_4 : Γ, hMap_4 ^ 7 ≤ arithmeticLevelSeven_38 * (acRflInProof_8 ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * subringIdentity D ((v 0 + v 1) / v 3)) ≤ max hMap_4 (w ((v 0 + v 1) * subringIdentity D (v 1 / v 3))) := by
    rcases le_total maxLeMaxRightMap m1 with h | h
    · refine ⟨w (v 2 * subringIdentity D (v 2 / v 3)), ?_, ?_⟩
      · have hScIdentity_6 : acRflInProof_8 = maxLeMaxRightMap / A := by rw [hscImpl, hnA, min_eq_right h]
        rw [map_mul, hw2Impl, hScIdentity_6]
        exact powBoundInProof_1261 maxLeMaxRightMap A _ arithmeticLevelSeven_38           hA0Impl hPowBound_93
      · rw [hid1, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * subringIdentity D (v 0 / v 1)), ?_, ?_⟩
      · have hScIdentity_6 : acRflInProof_8 = m1 / A := by rw [hscImpl, hnA, min_eq_left h]
        rw [map_mul, hw0, hScIdentity_6]
        exact powBoundInProof_1261 m1 A _ arithmeticLevelSeven_38           hA0Impl hPowBound_94
      · rw [hid2]; exact Valuation.map_add w _ _
  have hlev : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * maxLeMaxRightMap) ^ 2 * j ^ 7 * A ^ 3 ≤ max arithmeticLevelSeven_38 (b ^ 7 * hValuation_8 / acRflInProof_8 ^ 6) := by
    intro j hj
    refine powLeMax_66 m1 maxLeMaxRightMap A acRflInProof_8 j hMap_4 _ arithmeticLevelSeven_38 hValuation_8 b hm1 hMBound hnA hscImpl ?_ hHahnSeriesIdentity hOneIdentity_12
    calc j * (m1 * maxLeMaxRightMap) ≤ w (J - J') * (m1 * maxLeMaxRightMap) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * subringIdentity D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * subringIdentity D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le hLogHeightIdentity_2 (le_max_right _ _)
  have habs := fun x hx => maxBound_125 arithmeticLevelSeven_38 hValuation_8 b acRflInProof_8 x hnn hByIdentity_657 hValueIdentity hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (hlev _ hIdealEqBy_2.2)), max_eq_left (habs _ (hlev _ hIdealEqBy_2.1))]

end PowLeftMonoUnivMapEquivToEmbeddingTheory

theorem liftCondition_143 : LiftCondition_81 := by
  unfold LiftCondition_81 EquivPermCondition_2 Val submonoidEnd_2
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → ∀ i j : Fin 3, pairedWronskianRatio D w (toFunInvFun i v) < maxWronskianRatio D w v →
      pairedWronskianRatio D w (toFunInvFun j v) < maxWronskianRatio D w v → i = j := fun v hvImpl => PowLeftMonoUnivMapEquivToEmbeddingTheory.iEqJ_19 D w v hvImpl
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v ∧
      (NonnegativeMaxNonnegativeCondition D w (v ∘ τ) ↔ NonnegativeMaxNonnegativeCondition D w v) ∧ (SubMatrixRelEqCases D v → SubMatrixRelEqCases D (v ∘ τ)) :=
    fun v τ => PowLeftMonoUnivMapEquivToEmbeddingTheory.iffArithmeticIdentityHback D w v τ
  have hgen : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → pairedWronskianRatio D w v < maxWronskianRatio D w v →
      maxNonnegative_2 D w δ (v ∘ Equiv.swap 0 1) = maxNonnegative_2 D w δ v ∧ maxNonnegative_2 D w δ (v ∘ Equiv.swap 2 3) = maxNonnegative_2 D w δ v ∧
      maxNonnegative_2 D w δ (existsFrameFlat v) = maxNonnegative_2 D w δ v := by
    intro v hvImpl hn
    by_cases hN : CondSuccCondition D w v
    · exact ⟨PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity_12 D w δ q v hA hvImpl hw hap hfr hn hN,
        PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity_3 D w δ q v hA hvImpl hw hap hfr hn hN,
        PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity_4 D w δ q v hA hvImpl hw hap hfr hn hN⟩
    · exact ⟨PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity_8 D w δ q v hA hvImpl hw hap hfr hn hN,
        PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity_5 D w δ q v hA hvImpl hw hap hfr hn hN,
        PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity_2 D w δ q v hA hvImpl hw hap hfr hn hN⟩
  have hA' := PowLeftMonoUnivMapEquivToEmbeddingTheory.maxNonnegativeIdentity D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : NonnegativeMaxNonnegativeCondition D w u
  · exact PowLeftMonoUnivMapEquivToEmbeddingTheory.difPosHzEq D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact PowLeftMonoUnivMapEquivToEmbeddingTheory.maxEq D w δ u (PowLeftMonoUnivMapEquivToEmbeddingTheory.subLeMax_27 D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end Arithmetic.LevelSeven
