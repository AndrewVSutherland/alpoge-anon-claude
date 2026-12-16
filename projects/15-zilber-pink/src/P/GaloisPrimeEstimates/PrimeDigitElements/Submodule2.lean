module
public import P.GaloisPrimeEstimates.PrimeDigitElements.DNotMemAdjoin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : TendstoFinsetSumCondition} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section inrMemDisjSum
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def submoduleInProof_216 (v : ℕ → MixedSampleSpace → 𝓞 L) (h j : ℕ) : MixedSampleSpace → 𝓞 L := if j < h then fun o => lieLeNorm b (G.X j o) else v j

def submoduleInProof_195 (v : ℕ → MixedSampleSpace → 𝓞 L) (r : ℕ) (x : MixedSampleSpace → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → MixedSampleSpace → 𝓞 L :=
  fun α => α.elim x fun β => G.submoduleInProof_216 v r (G.inlInr_16 r (some β))

theorem submoduleIdentity_48 (v : ℕ → MixedSampleSpace → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.submoduleInProof_195 v r (G.submoduleInProof_216 v h r) (G.dNotMemAdjoin r hr j) = G.submoduleInProof_216 v h j := by
  unfold dNotMemAdjoin
  split_ifs with a1 a2 a3
  · simp only [submoduleInProof_195, Option.elim, inlInr_16, submoduleInProof_216, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.submoduleInProof_216 v r (r + 1 + (j - r - 1)) = G.submoduleInProof_216 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold submoduleInProof_216
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end inrMemDisjSum

theorem distLeMul_13 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : valuationSubringInProof L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → MixedSampleSpace → 𝓞 L) (submoduleMatrixProjectiveVarieties : ℕ → ℕ) [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)]
    (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (castAddNatAdd : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (submoduleMatrixProjectiveVarieties k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, IsUniformLocal fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o))
    (hiv : ∀ j < G.n, w.submoduleInProof_5 1 (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o)) = v j)
    (hLtInProof_13 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_195 v k (w.submoduleInProof_5 1 (G.X k))) x →
      w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_195 v k (v k)) x' →
      dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • x')) ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 =>
        (castAddNatAdd (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties mulZeroInProof_2.1) (v mulZeroInProof_2.1 o)))
      ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.linearIndependentMemSubmodule 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have hCoeffNeMapZero : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have coefficientNormInProof : 1 ≤ sc.T := by nlinarith
  have hc : w.algebraMapInProof ≤ sc.T := by
    by_cases h1 : w.algebraMapInProof ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.logBound.2.2.2
  have hω : w.subalgebraInProof sc.ω := hF.logBound.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with hn0Impl | hnpos
  · simp [toAffinePoint_7, hn0Impl, boxSum]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.submoduleInProof_18 p.1) (fun p => submoduleMatrixProjectiveVarieties p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let fromBlocksInProof : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).of_applyInProof G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => submoduleSubmoduleZMod (G.n - p.1) p.1 p.2
    | .inr p => castAddNatAdd (G.n - p.1) p.1 p.2
  let subringZMod : ∀ i, MixedSampleSpace → expIdentity w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => boxSum (sh h) fun i => (fromBlocksInProof i).Y (subringZMod i)
  have hHLeAdd_2 : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.SubmoduleZModCondition sc (G.truncInlInr C r) (G.submoduleInProof_195 v r (G.submoduleInProof_216 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine spanGt_2 w G C hr hF.addBound_6 (sh h) cd lb ?_ ?_ ?_ q fromBlocksInProof hc hω subringZMod ?_ _ ?_ hF.hValuePos_8 hF.share
      hF.hCardBound_6 hF.hOneBound_3 hF.hLogBound_6 hN hF.hAlgebraMapBound
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases hAlgebraMapEqJInv : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, hAlgebraMapEqJInv], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.unpairPairValuationIdentity (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.submoduleIdentity_48 v hr h1 h2 (by omega)]
        simp only [submoduleInProof_216, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.submoduleIdentity_48 v hr h1 h2 (by omega)]
        simp only [submoduleInProof_216, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have valueNonposMemSubring : w.SubmoduleZModCondition sc (G.truncInlInr C (G.n - 1)) (G.submoduleInProof_195 v (G.n - 1) (G.submoduleInProof_216 v G.n (G.n - 1)))
      (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) := by
    have hr : G.n - 1 < G.n := by omega
    exact spanGt_2 w G C hr hF.addBound_6 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.submoduleInProof_18 p.1) (fun p => submoduleSubmoduleZMod (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.unpairPairValuationIdentity (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.submoduleInProof_195 v (G.n - 1) (G.submoduleInProof_216 v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.submoduleIdentity_48 v hr (by omega) (by omega) hj.le]
        simp only [submoduleInProof_216, if_pos hj])
      hF.hValuePos_8 hF.share hF.hCardBound_6 hF.hOneBound_3 hF.hLogBound_6 hN hF.hAlgebraMapBound
  let B : w.W.M.F := boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 =>
    (castAddNatAdd (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties mulZeroInProof_2.1) (v mulZeroInProof_2.1 o)
  have hSubmoduleEqBy_9 : w.SubmoduleZModCondition sc (G.truncInlInr C 0) (G.submoduleInProof_195 v 0 (G.submoduleInProof_216 v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact spanGt_2 w G C hr hF.addBound_6 (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => submoduleMatrixProjectiveVarieties p.1) (fun p => castAddNatAdd (G.n - p.1) p.1 p.2) hc hω
      (fun p o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.submoduleInProof_195 v 0 (G.submoduleInProof_216 v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.submoduleIdentity_48 v hr le_rfl (by omega) hj.le]
        simp only [submoduleInProof_216, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.hValuePos_8 hF.share hF.hCardBound_6 hF.hOneBound_3 hF.hLogBound_6 hN hF.hAlgebraMapBound
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod else Q h
  let f := fun h => (w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_195 v k (w.submoduleInProof_5 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.submoduleInProof_5 1 (G.X k) = G.submoduleInProof_216 v (k + 1) k := by
        unfold submoduleInProof_216
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases hknImpl : k + 1 = G.n
      · have hP : P (k + 1) = G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos hknImpl]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [hknImpl]
        exact valueNonposMemSubring
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, hknImpl]
        rw [hP]
        exact hHLeAdd_2 k hk (k + 1) (by omega) le_rfl
    have hx' : w.SubmoduleZModCondition sc (G.truncInlInr C k) (G.submoduleInProof_195 v k (v k)) (P k) := by
      have e1 : v k = G.submoduleInProof_216 v k k := by simp [submoduleInProof_216]
      rw [e1]
      by_cases hk0Impl : k = 0
      · subst hk0Impl
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact hSubmoduleEqBy_9
      · have hP : P k = Q k := by simp [P, hk0Impl, show k ≠ G.n by omega]
        rw [hP]
        exact hHLeAdd_2 k hk k le_rfl (by omega)
    exact hLtInProof_13 k hk (P (k + 1)) (P k) hx hx'
  have addLeMultiplicative := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact addLeMultiplicative.trans hsum

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
