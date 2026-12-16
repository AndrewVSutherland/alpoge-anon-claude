module
public import P.GaloisPrimeEstimates.TruncatedTowers.DNotMemAdjoin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem spanIdentity {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : boxSum s u = boxSum s u' := by
  unfold boxSum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

def submoduleInProof_216 (v : ℕ → MixedSampleSpace → ℤ) (h j : ℕ) : MixedSampleSpace → ℤ := if j < h then lieLeNorm (L.X j) else v j

def submoduleInProof_195 (v : ℕ → MixedSampleSpace → ℤ) (r : ℕ) (x : MixedSampleSpace → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → MixedSampleSpace → ℤ :=
  fun α => α.elim x fun β => L.submoduleInProof_216 v r (L.inlInr_16 r (some β))

theorem submoduleIdentity_48 (v : ℕ → MixedSampleSpace → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.submoduleInProof_195 v r (L.submoduleInProof_216 v h r) (L.dNotMemAdjoin r hr j) = L.submoduleInProof_216 v h j := by
  unfold dNotMemAdjoin
  split_ifs with a1 a2 a3
  · simp only [submoduleInProof_195, Option.elim, inlInr_16, submoduleInProof_216, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.submoduleInProof_216 v r (r + 1 + (j - r - 1)) = L.submoduleInProof_216 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold submoduleInProof_216
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem distLeMul_13 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} (t : TowerConstantsImpl g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) (v : ℕ → MixedSampleSpace → ℤ) (submoduleMatrixProjectiveVarieties : ℕ → ℕ) [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)]
    (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (castAddNatAdd : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (submoduleMatrixProjectiveVarieties k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, IsUniformLocal (submoduleInProof_2 (submoduleMatrixProjectiveVarieties j) (v j))) (hiv : ∀ j < L.n, lieLeNorm (submoduleInProof_2 (submoduleMatrixProjectiveVarieties j) (v j)) = v j)
    (hLtInProof_13 : ∀ k < L.n, ∀ x x' : w.A.M.F, w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_195 v k (lieLeNorm (L.X k))) x →
      w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_195 v k (v k)) x' →
      dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • x')) ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • boxSum (Finset.range L.n) fun k => (castAddNatAdd (L.n - k) k).Y (submoduleInProof_2 (submoduleMatrixProjectiveVarieties k) (v k))))
        ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with hn0Impl | hnpos
  · simp [toAffinePoint_7, hn0Impl, boxSum]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.submoduleInProof_18 submoduleMatrixProjectiveVarieties
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let fromBlocksInProof : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).of_applyInProof G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => submoduleSubmoduleZMod (L.n - j) j
    | .inr j => castAddNatAdd (L.n - j) j
  let subringZMod : ∀ i, MixedSampleSpace → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => submoduleInProof_2 (submoduleMatrixProjectiveVarieties j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    boxSum ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (fromBlocksInProof i).Y (subringZMod i)
  have hHLeAdd_2 : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.SubmoduleZModCondition sc (L.truncInlInr t r) (L.submoduleInProof_195 v r (L.submoduleInProof_216 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.spanGt_2 w t hr hF.addBound_6 _ (Sum.elim id id) ?_ ?_ ?_ q fromBlocksInProof subringZMod ?_ _ ?_ hF.hValuePos_8 hF.share
      hF.hCardBound_6 hF.hOneBound_3 hF.hLogBound_6 hN hF.hAlgebraMapBound
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases hAlgebraMapEqJInv : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, hAlgebraMapEqJInv], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.unpairPairValuationIdentity (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.submoduleIdentity_48 v hr h1 h2 (by omega)]
        simp only [submoduleInProof_216, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.submoduleIdentity_48 v hr h1 h2 (by omega)]
        simp only [submoduleInProof_216, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have valueNonposMemSubring : w.SubmoduleZModCondition sc (L.truncInlInr t (L.n - 1)) (L.submoduleInProof_195 v (L.n - 1) (L.submoduleInProof_216 v L.n (L.n - 1)))
      (L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.spanGt_2 w t hr hF.addBound_6 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.submoduleInProof_18 (fun j => submoduleSubmoduleZMod (L.n - j) j) L.X
      (fun j hj => L.unpairPairValuationIdentity (Finset.mem_range.1 hj)) (L.submoduleInProof_195 v (L.n - 1) (L.submoduleInProof_216 v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.submoduleIdentity_48 v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [submoduleInProof_216, if_pos (Finset.mem_range.1 hj)])
      hF.hValuePos_8 hF.share hF.hCardBound_6 hF.hOneBound_3 hF.hLogBound_6 hN hF.hAlgebraMapBound
  let B : w.A.M.F := boxSum (Finset.range L.n) fun k => (castAddNatAdd (L.n - k) k).Y (submoduleInProof_2 (submoduleMatrixProjectiveVarieties k) (v k))
  have hSubmoduleEqBy_9 : w.SubmoduleZModCondition sc (L.truncInlInr t 0) (L.submoduleInProof_195 v 0 (L.submoduleInProof_216 v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.spanGt_2 w t hr hF.addBound_6 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) submoduleMatrixProjectiveVarieties (fun j => castAddNatAdd (L.n - j) j)
      (fun j => submoduleInProof_2 (submoduleMatrixProjectiveVarieties j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.submoduleInProof_195 v 0 (L.submoduleInProof_216 v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.submoduleIdentity_48 v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [submoduleInProof_216, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.hValuePos_8 hF.share hF.hCardBound_6 hF.hOneBound_3 hF.hLogBound_6 hN hF.hAlgebraMapBound
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_195 v k (lieLeNorm (L.X k))) (P (k + 1)) := by
      have e1 : lieLeNorm (L.X k) = L.submoduleInProof_216 v (k + 1) k := by simp [submoduleInProof_216]
      rw [e1]
      by_cases hknImpl : k + 1 = L.n
      · have hP : P (k + 1) = L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod := by
          simp [P, hknImpl, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [hknImpl]
        exact valueNonposMemSubring
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, hknImpl]
        rw [hP]
        exact hHLeAdd_2 k hk (k + 1) (by omega) le_rfl
    have hx' : w.SubmoduleZModCondition sc (L.truncInlInr t k) (L.submoduleInProof_195 v k (v k)) (P k) := by
      have e1 : v k = L.submoduleInProof_216 v k k := by simp [submoduleInProof_216]
      rw [e1]
      by_cases hk0Impl : k = 0
      · subst hk0Impl
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact hSubmoduleEqBy_9
      · have hP : P k = Q k := by simp [P, hk0Impl, show k ≠ L.n by omega]
        rw [hP]
        exact hHLeAdd_2 k hk k le_rfl (by omega)
    exact hLtInProof_13 k hk (P (k + 1)) (P k) hx hx'
  have addLeMultiplicative := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact addLeMultiplicative.trans hsum

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
