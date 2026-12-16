module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxHBX

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ArtinLSeries.BoxShearEstimates.BoxStTheory.HB'XStepTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

section Carry
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem mvPolynomialIdentity_193 (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    artinLSeries_35 e a (mvPolynomialInProof_92 e 1 c b) d π = artinLSeries_35 e a b d π := by
  simp only [artinLSeries_35, mvPolynomialEqZMod]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem boxIdentity_12 (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    artinLSeries_35 e a (e.boxInProof_4 b) (e.boxInProof_4 d) π = artinLSeries_35 e a b d π := by
  simp [artinLSeries_35, InjectiveElimCondition.boxInProof_4, notBoxCondition e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem emodNonnegNe {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(artinLSeries_35 e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : artinLSeries_35 e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def boxInProof_25 (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  mvPolynomialInProof_92 e 1 (fun π => if π ∈ s then -artinLSeries_35 e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem boxEqB (a : ℕ) (b : Box M) (d : Box m) : boxInProof_25 e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -artinLSeries_35 e a b d π else 0) = 0 := by
    funext π
    simp
  rw [boxInProof_25, this, bIdentity_3]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem boxIdentity_18 (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    boxInProof_25 e a (insert π s) b d =
      boxInProof_21 e π (fun c => -artinLSeries_35 e a c.1 c.2 π) (boxInProof_25 e a s b d) d := by
  unfold boxInProof_21 boxInProof_25
  rw [mvPolynomialIdentity_52]
  congr 1
  funext π'
  simp only [Pi.add_apply, mvPolynomialIdentity_151, boxIdentity_12, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem boxEqMvPolynomial (a : ℕ) (b : Box M) (d : Box m) :
    boxInProof_25 e a Finset.univ b d = mvPolynomialInProof_92 e 1 (fun π => -artinLSeries_35 e a b d π) b := by
  simp [boxInProof_25]

end Carry

section Loop
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : InjectiveElimCondition Pl rInProof_4 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem boxLeCard {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AtTopMeasureCondition sc (M α) (st' α)) (y₀ : FamImpl w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : MixedSampleSpace → Box M} {X : MixedSampleSpace → Box m} (modInProof : IsUniformLocal (pairVariables A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * binEntropyBound (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (pairVariables (fun o => e.boxInProof_4 (A o)) (fun o => e.boxInProof_4 (X o))) ≤ sc.G) (s : Finset Pl) :
    IsUniformLocal (pairVariables (fun o => boxInProof_25 e a s (A o) (X o)) X) ∧
      dist ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A ⊞₂ (distDistBound 1 e.boxInProof_4 y₀).Y X)
        ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => boxInProof_25 e a s (A o) (X o)) ⊞₂
          (distDistBound 1 e.boxInProof_4 y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [boxEqB, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact modInProof
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => boxInProof_25 e a (insert π s) (A o) (X o)) =
        fun o => boxInProof_21 e π (fun c => -artinLSeries_35 e a c.1 c.2 π) (boxInProof_25 e a s (A o) (X o)) (X o) :=
      funext fun o => boxIdentity_18 e a hπ (A o) (X o)
    rw [heq]
    refine ⟨boxGt_6 e hu π _, ?_⟩
    have hupImpl : (fun o => e.boxInProof_4 (boxInProof_25 e a s (A o) (X o))) = fun o => e.boxInProof_4 (A o) :=
      funext fun o => mvPolynomialIdentity_151 e _ _
    have hHImpl : H (pairVariables (fun o => e.boxInProof_4 (boxInProof_25 e a s (A o) (X o))) (fun o => e.boxInProof_4 (X o))) ≤ sc.G := by
      rw [hupImpl]
      exact hH
    have step := distLeAdd_51 e J' y₀ hu π (fun c => -artinLSeries_35 e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact emodNonnegNe e ha c.1 c.2 π) (hM π) hHImpl
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A ⊞₂ (distDistBound 1 e.boxInProof_4 y₀).Y X)
      ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => boxInProof_25 e a s (A o) (X o)) ⊞₂
          (distDistBound 1 e.boxInProof_4 y₀).Y X)
      ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
          (fun o => boxInProof_21 e π (fun c => -artinLSeries_35 e a c.1 c.2 π) (boxInProof_25 e a s (A o) (X o)) (X o)) ⊞₂
          (distDistBound 1 e.boxInProof_4 y₀).Y X), hδ π]

end Loop
end ArtinLSeries.BoxShearEstimates.BoxStTheory
