module
public import P.ResidueConePoints.ProjectiveLinePoints.InrZMOD
import P.ResidueConePoints.ProjectiveLinePoints.DistLeMatrix
import P.ResidueConePoints.TransvectionCones.Reindex

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace SwapApplyOfNeOfNeZMODTheory

def isomorphicImpl_2 {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem arrowCongrEquivGt {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact ExportDependsOnTheory.submoduleIndep hE g

theorem submoduleZModEqUpdate {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → MixedSampleSpace → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : MixedSampleSpace) :
    submoduleZMod_3 E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [submoduleZMod_3]
  · simp [submoduleZMod_3, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem isomorphicIdentity (hij : i ≠ j) (hb : ∀ α, MeasurableCondition n (b α)) (E : I → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) :
    coneSubmoduleZMod S n (fun α => b (isomorphicImpl_2 hij α)) (fun α => E (isomorphicImpl_2 hij α)) none (some (.inr ())) =
      coneSubmoduleZMod S n b E i j := by
  funext s
  unfold coneSubmoduleZMod
  have hU : IsUniformLocal fun ω k => submoduleZMod_3 E i j (s : ZMod (p ^ n)) k ω := by
    have h := ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory.updateGt_2 hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [submoduleZModEqUpdate]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.coneIdentity_12 S (isomorphicImpl_2 hij) hb hU]
  congr 1
  funext ω α
  rw [submoduleZModEqUpdate, submoduleZModEqUpdate]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [isomorphicImpl_2]
  · simp [isomorphicImpl_2, hx1]
  · simp [isomorphicImpl_2, Ne.symm hij]

theorem isomorphicEqEquiv (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    isomorphicImpl_2 hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (isomorphicImpl_2 hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [isomorphicImpl_2]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [isomorphicImpl_2]

theorem subNeMin {matrixInProof_20 : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hMatrixBound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 matrixInProof_20 ≤ μ ∧ μ ≤ matrixInProof_20) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := hMatrixBound m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases hi0Impl : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [hi0Impl, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ hi0Impl).1.le

end SwapApplyOfNeOfNeZMODTheory

theorem zMODCard (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hMatrixNonneg_2 : 0 < matrixInProof_20) (E : I → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) :
    let x := coneSubmoduleZMod S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radius (x s) ^ 2 = normFinrank_2 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * normFinrank_2 p n b - 2 * N.card * rangeInProof_6 p n (b i) (b j) ≤
      radius (fibZMod p N (onePoint_5 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (fibZMod p N (onePoint_5 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * matrixInProof_20 * T := by
  have hcardImpl : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij)]; exact hcard
  have h := inrZMOD S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 matrixInProof_20) (hi := matrixInProof_20) ()
    (fun α => b (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij α)) N hW hT hn hcardImpl (fun α => hb _) (fun α => hMatrixBound_2 _) (fun α => hsupp _)
    hint hOnePointNotMemN hk (SwapApplyOfNeOfNeZMODTheory.subNeMin b hsupp hMatrixBound) (lt_min one_pos hMatrixNonneg_2) (min_le_right _ _) le_rfl
    (fun α => E (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij α)) (SwapApplyOfNeOfNeZMODTheory.arrowCongrEquivGt _ hE)
  have hnorm : normFinrank_2 p n (fun α => b (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij α)) = normFinrank_2 p n b := by
    unfold normFinrank_2
    exact Fintype.sum_equiv (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [SwapApplyOfNeOfNeZMODTheory.isomorphicIdentity S b hij hb E hE, hnorm] at h
  exact h

theorem distLeMatrix_5 (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hMatrixNonneg_2 : 0 < matrixInProof_20) (E : I → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) :
    dist (fibZMod p N (onePoint_5 (coneSubmoduleZMod S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.lNeCard S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * matrixInProof_20 * T := by
  have hcardImpl : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij)]; exact hcard
  have h := distLeMatrix_9 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 matrixInProof_20) (hi := matrixInProof_20) ()
    (fun α => b (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij α)) N hW hT hn hcardImpl (fun α => hb _) (fun α => hMatrixBound_2 _) (fun α => hsupp _)
    hint hOnePointNotMemN hk (SwapApplyOfNeOfNeZMODTheory.subNeMin b hsupp hMatrixBound) (lt_min one_pos hMatrixNonneg_2) (min_le_right _ _) le_rfl
    (fun α => E (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij α)) (SwapApplyOfNeOfNeZMODTheory.arrowCongrEquivGt _ hE)
  have hMulMemAdjoin : (Cone.lNeCard S n (fun α => b (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij α)) fun ω α =>
      E (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.lNeCard S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.coneIdentity_12 S (SwapApplyOfNeOfNeZMODTheory.isomorphicImpl_2 hij) hb
      (SwapApplyOfNeOfNeZMODTheory.arrowCongrEquivGt (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [SwapApplyOfNeOfNeZMODTheory.isomorphicEqEquiv]
  rw [SwapApplyOfNeOfNeZMODTheory.isomorphicIdentity S b hij hb E hE, hMulMemAdjoin] at h
  exact h

end ZeroFreeHalfPlane.Field
