import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.SubmodulePrimesCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem evalAddMonoidHomZMod_2 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod q}
    (h : ResidueGeometry.IsUniformLocal (fun ω α => E α ω)) (β : σ) : ResidueGeometry.IsUniformLocal (E β) :=
  h.comp (ResidueGeometry.cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}

theorem subsingletonElimGt_2 (hz : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : ResidueGeometry.IsUniformLocal (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem distLeSum_8 (hz : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : ResidueGeometry.IsUniformLocal (fun ω α => E α ω)) (hEImpl : ResidueGeometry.IsUniformLocal (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(ResidueGeometry.H fun ω => E β ω - E' β ω) := by
  rw [subsingletonElimGt_2 hz E a β hE, subsingletonElimGt_2 hz E' a β hEImpl]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (evalAddMonoidHomZMod_2 hE β) (evalAddMonoidHomZMod_2 hEImpl β)

theorem distLeSum_7 (hz : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : ResidueGeometry.IsUniformLocal (fun ω α => E α ω)) (hEImpl : ResidueGeometry.IsUniformLocal (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(ResidueGeometry.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ResidueGeometry.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hEImpl hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have hspImpl : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hspImpl, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ]
      exact (distBound _ _ _ _).trans (add_le_add (distLeSum_8 hz E E' a β hE hEImpl) ih)
  simpa using hsplit Finset.univ

end

theorem hEHu : HeightTransferCondition_28 := by
  intro hV isAffineOpen_4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPInProof_6, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hpr'⟩ := hEImpl
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hConstantCoeffEqZero_3 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr'
  have differentiableOnEqExp : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.memOfValuationLeOne := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, ResidueGeometry.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.memOfValuationLeOne) := by
    intro α
    have h1 := hPInProof_6 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hpr'⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left differentiableOnEqExp (add_nonneg hp0 hConstantCoeffEqZero_3)
    linarith
  refine (distLeSum_7 (S.lamInProof_3 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(ResidueGeometry.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.memOfValuationLeOne)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.binEntropyBound (p + p') := by
        rw [PrimesPminLogPminData.binEntropyBound, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end Arithmetic.E.InlCondition.filterInProof.SubmodulePrimesCondition_2
