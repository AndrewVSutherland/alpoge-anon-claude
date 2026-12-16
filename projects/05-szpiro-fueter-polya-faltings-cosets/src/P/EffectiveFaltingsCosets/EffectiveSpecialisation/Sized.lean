module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
open MvPolynomial Arithmetic.V.EffectiveForm

variable {ι T F : Type} [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}

variable (w J) in
def SizedImpl (N b : ℕ) (f : MvPowerSeries T F) : Prop :=
  ∃ A : MvPolynomial ι ℤ, Bounded b A ∧ f * aeval w J ^ N = aeval w A

theorem SizedImpl.mono {N b b' : ℕ} {f : MvPowerSeries T F} (h : SizedImpl w J N b f) (hb : b ≤ b') :
    SizedImpl w J N b' f := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, Bounded.mono hb hA, he⟩

theorem sizedDim_2 {b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded b P) :
    SizedImpl w J 0 b (aeval w P) :=
  ⟨P, hP, by simp⟩

theorem SizedImpl.intermediateFieldGt {N b : ℕ} {f f' : MvPowerSeries T F} (h : SizedImpl w J N b f)
    (h' : SizedImpl w J N b f') : SizedImpl w J N (b + 1) (f - f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', heImpl⟩ := h'
  exact ⟨A - A', Bounded.intermediateFieldGt hA hA', by rw [sub_mul, he, heImpl, map_sub]⟩

theorem SizedImpl.mul {N N' b b' : ℕ} {f f' : MvPowerSeries T F} (h : SizedImpl w J N b f)
    (h' : SizedImpl w J N' b' f') : SizedImpl w J (N + N') (b + b') (f * f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', heImpl⟩ := h'
  refine ⟨A * A', Bounded.mul hA hA', ?_⟩
  rw [map_mul, ← he, ← heImpl, pow_add]
  ring

theorem SizedImpl.mprInProof {κ : Type} {N b : ℕ} (s : Finset κ) {f : κ → MvPowerSeries T F}
    (h : ∀ i ∈ s, SizedImpl w J N b (f i)) : SizedImpl w J N (b + s.card) (∑ i ∈ s, f i) := by
  classical
  choose A hA using h
  let B : κ → MvPolynomial ι ℤ := fun i ↦ if hi : i ∈ s then A i hi else 0
  have hB : ∀ i (hi : i ∈ s), B i = A i hi := fun i hi ↦ by simp [B, hi]
  refine ⟨∑ i ∈ s, B i, Bounded.mprInProof s B fun i hi ↦ ?_, ?_⟩
  · rw [hB i hi]
    exact (hA i hi).1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hB i hi]
    exact (hA i hi).2

theorem SizedImpl.det {κ : Type} [Fintype κ] [DecidableEq κ] {N b : ℕ}
    {M : Matrix κ κ (MvPowerSeries T F)} (h : ∀ i j, SizedImpl w J N b (M i j)) :
    SizedImpl w J (Fintype.card κ * N) (Fintype.card κ * (b + Fintype.card κ)) M.det := by
  choose A hA using h
  refine ⟨(Matrix.of A).det, Bounded.det (Matrix.of A) fun i j ↦ (hA i j).1, ?_⟩
  have hM : aeval w J ^ N • M =
      (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] MvPowerSeries T F).mapMatrix (Matrix.of A) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, mul_comm]
    exact (hA i j).2
  rw [AlgHom.map_det, ← hM, Matrix.det_smul]
  ring

end Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
