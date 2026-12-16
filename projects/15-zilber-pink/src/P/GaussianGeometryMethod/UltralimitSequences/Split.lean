module
public import P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev TopGoodCutEqnData (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (hNeInProof : α ≠ γ) : Unit ⊕ Unit ⊕ TopGoodCutEqnData α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, hNeInProof.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', hNeInProof.symm]

omit [Fintype σ] in
theorem elimEqUpdate {β : Type} (hNeInProof : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : TopGoodCutEqnData α γ => f δ) ∘ (split hNeInProof).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  rcases eq_or_ne δ α with rfl | h
  · simp [split]
  rcases eq_or_ne δ γ with rfl | h' <;> simp [split, *]

theorem updateEqSum (hNeInProof : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have key : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + d * ((if δ = α then m δ else 0) - if δ = γ then m δ else 0) := by
    intro δ
    rcases eq_or_ne δ α with rfl | h
    · simp [hNeInProof, hs]
      ring
    rcases eq_or_ne δ γ with rfl | h'
    · simp [h]
      ring
    · simp [h, h', mul_comm]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem isCMConditionGt (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.logHeightLeFinrank_2 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCondition fun i => z α i + Real.log (u i)) :
    R.IsCMCondition (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun i hi => hi.1, (hu.and h1).mono fun i hi => ⟨hi.1, hi.2.2⟩, hd, hZImpl.2.1 γ, h2⟩
  convert hZImpl.comp (split hNeInProof).toEmbedding using 1 <;> funext s <;> rcases s with ⟨⟩ | ⟨⟩ | δ <;> rfl

theorem filterUpwardsHw {w w' y : ℕ → ℝ} (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.FilterLogCondition y := by
  obtain ⟨c, hc2Impl, hc⟩ := hw.2
  refine ⟨?_, c, hc2Impl, ?_⟩
  · filter_upwards [hw'.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hc, h] with i h1 h2 using h2.2.trans h1

theorem updateInProof (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {χ : uniformOnInProof}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.LocMeasureCondition_2 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UltrafilterFilterAtTopUniformOnData.updateGt_3 hZImpl α (fun i v => χ i * v γ)
    (fun i v v' hvImpl => by simp only [hvImpl γ (Set.mem_compl_singleton_iff.2 hNeInProof.symm)]) ⟨1, ?_⟩).1
  refine (hZImpl.addGtLog γ).finitePlaceEqFinrank.mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [hχ, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Int.cast_mul, abs_mul, one_mul] at hω ⊢
  by_contra hle
  have h2 : |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i) / R.J i := by
    rw [le_div_iff₀ hJImpl]
    linarith
  linarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) (abs_nonneg (χ i : ℝ))]

end ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory
