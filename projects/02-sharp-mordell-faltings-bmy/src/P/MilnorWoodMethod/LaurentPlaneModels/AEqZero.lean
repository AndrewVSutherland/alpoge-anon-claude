import P.MilnorWoodMethod.LaurentPlaneModels.MvPolynomialPosIndexPosIndexPosData
import P.MilnorWoodMethod.LaurentPlaneModels.ContinuousOnGtUniv

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : ComputableIrreducibleCondition k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


private theorem MvPolynomialPosIndexPosIndexPosData.uniqueMemBallSelfNe (hE : MvPolynomialPosIndexPosIndexPosData u Δ β e σ r) {z : ℂ × ℂ} (hz : z ∈ u.aevalEqAlgebraMap univ) : z.1 ≠ β := by
  intro h
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨h ▸ mem_ball_self hE.pos, hz.2⟩
  exact pow_ne_zero _ hs.1 (add_eq_left.1 ((hE.mem i s hs).2.symm.trans h))

private theorem normGt_8 {F : ℂ → ℂ} {n : ℕ} (hF : CountImpl.ArithmeticCountCondition F n) :
    ∃ c : ℝ, ∃ ρ > 0, ∀ s ∈ arithmeticInProof_5 n ρ, ‖F s‖ ≤ c * ‖s‖ ^ n := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c, δ ^ n, pow_pos hδ n, fun s hs => ?_⟩
  simpa using h (by simpa using lt_of_pow_lt_pow_left₀ n hδ.le hs.2) hs.1

private theorem MvPolynomialPosIndexPosIndexPosData.ptsLeEval (hE : MvPolynomialPosIndexPosIndexPosData u Δ β e σ r) {h : ℂ × ℂ → ℂ}
    (hh : ∀ i, CountImpl.ArithmeticCountCondition (fun s => h (σ i s)) (e i)) :
    ∃ ρ > 0, ∃ M, ∀ z ∈ u.aevalEqAlgebraMap (ball β ρ), ‖h z * (z.1 - β)⁻¹‖ ≤ M := by
  choose c ρ hρ hc using fun i => normGt_8 (hh i)
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 (0 : ℝ), t < r ∧ ∀ i, t < ρ i :=
    (eventually_lt_nhds hE.pos).and (eventually_all.2 fun i => eventually_lt_nhds (hρ i))
  obtain ⟨t, ⟨htrImpl, hNormEqHt⟩, ht⟩ := ((logHeightLeFinrank.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨t, ht, ∑ i, |c i|, fun z hz => ?_⟩
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨ball_subset_ball htrImpl.le hz.1, hz.2⟩
  have hn : ‖(σ i s).1 - β‖ = ‖s‖ ^ e i := by rw [(hE.mem i s hs).2, add_sub_cancel_left, norm_pow]
  have hlt : ‖s‖ ^ e i < t := hn ▸ mem_ball_iff_norm.1 hz.1
  rw [norm_mul, norm_inv, hn, mul_inv_le_iff₀ (pow_pos (norm_pos_iff.2 hs.1) _)]
  refine (hc i s ⟨hs.1, hlt.trans (hNormEqHt i)⟩).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem MvPolynomialPosIndexPosIndexPosData.dEqNatDegree (hE : MvPolynomialPosIndexPosIndexPosData u Δ β e σ r) (H : CoeffDegreeCondition φ f b u Δ x) (hM : TopologicalSpaceMvPolynomial)
    {y : B} (hy : ∀ i, CountImpl.ArithmeticCountCondition (fun s => x (σ i s) y) (e i)) : ∃ y', y = (φ - algebraMap ℂ B β) * y' := by
  obtain ⟨aevalEqEvalEval, hring, hcongrImpl, -, hinv, -⟩ := hM 1 _ _ H.cardBound
  obtain ⟨hmodImpl, hbdImpl⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  have hlinImpl : (zModGtAdd u Δ).MvPolynomialEvalCondition_3 fun z => z.1 - β :=
    hcongrImpl _ _ (aevalEqEvalEval (MvPolynomial.X 0 - MvPolynomial.C β)) fun z _ => by
      rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rfl
  have hreg : RelIndexCondition u Δ fun z => x z y * (z.1 - β)⁻¹ := by
    refine ⟨(hring _ _ hmodImpl (hinv _ hlinImpl fun z hz => sub_ne_zero.2 (hE.uniqueMemBallSelfNe hz))).2, fun β' => ?_⟩
    rcases eq_or_ne β' β with rfl | hNeInProof
    · exact hE.ptsLeEval (h := fun z => x z y) hy
    obtain ⟨ρ, hρ, M, hAlgebraMapNeMapNeZero_5⟩ := hbdImpl β'
    have hd : 0 < ‖β' - β‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hNeInProof))
    refine ⟨min ρ (‖β' - β‖ / 2), lt_min hρ hd, M * (‖β' - β‖ / 2)⁻¹, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (mem_ball_iff_norm.1 hz.1)
    have h₃ := hAlgebraMapNeMapNeZero_5 z ⟨mem_ball_iff_norm.2 h₁, hz.2⟩
    have h₄ : ‖β' - β‖ ≤ ‖z.1 - β‖ + ‖z.1 - β'‖ := by
      simpa using norm_sub_le (z.1 - β) (z.1 - β')
    rw [norm_mul, norm_inv]
    exact mul_le_mul h₃ (inv_anti₀ hd (by linarith)) (by positivity) ((norm_nonneg _).trans h₃)
  obtain ⟨y', hy'⟩ := (H.regular _).2 hreg
  refine ⟨y', sub_eq_zero.1 (H.aEqZero fun z hz => ?_)⟩
  have hNeInProof := sub_ne_zero.2 (hE.uniqueMemBallSelfNe hz)
  rw [map_sub, map_mul, map_sub, AlgHom.commutes, (H.point z hz).1, ← hy' z hz, Algebra.algebraMap_self_apply,
    mul_left_comm, mul_inv_cancel₀ hNeInProof, mul_one, sub_self]

theorem MvPolynomialPosIndexPosIndexPosData.aEqZero (hE : MvPolynomialPosIndexPosIndexPosData u Δ β e σ r) (H : CoeffDegreeCondition φ f b u Δ x) (hM : TopologicalSpaceMvPolynomial)
    {c : Fin k → ℂ} (hc : ∀ i, CountImpl.ArithmeticCountCondition (fun s => ∑ a, c a * x (σ i s) (b a)) (e i)) : c = 0 := by
  obtain ⟨y', hy'⟩ := hE.dEqNatDegree H hM (y := ∑ a, aeval φ (C (c a)) * b a) fun i => by
    simpa only [map_sum, map_mul, aevalEqEval_5, eval_C] using hc i
  obtain ⟨q, hq, -⟩ := H.basis y'
  have h : (fun a => C (c a)) = fun a => (X - C β) * q a := H.basis.matrixIdentity_162 (by
    rw [hy', hq, Finset.mul_sum]
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_assoc])
  funext a
  simpa using congrArg (eval β) (congrFun h a)

end Arithmetic.MilnorWood.PointedCurveAlgebra
