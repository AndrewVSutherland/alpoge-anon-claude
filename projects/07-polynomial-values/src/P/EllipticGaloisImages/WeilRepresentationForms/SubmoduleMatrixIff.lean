module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem aEqZero_41 {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam (p : ℝ) τ ^ n) 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : cuspFunction (p : ℝ) (0 : ℍ → ℂ) = 0 := by
    funext z
    simp only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self]
      exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
    · rw [Function.update_of_ne hz]
      rfl
  have han : AnalyticAt ℂ (cuspFunction (p : ℝ) (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have H := hasFPowerSeriesOnBall_cuspFunction (f := (0 : ℍ → ℂ)) (c := a) hp han
    (by simpa [smul_eq_mul] using h)
  rw [h0] at H
  have H0 := H.hasFPowerSeriesAt.eq_zero
  funext m
  have hm := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m) H0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  exact hm.trans (by simp [FormalMultilinearSeries.coeff])

private theorem ZModDetCondition_2.addLeSub {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : ZModDetCondition_2 F A c) (B : ℕ) :
    ZModDetCondition_2 F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hlowImpl, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => hlowImpl m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hlowImpl _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  have h2 : HasSum (fun n : ℕ => c (((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ (n + B))
      (q ^ (A + B) * F X τ - ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i) := by
    rw [hz, sub_zero]
    convert (hs τ).mul_left (q ^ B) using 1
    · funext n
      have e : ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A := by push_cast; ring
      rw [e, pow_add]
      ring
    · ring
  exact (hasSum_nat_add_iff' B).mp h2

theorem ZModDetCondition_2.coeffIdentity_5 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : ZModDetCondition_2 F A c) (h' : ZModDetCondition_2 F A' c') : c = c' := by
  have e1 := h.addLeSub A'
  have e2 := h'.addLeSub A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, hlowImpl, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, hLowIdentity_3, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    aEqZero_41 fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [hlowImpl m hm, hLowIdentity_3 m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem addIdentity_1281 (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zModStdAddChar_3 (fun Y => f Y + g Y) X = zModStdAddChar_3 f X + zModStdAddChar_3 g X := by
  simp only [zModStdAddChar_3, mul_add, Finset.sum_add_distrib]

private theorem mulIdentity_1556 (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zModStdAddChar_3 (fun Y => a * f Y) X = a * zModStdAddChar_3 f X := by
  simp only [zModStdAddChar_3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem mdifferentiableConst :
    ZModDetCondition_2 (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem ZModDetCondition_2.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : ZModDetCondition_2 F A c)
    (hG : ZModDetCondition_2 G A d) :
    ZModDetCondition_2 (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨hF1Impl, hMap_2⟩, hmapSpan, frameCondition_2⟩ := hF X
  obtain ⟨⟨hG1Impl, hG2Impl⟩, hG3, subgroupInProof_13⟩ := hG X
  refine ⟨⟨hF1Impl.add hG1Impl, fun τ => ?_⟩, fun m hm => by simp [hmapSpan m hm, hG3 m hm],
    fun m hm => by simp [frameCondition_2 m hm, subgroupInProof_13 m hm]⟩
  simpa [add_mul, mul_add] using (hMap_2 τ).add (hG2Impl τ)

private theorem ZModDetCondition_2.uniformBounds_65 {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : ZModDetCondition_2 F A c)
    (hG : ZModDetCondition_2 G B d) :
    ZModDetCondition_2 (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.addLeSub A
  rw [Nat.add_comm] at hG'
  exact (hF.addLeSub B).add hG'

private theorem ZModDetCondition_2.algebraMapInProof_6 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : ZModDetCondition_2 F A c) (a : ℂ) :
    ZModDetCondition_2 (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨hF1Impl, hMap_2⟩, hmapSpan, frameCondition_2⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul hF1Impl, fun τ => ?_⟩, fun m hm => by simp [hmapSpan m hm],
    fun m hm => by simp [frameCondition_2 m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (hMap_2 τ).mul_left a

private theorem existsMatrixZMod_4 :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, mdifferentiableConst⟩, fun X τ => by simp [zModStdAddChar_3]⟩,
    0, 1, _, one_pos, mdifferentiableConst, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, mdifferentiableConst, fun _ _ => by simp⟩

private theorem existsHcHS {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P)
    (hP' : ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P') :
    ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', heImpl, hMulEqMulAssoc_3⟩, C', f', hf', hCore⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.uniformBounds_65 hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.uniformBounds_65 heImpl, fun m X => ?_⟩,
    _, _, hf.uniformBounds_65 hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      zModStdAddChar_3 (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', addIdentity_1281]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := hMulEqMulAssoc_3 m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, hCore m X]

private theorem existsAlgebraMapDen (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P) :
    ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.algebraMapInProof_6 (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.algebraMapInProof_6 (r : ℂ), fun m X => ?_⟩,
    _, _, hf.algebraMapInProof_6 (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = zModStdAddChar_3 (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, mulIdentity_1556]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem submoduleMatrixIff_3 {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ submoduleMatrix_26 p ↔ ∃ F, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact existsMatrixZMod_4
  | add x y _ _ hx hy => exact existsHcHS hx hy
  | smul r x _ hx => exact existsAlgebraMapDen r hx

end Corollaries
