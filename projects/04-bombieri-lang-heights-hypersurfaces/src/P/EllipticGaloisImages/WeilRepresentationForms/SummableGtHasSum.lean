module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma hasSumGtSum_5 {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun auxTerm : ℕ × ι => F auxTerm.2 auxTerm.1) (∑ i, s i) := by
  have hF : (fun auxTerm : ℕ × ι => F auxTerm.2 auxTerm.1) = fun auxTerm => ∑ i, if auxTerm.2 = i then F i auxTerm.1 else 0 := by
    funext auxTerm
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ hmjImpl
    have hji : j ≠ i := fun hji => hmjImpl ⟨m, by simp [hji]⟩
    simp [hji]

private lemma zModIdentity_247 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 (-Y) X = -zMod_12 X Y := by
  simp only [zMod_12, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma zModIdentity_302 (hL : PrimeMatrixCondition_3) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if zMod_12 X ψ = 0 then ZMod.stdAddChar (-zMod_12 X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have hLogBound_36 : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [zModIdentity_247, hLogBound_36] at h
  exact h

variable (p) in
private noncomputable def upperHalfPlaneSqrtPos : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma powEqP_2 : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma powIdentity_1027 : ((upperHalfPlaneSqrtPos p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [upperHalfPlaneSqrtPos, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    powEqP_2]
  ring

private lemma periodicEqExp_3 :
    Function.Periodic.qParam p (upperHalfPlaneSqrtPos p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [upperHalfPlaneSqrtPos, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma periodicEqExp_4 :
    Function.Periodic.qParam p ((ModularGroup.S • upperHalfPlaneSqrtPos p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := powEqP_2.symm
  simp only [upperHalfPlaneSqrtPos, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma expIdentity_244 (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem ZModDetCondition_3.summableGtHasSum (hL : PrimeMatrixCondition_3) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : ZModDetCondition_3 G g) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => ‖(zModExp ψ gMemIdeal.2 gMemIdeal.1 : ℂ) * g gMemIdeal.1 gMemIdeal.2‖) ∧
      HasSum (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => (zModExp ψ gMemIdeal.2 gMemIdeal.1 : ℂ) * g gMemIdeal.1 gMemIdeal.2) 0 := by
  classical
  obtain ⟨hexpImpl, -, hS⟩ := hG
  have hAddBound_17 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • upperHalfPlaneSqrtPos p)) := by
    intro X
    have h := (hexpImpl X).2 (ModularGroup.S • upperHalfPlaneSqrtPos p)
    simp only [pow_zero, one_mul, periodicEqExp_4, expIdentity_244] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have hlowImpl : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (upperHalfPlaneSqrtPos p)) := by
    intro X
    have h := (hexpImpl X).2 (upperHalfPlaneSqrtPos p)
    simp only [pow_zero, one_mul, periodicEqExp_3, expIdentity_244] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if zMod_12 X ψ = 0 then G X (ModularGroup.S • upperHalfPlaneSqrtPos p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (upperHalfPlaneSqrtPos p) else 0) with hs_defImpl
  have hf : ∀ X, HasSum (fun m : ℕ => (zModExp ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((hAddBound_17 X).mul_left (if zMod_12 X ψ = 0 then 1 else 0)).add
      ((hlowImpl X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [zModExp]
      split_ifs <;> push_cast <;> ring
    · simp only [hs_defImpl]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if zMod_12 X ψ = 0 then G X (ModularGroup.S • upperHalfPlaneSqrtPos p) else 0) =
        ((upperHalfPlaneSqrtPos p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if zMod_12 X ψ = 0 then ZMod.stdAddChar (-zMod_12 X Y) else 0) * G Y (upperHalfPlaneSqrtPos p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [hs_defImpl, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, zModIdentity_302 hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      powIdentity_1027]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (hasSumGtSum_5 fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := hasSumGtSum_5 hf
    rw [hsum] at h
    exact h

end Corollaries
