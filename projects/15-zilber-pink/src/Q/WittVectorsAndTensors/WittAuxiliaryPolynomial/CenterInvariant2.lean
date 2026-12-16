module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity2
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial2

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace MemSupportedPoleTheory
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def torZMod (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (wyImpl p i0 v : ℤ) - ∑ i, (e i : ℤ) * (finsuppStrictBound i v : ℤ)

theorem finsuppIdentity_78 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (torZMod p e i0) a =
      (Finsupp.weight (wyImpl p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBound i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, torZMod, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem torZModIdentity_2 (e : Fin n → ℕ) (i0 i : Fin n) : torZMod p e i0 (i, 0) = -(e i : ℤ) := by
  simp [torZMod, wyImpl, finsuppStrictBound, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem torZModIdentity (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hvImpl : v.2 ≠ 0) :
    torZMod p e i0 v = (wyImpl p i0 v : ℤ) := by
  have h : ∀ i : Fin n, finsuppStrictBound i v = 0 := fun i => if_neg fun h => hvImpl (by rw [h])
  simp [torZMod, h]
theorem centerInvariant {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : MulCompatibleAddSubgroups K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : elimInProof_2 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtCondition Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtCondition Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtCondition Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arithmeticActionImpl (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyjImpl, hytImpl⟩ := wittVectorIdentity_27 hΦ he hE hZImpl hZ0 hS hS0 hη
  have hsupp := arithmeticActionMemSupported (fun i => mvPolynomialMemSupported m e i0 i) (B' b) hP.supp
  rw [evalIdentity_5 hP.supp (fun i => wittVectorIdentity_7 (B' b) hytImpl i)]
  have hy : aeval y (ev k (arithmeticActionImpl (B' b) (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (arithmeticActionImpl (B' b) (chartImpl p e i0 y)) P := by
    rw [subfieldIdentity]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [wittVectorEqArithmeticAction]
    refine congrArg (fun z => arithmeticActionImpl (B' b) z i) (funext fun i' => ?_)
    rw [chartIdentity]
    simp
  rw [← hy]
  refine MulCompatibleAddSubgroups.mvPolynomialLeSupport Φ hΦ.mono hk (torZMod p e i0) y _ _ ?_ ?_
  · intro v hvImpl
    have hv2Impl : v.2 ≤ m := (mem_supported.1 hsupp) hvImpl
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [torZModIdentity_2]; exact hy0 i
    · rw [torZModIdentity e i0 (i, j) hj.ne']; exact hyjImpl i j hj hv2Impl
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (wyImpl p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBound i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [finsuppIdentity_78]
    push_cast [Nat.cast_sub hM]
    linarith
end MemSupportedPoleTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittVectorDegrees
