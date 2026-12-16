module

public import P.ResidueGeometry.PrimeErrorTerms.OnePointZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open RadialMetricAction ResidueGeometry

section Windows
variable {η x : ℝ}

theorem valuePos_9 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem mulLeMulOfNonnegLeftLe (hη : 0 < η) (hx : 0 < x) : lo η x ≤ hiEnd η x := by unfold lo hiEnd; nlinarith

theorem valueNonneg_31 (hη : 0 < η) (existsCongr : η < 1 / 4) : 0 ≤ windowMass η := by unfold windowMass; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem expLeAdd_2 (hη : 0 < η) (existsCongr : η < 1 / 4) : Real.exp (windowMass η) ≤ 1 + η := by
  unfold windowMass; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem oneBound_72 (hη : 0 < η) (existsCongr : η < 1 / 4) : windowMass η ≤ 1 := by linarith [Real.add_one_le_exp (windowMass η), expLeAdd_2 hη existsCongr]

theorem subLeAdd_4 (hη : 0 < η) (existsCongr : η < 1 / 4) (hx : 0 < x) :
    hiEnd η x - lo η x ≤ (1 + η) * lo η x * windowMass η := by
  have hlo := valuePos_9 existsCongr hx
  have hw := valueNonneg_31 hη existsCongr
  have hr : hiEnd η x = lo η x * Real.exp (windowMass η) := by
    unfold lo hiEnd windowMass
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (windowMass η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-windowMass η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (windowMass η) - 1 ≤ Real.exp (windowMass η) * windowMass η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (expLeAdd_2 hη existsCongr) hw) hlo.le]
end Windows

theorem distLeIntegral {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.rankMeasure) :
    (A * dist x (x.truncate A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.rankMeasure := by
  rw [mul_pow, L2Filtration.distEqMax, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def cardBound (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem cardBoundLeMax (a b : σ × Fin n → ℝ≥0) : cardBound η Λ (a + b) = cardBound η Λ a + cardBound η Λ b := by
  funext q; simp only [cardBound, Pi.add_apply, add_mul]

theorem cardBoundIdentity_6 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : cardBound η Λ (t • a) = t • cardBound η Λ a := by
  funext q; simp only [cardBound, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem subMembershipIdentity_5 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    subMembership (fun j => cardBound η Λ a (α, l, j)) m = subMembership (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold subMembership cardBound; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem toNNRealIdentity_13 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (valuePos_9 hη (hl _ l.2)).le

theorem cardBoundLeSum {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, cardBound η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((mulLeMulOfNonnegLeftLe hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [cardBound, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem cardBoundEqSum_2 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (cardBound η Λ a (α, l, j) * cardBound η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η =
    ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n (∑ x ∈ Λ, lo η x ^ 2 * windowMass η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [cardBound, NNReal.coe_mul, toNNRealIdentity_13 hη hl]; push_cast; ring

theorem cardBoundEqSum (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (cardBound η Λ a ((), l, j) : ℝ) * (j + 1) * windowMass η =
      eNNRealLeMetric n (∑ x ∈ Λ, lo η x * windowMass η) fun j => a ((), j) := by
  unfold eNNRealLeMetric; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [cardBound, NNReal.coe_mul, toNNRealIdentity_13 hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p}

theorem expEqPolynomialIdentity [Fintype σ] (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    tendstoGtElimDistinct 𝒥 E a = 𝒥.comb E (cardBound η Λ a) := rfl

theorem lamInProof_3 (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ l) :
    SubmoduleZModSmulOnePointData (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * windowMass η) (∑ x ∈ Λ, lo η x * windowMass η) l where
  add E a b hE := by simp only [expEqPolynomialIdentity, cardBoundLeMax]; exact 𝒥.addIdentity_7 E _ _ hE
  smul E t a hE := by simp only [expEqPolynomialIdentity, cardBoundIdentity_6]; exact 𝒥.spanIdentityEq E t _ hE
  gram E a b hE := (𝒥.gram E (cardBound η Λ a) (cardBound η Λ b) hE).trans
    (cardBoundEqSum_2 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [expEqPolynomialIdentity, expEqPolynomialIdentity]
    exact 𝒥.sub E i (cardBound η Λ a) hE fun q hq => by simp [cardBound, h (q.1, q.2.2) hq]
  zMod_5 E a g hE := 𝒥.zMod_5 E (cardBound η Λ a) g hE
  mvPolynomialDvdAeval E a α γ β χ hNeInProof hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        subMembership (fun j => cardBound η Λ a (α, x, j)) m ≤ subMembership (fun j => cardBound η Λ a (γ, x, j)) m := fun x m => by
      rw [subMembershipIdentity_5, subMembershipIdentity_5]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [expEqPolynomialIdentity] using 𝒥.mvPolynomialDvdAeval E (cardBound η Λ a) α γ u χ 0 hNeInProof hE key
  submoduleZMod_22 E Z f a hE hZImpl h := by
    refine 𝒥.submoduleZMod_22 E Z f (cardBound η Λ a) l hE hZImpl fun x => ?_
    exact (cardBoundLeSum hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE hEImpl := 𝒥.powDivisibility_3 E E' (cardBound η Λ a) (l * ∑ j, a ((), j)) hE hEImpl (cardBoundLeSum hη.1 hl a ())
  submoduleZMod_45 E Z a hE hZImpl := by
    simp only [lab, one_smul]
    exact (𝒥.submoduleZMod_40 E Z (cardBound η Λ a) hE hZImpl).trans (cardBoundEqSum hη.2 (fun x hx => (hl x hx).1) a)
  yMembership E a hE := 𝒥.yMembership E (cardBound η Λ a) hE
  prod E Z a b y y' hE hZImpl hy hy' := 𝒥.prod E Z (cardBound η Λ a) (cardBound η Λ b) y y' hE hZImpl hy hy'
  mean E a hE := 𝒥.mean E (cardBound η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (cardBound η Λ a) 2 hE
    refine (distLeIntegral _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [expEqPolynomialIdentity, Nat.doubleFactorial]

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
