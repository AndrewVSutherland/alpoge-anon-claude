module
public import P.Framework.PointHyperplaneModels.SL2Representations.Order

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory

variable {k : Type} [Field k] {ι : Type}

open Classical in
def vAdd_4 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if elimVAdd l f g = 0 then 0 else a - vAdd b (maxNatDegree f g) (elimVAdd l f g)

def vAdd_5 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, vAdd_4 (a v) (b v) (l v) f g + maxNatDegree f g

theorem stepBoundEqVAdd (a : ℕ) (b l : OnePoint k) (f g : k[X]) : stepBoundInProof_2 a b l f g = a - 2 * vAdd_4 a b l f g := by
  unfold stepBoundInProof_2 vAdd_4
  split_ifs <;> omega

theorem vAddIdentity_13 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    stepBoundOnePoint a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * vAdd_5 a N b l f g := by
  simp only [stepBoundOnePoint, vAdd_5, stepBoundEqVAdd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; ring

theorem natDegreeBound_20 (l : OnePoint k) (f g : k[X]) : (elimVAdd l f g).natDegree ≤ maxNatDegree f g :=
  natDegreeLeD_5 (D := maxNatDegree f g) l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem cNeVAdd (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ mvPowerSeries_2 a N b l (vAdd_5 a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v => vAdd_4 (a v) (b v) (l v) f g
  have hc := natDegreeLeSum_2 m N b
  refine ⟨onePoint_17 m N b, valueNeZero_86 m N b, ⟨?_, ?_, fun v hvImpl => ?_⟩⟩
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_left _ _))
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_right _ _))
  rw [mulIdentity_346]
  by_cases h0 : elimVAdd (l v) f g = 0
  · rw [h0, mul_zero]; exact placeAeval _ _ _
  have hq := natDegreeBound_20 (l v) f g
  refine ((sumMembership_21 m b hvImpl).mul hc hq ((aevalIff_9 hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, vAdd_4, h0, ↓reduceIte]; omega

theorem sumLeVAdd (hb : Set.InjOn b N) (h : mvPowerSeries_2 a N b l D x y) (hNeInProof : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ vAdd_5 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := cNeVAdd a N b l f g
  refine hs.infinitePlaceLeLogHeight hb h ?_
  rw [show c * f * y - c * g * x = c * (f * y - g * x) by ring]
  exact mul_ne_zero hc (sub_ne_zero.2 hNeInProof)

theorem xEqMul (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

theorem mulEqNatDegree {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    maxNatDegree (c * f) (c * g) = c.natDegree + maxNatDegree f g := by
  have h00Impl : ¬ (f = 0 ∧ g = 0) := fun ⟨hf, hg⟩ => not_isCoprime_zero_zero (hf ▸ hg ▸ hfg)
  unfold maxNatDegree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => h00Impl ⟨hf, hg⟩
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

theorem vAddLeD_3 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : mvPowerSeries_2 a N b l D (c * f) (c * g)) : vAdd_5 a N b l f g ≤ D := by
  have hl : maxNatDegree (c * f) (c * g) ≤ D := max_le h.derivationRatFunc_2 h.valueEqZero_14
  rw [mulEqNatDegree hc hfg] at hl
  obtain ⟨E, rfl⟩ : ∃ E, D = E + maxNatDegree f g := ⟨D - maxNatDegree f g, by omega⟩
  have hMulLeJ : c.natDegree ≤ E := by omega
  have hvImpl : ∀ v ∈ N, AevalNormCondition (b v) E (vAdd_4 (a v) (b v) (l v) f g) c := by
    intro v hvImpl
    by_cases h0 : elimVAdd (l v) f g = 0
    · simp only [vAdd_4, h0, ↓reduceIte]; exact onePoint_18 _ _ _
    have hq := natDegreeBound_20 (l v) f g
    have h1 := h.valuationBound_4 v hvImpl
    rw [mulIdentity_346, vAddIff (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add hMulLeJ hq)),
      vAddIdentity_2 _ hMulLeJ hq hc h0] at h1
    rw [vAddIff hc hMulLeJ]; simp only [vAdd_4, h0, ↓reduceIte]; omega
  obtain ⟨e, -, he, -, -⟩ := dEqNatDegree_2 (fun v => vAdd_4 (a v) (b v) (l v) f g) b N hb hc hMulLeJ hvImpl
  simp only [vAdd_5]; omega

theorem vAddEqD (hb : Set.InjOn b N) (h : mvPowerSeries_2 a N b l D x y) (h' : mvPowerSeries_2 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    vAdd_5 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := xEqMul hfg e
  have hc : c ≠ 0 := by rintro rfl; simp at hd
  have hNeInProof : f * y' ≠ g * x' := fun e' => hd (by linear_combination c * e')
  have := sumLeVAdd hb h' hNeInProof
  have := vAddLeD_3 hb hfg hc h
  omega

theorem natDegreeEqAlgebraMap (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  refine ⟨f, g, (gcd_isUnit_iff f g).1 hu, ?_⟩
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  ring

theorem aevalAevalIdentity_2 {u : k} (hu : u ≠ 0) (s t : k) : matrixIdentity_3 (u * s) (u * t) = matrixIdentity_3 s t := by
  unfold matrixIdentity_3
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

theorem mulIdentity_283 {u : k} (hu : u ≠ 0) (f g : k[X]) : onePoint_4 (C u * f) (C u * g) = onePoint_4 f g := by
  funext s
  simp only [onePoint_4, maxNatDegree, natDegree_C_mul hu, coeff_C_mul, eval_mul, eval_C, aevalAevalIdentity_2 hu]

theorem stepBoundUnfold (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |stepBoundInProof_2 a b l f g - stepBoundInProof_2 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold stepBoundInProof_2
  split_ifs
  · exact le_rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a : ℤ) - a') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega

end ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory
