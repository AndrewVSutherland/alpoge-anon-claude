module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

theorem relBound_72 {f : L → L'} (hf : Monotone f)
    (evalBoundInProof : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := strictMonotoneLe (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold RealValuedLattice.rel
  linarith [evalBoundInProof a (a ⊓ b) inf_le_left]

theorem stepBoundInProof_29 {f : L → L'} (hf : Monotone f)
    (evalBoundInProof : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → L2Filtration L} {y : α → L2Filtration L'} {x₀ : L2Filtration L} {y₀ : L2Filtration L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => aLeB ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := relLeDist x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (relBound_2 (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((relBound _ (h n (a - r))).trans (relBound_72 hf evalBoundInProof _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), relLeDist (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem distLeMul_38 {x y : L2Filtration L} {R : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.firstMoment - x.firstMoment) := by
  refine (distLeMeasure hx hy).1.trans_eq ?_
  rw [measureIdentity_6 x y, measureIdentity_7 x y, ← integral_sub (integrableGtMeasure_2 x y) (integrableGt_2 x y)]
  exact congrArg _ (integral_congr_ae ((nullIciLe h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem distBound_53 {x y : L2Filtration L} {R : ℝ≥0} (hy : LowStepFtopData y R) :
    dist x (x.truncate R) ≤ 2 * dist x y := by
  have hl : dist (y.truncate R) (x.truncate R) ≤ dist y x := by simpa using (lipschitzWithGtLam R).dist_le_mul y x
  rw [hy.lamIdentity_2] at hl
  linarith [dist_triangle x y (x.truncate R), dist_comm x y]

theorem distBound_80 (x : L2Filtration L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.truncate B) ≤ 2 * dist x (x.truncate A) :=
  distBound_53 ((lowIteEqLeft x A).mono (by exact_mod_cast h))

theorem constIff {x : L2Filtration L} {R : ℝ} : LowStepFtopData x R ↔
    (∀ a, (const (-R) : L2Filtration L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : L2Filtration L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [constEqBot] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [constEqTop_2 ha] using h₁ a,
      fun a ha => by simpa [constEqBot_3 ha] using h₂ a⟩

theorem LowStepFtopData.mulBoundInProof_97 {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (hR : 0 ≤ R) :
    radius x ≤ R * √(totalRank L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (powBoundInProof_60 (h.low (-R) le_rfl) h.high))

theorem matrixBound_80 {J : Type*} (s : Finset J) {V y : L2Filtration L} {z : J → L2Filtration L}
    (pos : ∀ a, ∑ j ∈ s, conePairing (ofLatticeElement (V.step a)) (z j) ≤ conePairing (ofLatticeElement (V.step a)) y)
    (hm : y.firstMoment = ∑ j ∈ s, (z j).firstMoment) (h : conePairing V y ≤ ∑ j ∈ s, conePairing V (z j)) (a : ℝ) :
    conePairing (ofLatticeElement (V.step a)) y ≤ ∑ j ∈ s, conePairing (ofLatticeElement (V.step a)) (z j) := by
  have hint := fun w : L2Filtration L => integrableGtStep_2 V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => conePairing (ofLatticeElement (V.step c)) y - ∑ j ∈ s, conePairing (ofLatticeElement (V.step c)) (z j)
  have hg : g = fun c => (conePairing (ofLatticeElement (V.step c)) y - if c ≤ 0 then y.firstMoment else 0) -
      ∑ j ∈ s, (conePairing (ofLatticeElement (V.step c)) (z j) - if c ≤ 0 then (z j).firstMoment else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have valueEqZero_4 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← integrableEqStep]
    linarith
  have hcont : Continuous fun u : L2Filtration L => conePairing u y - ∑ j ∈ s, conePairing u (z j) := by
    unfold conePairing radius
    fun_prop
  by_contra hNeInProof
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendstoGtStep_3 V a)).eventually_ne
      (sub_pos.2 (not_le.1 hNeInProof)).ne'
  have := measure_mono_null hcU (ae_iff.1 valueEqZero_4)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end L2Filtration
end ArithmeticProofFramework
