module
public import P.Framework.PointHyperplaneModels.SL2Representations.UnivIdentity
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
import P.Framework.PointHyperplaneModels.SL2Representations.ToNatIdentity

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem distBound_18 (x y y' : OneCoordFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using RadialMetricAction.distBound x y x y'

theorem stepInProof_15 {S : SubalgebraEndUZeroStabData M} {y : OneCoordFiltration M} (hy : ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.DerivationIntermediateFieldCondition ((roundedTruncation R (c • y)).step a) := by
  have top : S.DerivationIntermediateFieldCondition ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.DerivationIntermediateFieldCondition ⊥ :=
    ⟨fun _ => (SubmoduleSystem.Sub.subEqBot_5 _).le, fun _ =>
        ⟨(SubmoduleSystem.Sub.subEqBot_5 _).le, (SubmoduleSystem.Sub.subEqBot_5 _).le⟩⟩
  simp only [BinaryForms.roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  · exact top
  · rw [L2Filtration.stepBoundInProof hc]
    exact hy _
  · exact bot

theorem distLeAdd_19 (z : OneCoordFiltration M) : ∀ᶠ R : ℕ in atTop, dist z (roundedTruncation R z) ≤
    1 + √M.mass := by
  have isOpenMemTarget := ((L2Filtration.tendstoGeAtTop z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [isOpenMemTarget] with R hR
  have clip : dist z (L2Filtration.truncate (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := L2Filtration.distLeMul (θ := 0) one_pos (L2Filtration.truncate (R : ℝ≥0) z)
  rw [one_mul, FiniteMassSubmoduleSystem.matrixEqRange] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem nNRealCoeLeCoe (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem tendstoGtToNat {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, radius (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (powMemO : ∀ e, IsMaxOrderIndexSet (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (onePoint_4 (f e) (g e) s)) atTop (𝓝 (onePointZMod_7 C ω • x (onePointZMod_14 C ω s))) := by
  obtain ⟨completionIdentity, val⟩ := tendstoAtTop_3 C ω f g powMemO
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (matrixIdentityOnePoint (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (matrixIdentityOnePoint (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have injectiveEqAlgebraMap : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((matrixIdentityOnePoint (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (onePointZMod_7 C ω)) := by
    have := completionIdentity.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (onePointZMod_7 C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ onePointZMod_7 C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, RadialMetricAction.valueEqZero_3, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at injectiveEqAlgebraMap
    have := (NNReal.tendsto_coe.2 injectiveEqAlgebraMap).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = radius _
    rw [RadialMetricAction.valuationIdentity_3, hx]
  ·
    refine ((RadialMetricAction.continuousGe.tendsto _).comp
        (injectiveEqAlgebraMap.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SpecialLinearGroupSubalgebraEndOne M} {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → OneCoordFiltration M}
      (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((y (onePointEmbedding p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem distLeCard_36 (e : ℕ) {f g : (ZMod p)[X]} (powMemO : IsMaxOrderIndexSet (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s))
      (((matrixIdentityOnePoint (wt p ω e) C f g).toNat : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePoint_4 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)) ≤
      C.card * (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + 2 * (1 + √M.mass)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have smImpl : ∀ x : OnePoint K → OneCoordFiltration M, (p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) x (onePointEmbedding p s) =
      frobeniusLimit p (C.map (onePointEmbedding p)) (fun u => (p : ℝ≥0) ^ e • x u) (onePointEmbedding p s) := fun x => by
    rw [← powIdentity_16 p x (onePointEmbedding p s) C e, (inftyMapPow (K := K) p e s).1]
  have isOpenMemTarget : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (onePointEmbedding p v))
      (roundedTruncation R ((p : ℝ≥0) ^ e • y (onePointEmbedding p v))) ≤ 1 + √M.mass := fun v _ =>
          distLeAdd_19 _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 isOpenMemTarget).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → OneCoordFiltration M, ∀ v, z' (onePointEmbedding p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p v) ⊞₂ roundedTruncation R
          ((p : ℝ≥0) ^ e • y (onePointEmbedding p v)) :=
    ⟨Function.extend (onePointEmbedding p) _ 0, fun v => (onePointEmbedding p).injective.extend_apply _ _ v⟩
  have subMembership := toNatIdentity p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) powMemO
    (z := fun u => roundedTruncation R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, BinaryForms.rangeStepIdentity R _⟩)
    (fun v hvImpl a => stepInProof_15 (hy v hvImpl) hq R a) (fun v _ => hz' v) s
  have signIdentity : dist (frobeniusLimit p (C.map (onePointEmbedding p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.isWeightedHomogeneousIffFilter u ⊞₂ y u)) (onePointEmbedding p s))
      (frobeniusLimit p (C.map (onePointEmbedding p)) z' (onePointEmbedding p s)) ≤ C.card * (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + (1 + √M.mass)) := by
    refine (distBound_8 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v hvImpl => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (onePointEmbedding p v) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p v) ⊞₂ y (onePointEmbedding p v))) (z' (onePointEmbedding p v)) ≤ _
    rw [hz', RadialMetricAction.boxIdentity, ← mul_smul, hw v hvImpl]
    refine (RadialMetricAction.distBound _ _ _ _).trans (add_le_add ?_ (hR v hvImpl))
    have differentiableOnIdentity : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      nNRealCoeLeCoe p ω e v
    rw [RadialMetricAction.dist_smul_smul_eq_abs_sub, ← valuationIdentity_52 S (onePointEmbedding p v)]
    exact mul_le_mul_of_nonneg_right differentiableOnIdentity dist_nonneg
  have round : dist (frobeniusLimit p (C.map (onePointEmbedding p)) (fun u => roundedTruncation R ((p : ℝ≥0) ^ e • y u)) (onePointEmbedding p s))
      (frobeniusLimit p (C.map (onePointEmbedding p)) (fun u => (p : ℝ≥0) ^ e • y u) (onePointEmbedding p s)) ≤
          C.card * (1 + √M.mass) := by
    refine (distBound_8 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v hvImpl => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v hvImpl
  have mid : dist (frobeniusLimit p (C.map (onePointEmbedding p)) z' (onePointEmbedding p s))
      (((matrixIdentityOnePoint (wt p ω e) C f g).toNat : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePoint_4 f g s)) ⊞₂
        frobeniusLimit p (C.map (onePointEmbedding p)) (fun u => (p : ℝ≥0) ^ e • y u) (onePointEmbedding p s)) ≤
            C.card * (1 + √M.mass) := by
    rw [subMembership]
    exact (distBound_18 _ _ _).trans round
  rw [smImpl, smImpl]
  exact (dist_triangle _ _ _).trans ((add_le_add signIdentity mid).trans_eq (by ring))

theorem evenTwoMulStarGt : frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) =
    onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) := by
  choose f g powMemO _ using fun e => isMaxOrderIndexSetBound (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := tendstoGtToNat p (fun l => S.isWeightedHomogeneousIffFilter (onePointEmbedding p l)) (fun l => valuationIdentity_52 S (onePointEmbedding p l)) C ω powMemO s
  have lim := (RadialMetricAction.continuousGt.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + 2 * (1 + √M.mass)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 + 2 * (1 + √M.mass)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s)),
    ← one_smul ℝ≥0 (frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← RadialMetricAction.boxIdentity, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (distLeCard_36 p hS C hy hw s e (powMemO e)) (NNReal.coe_nonneg _)

end ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
