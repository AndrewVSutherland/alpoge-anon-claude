module

public import P.GaussianGeometryMethod.UltralimitSequences.DistNonnegLeOfForallPosLeAddLe
import P.GaussianGeometryMethod.UltralimitSequences.ZModGtSub

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] {𝔭 : valuationSubringInProof}

theorem Top.logHeightLeFinrank_3 {W : ConeActMulActionDepthData R} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ matrixInProof w Θ) (x : W.X) : W.limUnderAtTop 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + matrixInProof x Θ := by
  have upper : ∀ y, W.limUnderAtTop 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ idealEqLog y * idealEqLog Θ := fun y => by
    have isOpenMemTarget : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ idealEqLog Θ := by
      rw [dist_comm]
      exact (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (MetricSpaceZeroMulActionCombClass.distBound_71 w Θ)
    linarith [W.lamLeDist hWeightedHomogeneousComponent y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left isOpenMemTarget (dist_nonneg : 0 ≤ idealEqLog y)]
  have lower : idealEqLog Θ ^ 2 ≤ W.limUnderAtTop 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [MetricSpaceZeroMulActionCombClass.powEqFinrank Θ, MetricSpaceZeroMulActionCombClass.hMatrixBound_8 Θ w Θ, W.matrixBound_9 𝔭 Θ (w ⊞ Θ) hWeightedHomogeneousComponent, MetricSpaceZeroMulActionCombClass.matrixIdentity w Θ]
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (idealEqLog x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.natAbsEqMul_2, W.natAbsEqMul 𝔭 ς x _ hWeightedHomogeneousComponent] at col
  have box : idealEqLog (Θ ⊞ ς • x) ^ 2 = idealEqLog Θ ^ 2 + ς ^ 2 * idealEqLog x ^ 2 + 2 * (ς * matrixInProof x Θ) := by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, MetricSpaceZeroMulActionCombClass.matrixIdentity_90,
      mul_pow, MetricSpaceZeroMulActionCombClass.matrixIdentity]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (idealEqLog (Θ ⊞ ς • x) - idealEqLog Θ)]

private theorem distEqMul_7 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (hc : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * idealEqLog (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * idealEqLog (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.distIdentity_95 hWeightedHomogeneousComponent hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, MetricSpaceZeroMulActionCombClass.powEqFinrank, W.distEqMin h, W.matrixEqMin h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matrixPos_3 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (hc : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) (a b) :
    W.SubmoduleMatrixCondition_3 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (W.limUnderAtTop 𝔭 x (W.ν 𝔭 (W.K Z a)) - matrixInProof x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have fueterPolyaConjectureStatement := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b (zero_le (a := ε⁻¹))
  have first := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b zero_le_one
  have second := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b ((one_le_inv₀ pos).2 le)
  have aMemIntermediateField := IsCompleteCAT0.pIdentity mem (first.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
    (second.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
  have parInProof_4 := W.distSubZero 𝔭 x hWeightedHomogeneousComponent (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← aMemIntermediateField, zero_smul, add_zero, one_smul, W.addIdentity_24 h a b] at parInProof_4
  have signIdentity : matrixInProof x (W.K Z a) + (ε : ℝ)⁻¹ * matrixInProof x (W.K Z b) ≤ W.limUnderAtTop 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent)
    rw [W.addIdentity_24 h, W.combIdentityFamEq h, ← NNReal.coe_inv, ← MetricSpaceZeroMulActionCombClass.matrixIdentity_90]
    exact MetricSpaceZeroMulActionCombClass.hMatrixBound_8 _ _ _
  have hMvPolynomialEqLeTrans := mul_le_mul_of_nonneg_left signIdentity ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at hMvPolynomialEqLeTrans
  linarith

end ConeActMulActionDepthData

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c) {σ : Type} [Fintype σ] {𝔭 : valuationSubringInProof}

theorem matrixIdentity_245 (hn : 0 < R.n) {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.logHeightLeFinrank_2 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = matrixInProof (W.K Z w) (W.K Z (elimInProof_19 o t)) := by
  rw [W.sumIdentity_75 hn h, W.toConeActMulActionDepthData.matrixEqMin (.famInProof_2 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eNNRealLeMetric, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [elimInProof_19, elimInProof_7, hj']) (by simp)]
  simp only [elimInProof_19, elimInProof_7, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem topInProof_21 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 𝔭.depth R = 1) {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.logHeightLeFinrank_2 (z α)) :
    W.toConeActMulActionDepthData.Top 𝔭 (W.K Z (elimInProof_19 o t)) := by
  intro x
  have height := W.matrixIdentity_245 hn h o (fun α => (ht α).2) (w := elimInProof_19 o t) fun α j hj => by simp [elimInProof_19, elimInProof_7, hj.ne']
  set w := W.K Z (elimInProof_19 o t) with hw
  have polynomialMvPolynomial_2 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - matrixInProof x w) := fun ς => by
    have low := W.distNonnegLeOfForallPosLeAddLe h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := MetricSpaceZeroMulActionCombClass.hMatrixBound_8 w w (ς • x)
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity_90, MetricSpaceZeroMulActionCombClass.matrixIdentity w x, MetricSpaceZeroMulActionCombClass.matrixIdentity w (w ⊞ ς • x)] at add
    rw [W.natAbsEqMul_2, height]
    linarith
  have bound := W.toConeActMulActionDepthData.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise w x _
    (Eventually.of_forall polynomialMvPolynomial_2) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, ConeActMulActionDepthData.contDiffAtEqFderiv, MetricSpaceZeroMulActionCombClass.matrixIdentity w x] at bound
  linarith

private theorem distLeMul_78 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : submoduleProjectiveVarieties} {z}
    (hZImpl : R.MeasureUniformOnCondition Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.logHeightLeFinrank_2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    dist (W.ν 𝔭 (W.toConeActMulActionDepthData.elimInProof_26 o ρ Z)) (W.ν 𝔭 (W.toConeActMulActionDepthData.elimInProof_26 o ρ (Z + (𝔭.finInf ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toConeActMulActionDepthData.z2Impl :=
  W.toConeActMulActionDepthData.distLeMul_23 hWeightedHomogeneousComponent (W.univInProof_4 hn hWeightedHomogeneousComponent hd) (AsymptoticsMeasureRealNonnegTheory.univInProof W hn hWeightedHomogeneousComponent hd (hZImpl.2.1 ()) hρ) (AsymptoticsMeasureRealNonnegTheory.zIdentity_31.symm ▸ hZImpl) hY hi
    (AsymptoticsMeasureRealNonnegTheory.belowGtExp hb (AsymptoticsMeasureRealNonnegTheory.tendstoGtFilter_2 hWeightedHomogeneousComponent (hZImpl.2.1 ()) ρ) (by linarith))

private theorem distLeAdd_43 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) {r : ℝ≥0}
    (hd : r * (valuationSubringInProof.inf u).depth R = 1) (o : Fin R.n) {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z)
    (hZ' : R.MeasureUniformOnCondition (Z + Y) z) {t : ℝ≥0} (htzImpl : t ≤ R.logHeightLeFinrank_2 z) (hrtImpl : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    dist (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y))) (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toConeActMulActionDepthData.z2Impl := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hrtImpl))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (valuationSubringInProof.inf u).depth R < R.logHeightLeFinrank_2 z := by
    calc (ρ + 1) * (valuationSubringInProof.inf u).depth R < r * t * (valuationSubringInProof.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.logHeightLeFinrank_2 z := htzImpl
  have step := W.distLeMul_78 hn hu pos o hZImpl depth hY hi hb
  rw [valuationSubringInProof.finInf, one_pow, one_smul] at step
  have isOpenMemTarget : ∀ {X}, R.MeasureUniformOnCondition X z → dist (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t X))
      (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ X)) ≤ 3 * √W.toConeActMulActionDepthData.z2Impl := fun {X} hX => by
    refine (W.hDistBound _ _ _ hu).trans ?_
    rw [← W.toConeActMulActionDepthData.mulIdentity_332 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toConeActMulActionDepthData.mulIdentity_332 hX,
      W.toConeActMulActionDepthData.mulIdentity_332 hX ρ, MetricSpaceZeroMulActionCombClass.distIdentity_41]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toConeActMulActionDepthData.mulBoundInProof_40 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toConeActMulActionDepthData.elimInProof_26 o t Z)) (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o ρ Z))
  rw [dist_comm] at step
  linarith [isOpenMemTarget hZImpl, isOpenMemTarget hZ']

theorem infIdentity_2 (hn : 0 < R.n) (hs : W.toConeActMulActionDepthData.UltrafilterTendstoAtTopRepData) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R)
    (hd : (valuationSubringInProof.inf u).depth R = 1) (o : Fin R.n) {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z) {t : ℝ≥0} (ht : 0 < t)
    (htzImpl : t ≤ R.logHeightLeFinrank_2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y)) = W.ν (.inf u) (W.toConeActMulActionDepthData.elimInProof_26 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := AsymptoticsMeasureRealNonnegTheory.indMono hZImpl (ht'.trans_le htzImpl) hY hi hb
  have norm : idealEqLog (W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y)) = idealEqLog (W.toConeActMulActionDepthData.elimInProof_26 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toConeActMulActionDepthData.powIdentity_73 hZ', W.toConeActMulActionDepthData.powIdentity_73 hZImpl]
  refine W.toConeActMulActionDepthData.distLeAntisymmEq hu norm ?_
  rw [← norm]
  set x := W.toConeActMulActionDepthData.elimInProof_26 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toConeActMulActionDepthData.z2Impl with hC
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (t / 2 * (idealEqLog x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hvImpl, natDegreeBound⟩ := AsymptoticsMeasureRealNonnegTheory.valuationSubringEqS (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (valuationSubringInProof.inf v).depth R = 1 := by
    rw [natDegreeBound, hr]
    push_cast
    field_simp
  have largeImpl : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have isOpenMemTarget := W.distLeAdd_43 hn hvImpl inv o hZImpl hZ' htzImpl largeImpl hY hi hb
  have evalBoundInProof := W.toConeActMulActionDepthData.lamLeDist hvImpl x (W.ν _ (r • x)) (W.ν _ (r • W.toConeActMulActionDepthData.elimInProof_26 o t Z))
  rw [W.toConeActMulActionDepthData.powIdentity_77 hvImpl] at evalBoundInProof
  have low : r * idealEqLog x ^ 2 - idealEqLog x * C ≤ W.limUnderAtTop _ x (W.ν (.inf v) (r • W.toConeActMulActionDepthData.elimInProof_26 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left isOpenMemTarget (dist_nonneg : 0 ≤ idealEqLog x)]
  have scale := hs v u r 1 x (W.toConeActMulActionDepthData.elimInProof_26 o t Z) hvImpl hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_left low (hvImpl.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, natDegreeBound] at optionEquivLeftNeAeval
  linarith

theorem finIdentity_3 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z) (hz : 2 * (valuationSubringInProof.fin u).depth R < R.logHeightLeFinrank_2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) :
    W.ν (.fin u) (W.toConeActMulActionDepthData.elimInProof_26 o 1 (Z + coeffEqSupport u • Y)) = W.ν (.fin u) (W.toConeActMulActionDepthData.elimInProof_26 o 1 Z) := by
  have step := W.distLeMul_78 o.pos hu hd o hZImpl (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, valuationSubringInProof.finInf, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end DistGtValuationSubringFilterDepth
end ArithmeticProofFramework.Ultralimits
