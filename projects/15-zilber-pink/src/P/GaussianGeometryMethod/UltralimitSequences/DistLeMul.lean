module

public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
public import P.GaussianGeometryEstimates.Ultralimits.DistBound2
import P.GaussianGeometryMethod.UltralimitSequences.DifferentiableOnIccCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace ConeActMulActionDepthData
open UltrafilterFilterAtTopUniformOnData MeasureRealNonnegMeasureRealMonoTheory L2
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

private theorem exists_etaleChart {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) {m : ℕ}
    (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddIdentityMatrixCombData W.X _ Γ),
      Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  obtain ⟨c', hc', hs⟩ := c.combIdentity fun o : Option (Fin m) => o.elim a b
  refine ⟨_, c', ?_, (hs none).trans (congrFun hc a),
    fun l => (hs (some l)).trans (congrFun hc (b l))⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (congrFun hc _).symm.trans (hc' w).symm⟩
theorem distLeE_2 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → submoduleProjectiveVarieties) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), FamImpl R Z ∧ FamImpl R Z' ∧ W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z)) ∧
      W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧
      (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, idealEqLog (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => matrixInProof (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.distLeE_3 hWeightedHomogeneousComponent x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hZImpl, hZ', hc, hc', rfl, rfl, hb, hN, ho, hd⟩ := h m
  obtain ⟨Γ, c, hcSImpl, hca, hcb⟩ := W.exists_etaleChart hZImpl a b
  obtain ⟨Γ', c', hLeTransIdentity_17, hCoeffDistinct, hCoeffDistinct_2⟩ := W.exists_etaleChart hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', hcSImpl, hLeTransIdentity_17, hca, hCoeffDistinct,
    fun l => ⟨hcb l, (hCoeffDistinct_2 l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  simpa only [W.addIdentity_24 hZImpl, W.addIdentity_24 hZ', hb l] using hd l
private def ofDiscreteInProof (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem distLeMul_34 {X Y : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteInProof R.n r)) (W.ζ r X) ≤ R.n * √W.z2Impl := by
  have hF := FamImpl.famInProof_2 h
  have := W.hValuePos_7
  have t₀ := mul_le_mul_of_nonneg_right (topLePow_2 R.n r) W.hValuePos_7.le
  have t₁ := mul_le_mul_of_nonneg_right (topLePow_2 R.n 0) W.hValuePos_7.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [show W.ζ r X = _ from (W.iteEqRightIteEqLeftGt hF 0 (top R.n r)).symm, W.distEqMin hF, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by unfold z2Impl; positivity), z2Impl]
  simp [ofDiscreteInProof, top, Finset.sum_mul, mul_assoc] at t₀ t₁ ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n) 3) W.hValuePos_7.le]
private def zModGtSub {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def elimInProof_66 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def elimInProof_56 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteInProof n r (α, p.2)) 0

private def sqrtBound (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sqrtBoundMembership {𝔭 : valuationSubringInProof} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, sqrtBound z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le r)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1
private theorem sqrtBoundElim {𝔭 : valuationSubringInProof} {𝔖 r z} (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z) {m : ℕ}
    (l : Fin m) :
    DifferentiableOnIccCondition W 𝔭 (sqrtBound z r m) (elimInProof_56 R.n r m + elimInProof_66 R.n r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key := MeasureRealNonnegMeasureRealMonoTheory.finInf_2 (a := elimInProof_56 R.n (k + 1) m + elimInProof_66 R.n (k + 1) l) hl
    (W.sqrtBoundMembership hl m) (zModGtSub (k + 1) l) (fun _ _ _ _ e => by
      simp only [zModGtSub] at e; split_ifs at e <;> (try simp_all [Fin.ext_iff]) <;> omega)
    (fun k' _ => by unfold zModGtSub; split_ifs <;> simp_all [sqrtBound] <;> congr 1 <;> omega)
    (fun k' _ => by
      funext j; unfold zModGtSub; split_ifs <;> simp_all [elimInProof_56, elimInProof_66, ofDiscreteInProof] <;> congr 1 <;> omega)
    k k.lt_succ_self
  simpa [zModGtSub] using key.1
private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z) (l l' : Fin m) :
    matrixInProof (W.K Z (elimInProof_66 R.n r l)) (W.K Z (elimInProof_66 R.n r l')) =
      if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [elimInProof_66, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
  by_cases hll : l = l'
  · subst hll
    simp
  · simp [hll]
private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z) :
    W.K Z (elimInProof_56 R.n r m) = W.K (Z ∘ .inl) (ofDiscreteInProof R.n r) := by
  refine (W.locLamGt Z Function.Embedding.inl _ h.1 h.2 ?_).trans rfl
  rintro ⟨α | q, j⟩ hp
  · exact absurd ⟨α, rfl⟩ hp
  · rfl
private theorem finInfIdentity {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteInProof R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteInProof R.n r)) := by
  have hsh {m} (V : Fin m × Fin r → submoduleProjectiveVarieties) :
      MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.finInf ^ r) • Y, Y] V := by
    ext (α | q) : 1
    · fin_cases α <;> simp [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]
    · simp [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]
  have build m : ∃ V : Fin (m + 1) × Fin r → submoduleProjectiveVarieties, R.LocMeasureCondition_2 (Sum.elim ![Z, Y] V) (sqrtBound z r _) ∧
      R.LocMeasureCondition_2 (Sum.elim ![Z + (𝔭.finInf ^ r) • Y, Y] V) (sqrtBound z r (m + 1)) := by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin (m + 1) × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    have hV := hV (fun γ _ x => x γ) ![z 0, z r] h
    exact ⟨V, hV, hsh V ▸ (W.sqrtBoundElim hr hl (Fin.last m) _ hV).1⟩
  refine ⟨(build 0).choose_spec.2.comp Function.Embedding.inl, dist_le_zero.1 (W.distLeE_2 hWeightedHomogeneousComponent _ _ 0
    √(∑ k : Fin r, ∑ j, ∑ j', (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' *
      ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)⟩
  obtain ⟨V, hV, hV'⟩ := build m
  have hF := FamImpl.famInProof_2 hV
  have hF' := FamImpl.famInProof_2 hV'
  refine ⟨_, inferInstance, _, _, _, _, fun l => elimInProof_66 R.n r l.castSucc, _, hF, hF',
    hc _ _ hV (W.sqrtBoundMembership hl _), hc _ _ hV' (W.sqrtBoundMembership hl _), W.elimEqInl_2 hF, W.elimEqInl_2 hF',
    fun l => W.embeddingSubtypeEq hF hF' _ fun α ⟨_, hj⟩ => by cases α; exacts [(hj rfl).elim, rfl],
    fun l => Real.le_sqrt_of_sq_le ((MetricSpaceZeroMulActionCombClass.powEqFinrank _).trans ((W.elimEqMin_2 hF _ _).trans
      (if_pos rfl))).le,
    fun l l' hll => (W.elimEqMin_2 hF _ _).trans (if_neg ((Fin.castSucc_injective _).ne hll)),
    fun l => ?_⟩
  rw [← hsh V, (W.sqrtBoundElim hr hl l.castSucc _ hV).2, dist_self]
theorem distLeMul_54 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * R.n * √W.z2Impl := by
  obtain ⟨h', he⟩ := W.finInfIdentity hWeightedHomogeneousComponent hc hr hl h
  have := add_le_add ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans ((dist_comm _ _).trans_le (W.distLeMul_34 h r)))
    ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 h' r))
  rw [← he] at this
  exact (dist_triangle _ _ _).trans (this.trans_eq (by ring))
private theorem yGt {Z Y : submoduleProjectiveVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i =>
      fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))) :
    R.ProdRealCondition Z fun _ : Unit => Y := by
  refine FilterRealCondition.mono hi (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete
      ((measurableInProof (hZImpl i)).prodMk (measurableInProof (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurableInProof (hY i))] at this
private theorem optionFinCases {X Y : submoduleProjectiveVarieties} {x y} (hX : R.MeasureUniformOnCondition X x) (hY : R.MeasureUniformOnCondition Y y)
    (h : R.ProdRealCondition Y fun _ : Unit => X) : R.LocMeasureCondition_2 ![X, Y] ![x, y] := by
  have c := LocMeasureCondition_2.option (V := fun _ : Unit => X) hX hY h
  let e : Fin 2 ↪ Option Unit :=
    ⟨![some (), none], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert c.comp e using 1 <;> funext α <;> fin_cases α <;> rfl
theorem distLeMul_29 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hl : W.DepLamCondition 𝔭 𝔖 r z)
    {Z Y : submoduleProjectiveVarieties} (hZImpl : R.MeasureUniformOnCondition Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * R.n * √W.z2Impl := by
  have hLogEqLogLeSubOneOfPos_2 i : Loc (Z i) := hZImpl.1 () i
  have hMLeR_2 : ∀ᶠ i in (R.U : Filter ℕ),
      |((𝔭.finInf ^ r) i : ℝ)| * (Real.exp (z r i) / R.J i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
    filter_upwards [MeasureRealNonnegMeasureRealMonoTheory.finInfLeExp hl r le_rfl, tendstoFilter.eventually_ge_atTop 0]
      with i h₁ hJImpl
    rw [Pi.pow_apply, Int.cast_pow, abs_pow,
      abs_of_nonneg (by exact_mod_cast MeasureRealNonnegMeasureRealMonoTheory.finInfNonneg 𝔭 i), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ hJImpl
  have hZ' : R.MeasureUniformOnCondition (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (V := fun _ : Unit => Y) (fun _ => hY) (yGt hLogEqLogLeSubOneOfPos_2 hY hi)
      (fun i v => (𝔭.finInf ^ r) i * v ()) ⟨1, MeasureRealNonnegMeasureRealMonoTheory.belowInProof_2 hb _ hMLeR_2⟩).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, W.famFamEq hZImpl 0, W.famFamEq hZ' 0, MetricSpaceZeroMulActionCombClass.zero_smul', dist_self]
    positivity
  have hDepEqAlgebraMap : ∀ α i, Loc (![Z, Y] α i) := Fin.forall_fin_two.2 ⟨hLogEqLogLeSubOneOfPos_2, hY⟩
  obtain ⟨X, hX, singleInProof_50⟩ := indepFunGt hDepEqAlgebraMap (hl.1 r le_rfl).2
  have indepInProof_41 : R.ProdRealCondition X ![Z, Y] := zeroGtCongr (hX.1 ()) hDepEqAlgebraMap singleInProof_50
  obtain ⟨hXY, hIndepIff⟩ : R.MeasureUniformOnCondition (X + Y) (z r) ∧ R.ProdRealCondition (X + Y) ![Z, Y] :=
    addGt_9 hX hDepEqAlgebraMap indepInProof_41 (fun _ v => v 1) ⟨1, by simpa using hb⟩
  have d₁ := W.distLeMul_54 hWeightedHomogeneousComponent hc hr hl
    (optionFinCases hZ' hX (indepInProof_41.comp (hX.1 ()) hDepEqAlgebraMap fun _ i v => v 0 + (𝔭.finInf ^ r) i * v 1))
  have d₂ := W.distLeMul_54 hWeightedHomogeneousComponent hc hr hl
    (optionFinCases hZImpl hXY (hIndepIff.comp (hXY.1 ()) hDepEqAlgebraMap fun _ _ v => v 0))
  rw [smul_add, ← add_assoc, add_right_comm] at d₂
  exact ((dist_triangle_right _ _ _).trans (add_le_add d₂ d₁)).trans_eq (by ring)
end ConeActMulActionDepthData

end ArithmeticProofFramework.Ultralimits
