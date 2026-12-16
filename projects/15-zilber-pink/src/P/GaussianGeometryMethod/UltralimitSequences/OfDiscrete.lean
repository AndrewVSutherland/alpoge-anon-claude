module

public import P.GaussianGeometryMethod.UltralimitSequences.DistLeMul
public import P.GaussianGeometryMethod.UltralimitSequences.DifferentiableOnIccCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory
open UltrafilterFilterAtTopUniformOnData ConeActMulActionDepthData MeasureRealNonnegMeasureRealMonoTheory L2

variable {R : UltrafilterFilterAtTopUniformOnData} {W : ConeActMulActionDepthData R} {w : ℕ → Fin R.n → ℝ≥0}

theorem finInf_2 (hw : ∀ i, SubMembershipCondition (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : valuationSubringInProof} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.DepLamCondition 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧
      DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ j < r, DifferentiableOnIccCondition W 𝔭 s a (e j) (e (j + 1)) 𝔭.finInf ∧
      DifferentiableOnIccCondition W 𝔭 s a (e j) (e (j + 1)) (-𝔭.finInf) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact finInf_3 hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨hvImpl, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using DifferentiableOnIccCondition.dualInProof_20 h0 h1 h2 hu hu' hvImpl hv',
      by simpa [← pow_succ] using DifferentiableOnIccCondition.dualInProof_20 h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def ofDiscreteInProof {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def zModGtSub {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def elimInProof_66 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def elimInProof_56 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteInProof w r (α, p.2)) 0

private def sqrtBound (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sqrtBoundMembership {𝔭 : valuationSubringInProof} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, sqrtBound z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem sqrtBoundElim (hw : ∀ i, SubMembershipCondition (w (i + 1)) (w i)) {𝔭 : valuationSubringInProof} {𝔖 r z}
    (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableOnIccCondition W 𝔭 (sqrtBound z r m) (elimInProof_56 w r m + elimInProof_66 w r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → zModGtSub r l k ≠ zModGtSub r l k' := fun k k' _ _ => by
    unfold zModGtSub; split_ifs <;> simp <;> omega
  have key := finInf_2 (a := elimInProof_56 w r m + elimInProof_66 w r l) hw hl (sqrtBoundMembership hl m) (zModGtSub r l)
    he
    (fun k hk => by unfold zModGtSub; split_ifs <;> simp [sqrtBound, *]; congr; omega)
    (fun k hk => by
      funext j; unfold zModGtSub
      by_cases hk0Impl : k = 0
      · simp [hk0Impl, elimInProof_56, elimInProof_66, ofDiscreteInProof]
      by_cases hMulNonneg : k < r
      · simp [hk0Impl, hMulNonneg, elimInProof_56, elimInProof_66]
      obtain rfl : k = r := by omega
      simp [elimInProof_56, elimInProof_66, ofDiscreteInProof, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [zModGtSub, hr.ne'] using key.1

private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z)
    (l l' : Fin m) : matrixInProof (W.K Z (elimInProof_66 w r l)) (W.K Z (elimInProof_66 w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [elimInProof_66, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → submoduleProjectiveVarieties} (h : FamImpl R Z) :
    W.K Z (elimInProof_56 w r m) = W.K (Z ∘ .inl) (ofDiscreteInProof w r) := by
  rw [W.locLamGt Z Function.Embedding.inl (elimInProof_56 w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem finInfIdentity (hw : ∀ i, SubMembershipCondition (w (i + 1)) (w i)) {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖}
    (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties}
    (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteInProof w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteInProof w r)) := by
  have factorialBound : ∀ m : ℕ, ∃ V : Fin m × Fin r → submoduleProjectiveVarieties,
      R.LocMeasureCondition_2 (Sum.elim ![Z, Y] V) (sqrtBound z r m) ∧
      (R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] →
        R.LocMeasureCondition_2 (Sum.elim ![Z + (𝔭.finInf ^ r) • Y, Y] V) (sqrtBound z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.finInf i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.finInf ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.finInf i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have hHV_17 : ∀ {m : ℕ} (V : Fin m × Fin r → submoduleProjectiveVarieties),
      mvPolynomialDvdAeval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.finInf ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [mvPolynomialDvdAeval, Function.update]
    · simp [mvPolynomialDvdAeval]
  have elimInProof_171 : R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := factorialBound 1
    have := ((sqrtBoundElim hw hr hl (m := 1) 0) _ hV).1
    rw [hHV_17] at this
    exact this.comp Function.Embedding.inl
  refine ⟨elimInProof_171, dist_le_zero.mp ?_⟩
  refine W.distLeE_2 hWeightedHomogeneousComponent _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := factorialBound m
  have hV' := hV' elimInProof_171
  have hF := FamImpl.famInProof_2 hV
  have hF' := FamImpl.famInProof_2 hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, elimInProof_56 w r m, elimInProof_56 w r m,
    fun l => elimInProof_66 w r l, fun l => elimInProof_66 w r l, hF, hF', hc _ _ hV (sqrtBoundMembership hl m),
    hc _ _ hV' (sqrtBoundMembership hl m), by rw [elimEqInl_2 hF]; rfl, by rw [elimEqInl_2 hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.embeddingSubtypeEq hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [elimInProof_66] at hα
    · rfl
  · beta_reduce
    calc idealEqLog (W.K _ (elimInProof_66 w r l)) = √(idealEqLog (W.K _ (elimInProof_66 w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, elimEqMin_2 hF]; simp
  · simp only [elimEqMin_2 hF, hll, ite_false]
  · rw [← hHV_17, ((sqrtBoundElim hw hr hl l) _ hV).2, dist_self]

theorem yGt {Z Y : submoduleProjectiveVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i =>
      fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))) :
    R.ProdRealCondition Z fun _ : Unit => Y := by
  have measurableGtENNReal : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : MixedSampleSpace → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.measurableSetInProof_2 (hf.comp fun g => g = x)
  unfold UltrafilterFilterAtTopUniformOnData.ProdRealCondition
  refine hi.mono (fun i => valueNonneg_27 _ _) fun i => ?_
  have hZ' := measurableGtENNReal _ (hZImpl i)
  have hY' := measurableGtENNReal _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : productUniformMeasure.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (productUniformMeasure.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω (_ : Unit) => Y i ω) =
      ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact ciSupLeMapMeasureRealApplyLe _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem optionFinCases {X Y : submoduleProjectiveVarieties} {x y} (hX : R.MeasureUniformOnCondition X x) (hY : R.MeasureUniformOnCondition Y y)
    (h : R.ProdRealCondition Y fun _ : Unit => X) : R.LocMeasureCondition_2 ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory
