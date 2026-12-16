module

public import P.GaussianGeometryMethod.UltralimitSequences.DistLePow
public import P.GaussianGeometryMethod.UltralimitSequences.TowerConstants
public import P.GaussianGeometryMethod.UltralimitSequences.XBelow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
open UltrafilterFilterAtTopUniformOnData ConeActMulActionDepthData ProbabilityTheoryMeasurableIdTheory

variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] (o : Fin R.n)

def elimInProof_117 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then elimInProof_7 o t p.2 else 0

theorem elimIdentity_58 [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (elimInProof_117 o t α) = W.elimInProof_26 o t (Z α) := W.iteEqRightIteEqLeftGt h α (elimInProof_7 o t)

theorem matrixEqZero_108 {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) {α γ : σ} (hNeInProof : α ≠ γ) (s t : ℝ≥0) :
    matrixInProof (W.elimInProof_26 o s (Z α)) (W.elimInProof_26 o t (Z γ)) = 0 := by
  classical
  rw [← elimIdentity_58 W o h, ← elimIdentity_58 W o h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [elimInProof_117, hδ, hNeInProof]
  · simp [elimInProof_117, hδ]

theorem elimIdentity_75 {X Y : submoduleProjectiveVarieties} (h : FamImpl R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => elimInProof_7 o t p.2) = W.elimInProof_26 o t X ⊞ W.elimInProof_26 o t Y := W.finCasesConvLhsGt h _

theorem elimIdentity_60 {X V : submoduleProjectiveVarieties} (h : FamImpl R ![X, V]) {z} (hs : R.MeasureUniformOnCondition (V + (1 : uniformOnInProof) • X) z) (t : ℝ≥0) :
    (W.elimInProof_26 o t (V + (1 : uniformOnInProof) • X) ⊞ W.elimInProof_26 o t V : W.X) = W.elimInProof_26 o t X ⊞ W.elimInProof_26 o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : uniformOnInProof) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← elimIdentity_75 W o h, ← elimIdentity_75 W o (famInProof_17 h (β := 1) (cGt 1) h1 hs), ← updateEqAdd]
  exact W.updateIdentity_2 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (cGt 1) (cGt 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem valueNonneg_79 : 0 ≤ W.z2Impl := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le

variable {𝔭 : valuationSubringInProof} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : submoduleProjectiveVarieties} {realInProof_2 lowOnePoint : ℕ → ℝ}

theorem distLePow_54 (d : ValuationSubringLocLocXData R 𝔭 r z X L Y realInProof_2 lowOnePoint 1) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hc : W.RangeValuationSubringCondition 𝔭 𝔖)
    (hl : W.DepLamCondition 𝔭 𝔖 r z) (hV : R.MeasureUniformOnCondition V (z 0)) (hi : R.ProdRealCondition V ![X, L, Y])
    (hcd : W.contDiffAtEqFderiv 𝔭 (W.elimInProof_26 o r V) (W.elimInProof_26 o r (V + (1 : uniformOnInProof) • X)) = 0) :
    dist (W.ν 𝔭 (W.elimInProof_26 o r X ⊞ W.elimInProof_26 o r V)) (W.ν 𝔭 (W.elimInProof_26 o r L ⊞ W.elimInProof_26 o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xInProof_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MeasureUniformOnCondition (V + (1 : uniformOnInProof) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realConditionFinInf V).symm
  have xMembership_2 : FamImpl R ![X, V] := .famInProof_2 (finCasesInProof (measureRealNonneg hV d.detLog hi 0 d.realInProof_15))
  have fL : FamImpl R ![L, V] := .famInProof_2 (finCasesInProof (measureRealNonneg hV d.detLog hi 1 d.xInProof_7))
  have h5 := W.distLeMul_23 (o := o) hWeightedHomogeneousComponent hc hl hW d.locInProof_4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.elimInProof_26 o r (V + (1 : uniformOnInProof) • X + (𝔭.finInf ^ r) • Y) = W.elimInProof_26 o r (V + (1 : uniformOnInProof) • L) := by
    rw [one_smul uniformOnInProof L]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realConditionFinInf V).symm
  rw [e] at h5
  have h5' := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.z2Impl ≤ 4 * R.n * √W.z2Impl by gcongr; exact o.2.le)
  have p₁ : matrixInProof (W.elimInProof_26 o r (V + (1 : uniformOnInProof) • X)) (W.elimInProof_26 o r V) = 0 :=
    matrixEqZero_108 W o (famInProof_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : matrixInProof (W.elimInProof_26 o r (V + (1 : uniformOnInProof) • L)) (W.elimInProof_26 o r V) = 0 :=
    matrixEqZero_108 W o (famInProof_17 fL d.exp d.ne hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogeneousComponent (p₁.trans p₂.symm).le h5'
  rw [elimIdentity_60 W o xMembership_2 hW, elimIdentity_60 W o fL hVMemL, hcd] at h4
  have hn : idealEqLog (W.elimInProof_26 o r V) ≤ r * √W.z2Impl := W.mulBoundInProof_40 hV r
  have hz : √W.z2Impl ^ 2 = W.z2Impl := Real.sq_sqrt (valueNonneg_79 W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.z2Impl) * (r * √W.z2Impl) + 4 * (4 * R.n * √W.z2Impl) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem distLeE_6 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hc : W.RangeValuationSubringCondition 𝔭 𝔖) (hX : R.MeasureUniformOnCondition X realInProof_2) (hL : R.MeasureUniformOnCondition L lowOnePoint)
    (hX' : realInProof_2 ∈ 𝔖) (hL' : lowOnePoint ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvImpl : R.FilterLogCondition v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MeasureUniformOnCondition V v → R.ProdRealCondition V ![X, L, Y] →
      dist (W.ν 𝔭 (W.elimInProof_26 o t X ⊞ W.elimInProof_26 o t V)) (W.ν 𝔭 (W.elimInProof_26 o t L ⊞ W.elimInProof_26 o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.elimInProof_26 o t X)) (W.ν 𝔭 (W.elimInProof_26 o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogeneousComponent _ _ e (t * √W.z2Impl) fun m => ?_
  obtain ⟨V, hV, hi, elimInProof_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvImpl
  have mvPolynomialBound_4 : R.LocMeasureCondition_2 (Sum.elim (fun _ : Unit => X) V) _ := elimInProof_171 (fun _ _ x => x 0) _ hX
  have algebraMapInProof : R.LocMeasureCondition_2 (Sum.elim (fun _ : Unit => L) V) _ := elimInProof_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := FamImpl.famInProof_2 mvPolynomialBound_4
  have fL := FamImpl.famInProof_2 algebraMapInProof
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, elimInProof_117 o t (.inl ()), elimInProof_117 o t (.inl ()),
    fun l => elimInProof_117 o t (.inr l), fun l => elimInProof_117 o t (.inr l), xMembership_2, fL,
    hc _ _ mvPolynomialBound_4 (by rintro (_ | _) <;> assumption), hc _ _ algebraMapInProof (by rintro (_ | _) <;> assumption),
    elimIdentity_58 W o xMembership_2 t _, elimIdentity_58 W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [elimIdentity_58 W o xMembership_2, elimIdentity_58 W o fL]
    rfl
  · rw [elimIdentity_58 W o xMembership_2]
    exact W.mulBoundInProof_40 (hV.addGtLog k) t
  · simp only [elimIdentity_58 W o xMembership_2]
    exact matrixEqZero_108 W o xMembership_2 (Sum.inr_injective.ne hk) t t
  · rw [W.addIdentity_24 xMembership_2, W.addIdentity_24 fL, elimIdentity_58 W o xMembership_2, elimIdentity_58 W o xMembership_2, elimIdentity_58 W o fL, elimIdentity_58 W o fL]
    exact h (V k) (hV.addGtLog k) (zeroGtCongr (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem zMembership_3 {z : ℕ → ℝ} (h : TowerConstantsImpl R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

theorem finGtAdd {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P)
    {z} (hz : TowerConstantsImpl R 𝔖 z) (hs : R.FilterLogCondition z) (r : ℕ) :
    W.DepLamCondition (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz _, addGt_19 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * zModGtSub R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * zModGtSub R i) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJImpl
    rw [← expEqPow_3 hJImpl, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendstoFilter.eventually_ge_atTop 1] with i hi hPi hJImpl
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.primeLePow hPi hJImpl).2.2.2
  calc R.J i * ((valuationSubringInProof.fin P).finInf i : ℝ) = R.J i * P i := by simp [valuationSubringInProof.finInf]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJImpl two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJImpl
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJImpl, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJImpl) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJImpl two_ne_zero, oneLePowLeCeilLe hJImpl]

theorem finGtPow {P : ℕ → ℕ} {x} {X₂ : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X x) (h₂ : R.MeasureUniformOnCondition X₂ x)
    (hc : R.RealZMODCondition (fun i => P i ^ r) X X₂) :
    ValuationSubringLocLocXData R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjoinRootMaximalIdeal (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, locInProof_20 _ (h.1 ()) (h₂.1 ()), cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    belowInProof_6 _ h h₂ ?_, ?_⟩
  · have e : (valuationSubringInProof.fin P).finInf ^ r = coeffEqSupport fun i => P i ^ r := funext fun i => by simp [valuationSubringInProof.finInf]
    rw [one_smul, e]
    exact realCondition hc
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - r) (by omega), IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
    rw [le_div_iff₀ hJImpl]
    linarith
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - 0) (by omega), IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos hJImpl (Real.exp_pos (x i))]

theorem distLePow_19 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P) {x}
    (hx : TowerConstantsImpl R 𝔖 x) {X₂ : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X x) (h₂ : R.MeasureUniformOnCondition X₂ x) (r : ℕ)
    (hc : R.RealZMODCondition (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.elimInProof_26 o r X)) (W.ν (.fin P) (W.elimInProof_26 o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl := by
  have hl := finGtAdd W hP hg hx (h.2.1 ()) r
  have d := finGtPow h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2Impl := by
    have := valueNonneg_79 W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_6 W o (finInProof_4 hP) hg.1 h h₂ (zMembership_3 hx) (zMembership_3 hx)
    d.locInProof_4 top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine distLePow_54 W o d (finInProof_4 hP) hg.1 hl hV hi ?_
  have cVImpl : R.LocMeasureCondition_2 ![V, X] _ := measureRealNonneg hV d.detLog hi 0 h
  have evalEqZero_3 : FamImpl R ![V + (1 : uniformOnInProof) • X, V] :=
    famInProof_17 (.famInProof_2 (finCasesInProof cVImpl)) d.exp d.ne (d.detLogBelow hV hi).1
  rw [one_smul] at evalEqZero_3 ⊢
  have clean : W.ScalarColumnImageDepCondition (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVImpl (Fin.forall_fin_two.2 ⟨top.1, zMembership_3 hx⟩) (by simpa using d.factorialBound)
  exact clean _ (W.rangeMembership_4 evalEqZero_3 r 0) _ (W.rangeMembership_4 evalEqZero_3 r 1)

end ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
