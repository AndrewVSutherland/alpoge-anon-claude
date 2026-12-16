module
public import P.GaussianGeometryMethod.UltralimitSequences.FinUniv

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : UltrafilterFilterAtTopUniformOnData} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → submoduleProjectiveVarieties} {z : ρ → ℕ → ℝ}

theorem updateGtAdd (h : R.LocMeasureCondition_2 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i,
    DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.MeasureUniformOnCondition (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.LocMeasureCondition_2 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UltrafilterFilterAtTopUniformOnData.updateGt_3 h α f hf ⟨1, UltrafilterFilterAtTopUniformOnData.FilterRealCondition.mono'
    (UltrafilterFilterAtTopUniformOnData.MeasureUniformOnCondition.finitePlaceEqFinrank hs) (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  have : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJImpl, ← Real.exp_log hJImpl, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun _ hω => lt_of_le_of_lt this hω

theorem updateInProof_4 (h : R.LocMeasureCondition_2 V z) {α γ : ρ} (hNeInProof : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCondition_2 (update V α (V α +
        V γ)) z :=
  updateGtAdd h α (fun _ x => x γ) (fun _ _ _ hx => hx γ hNeInProof.symm) (UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.addGtLog h γ)
      hle

theorem updateIdentity_23 (W : ConeActMulActionDepthData R) (h : ConeActMulActionDepthData.FamImpl R V) {α γ : ρ} (hNeInProof : α ≠ γ)
    (hs : ∃ s, R.MeasureUniformOnCondition (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, subMembership (fun j => b (α, j)) l ≤ subMembership (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  simpa only [one_smul] using W.updateIdentity_2 V α γ 1 1 b hNeInProof h.1 h.2 (UltrafilterFilterAtTopUniformOnData.cGt 1)
    (UltrafilterFilterAtTopUniformOnData.cGt 1) (.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb

structure PairFilterLogUpdateCommData (R : UltrafilterFilterAtTopUniformOnData) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hPDistinct : α ≠ p
  hQDistinct_2 : α ≠ q
  hNeInProof_3 : α ≠ γ
  natDegreeEqEval : p ≠ q
  hQDistinct : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) +
      Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem logNonneg_10 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1).mono fun _ hi => Real.log_nonneg hi

theorem filterUpwardsInProof_2 {x y w : ℕ → ℝ} (hy : R.FilterLogCondition y) (hw : R.FilterLogCondition w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLogCondition x := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hwc, h] with i h1 h2 using h2.2.trans h1

omit [DecidableEq ρ] in
theorem PairFilterLogUpdateCommData.logGt_3 (s : PairFilterLogUpdateCommData R u z α p q γ) (h : R.LocMeasureCondition_2 V z) : R.FilterLogCondition fun i => z p i +
    Real.log (u i) := by
  refine filterUpwardsInProof_2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, logNonneg_10 (R := R)] with i h1 hJImpl
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  constructor <;> linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem PairFilterLogUpdateCommData.signIdentity (s : PairFilterLogUpdateCommData R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤
    z α i := by
  filter_upwards [s.pair, s.top, s.low, logNonneg_10 (R := R)] with i h1 h2 h3 hJImpl
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  linarith [h1.1]

omit [DecidableEq ρ] in
theorem PairFilterLogUpdateCommData.addGtLog (s : PairFilterLogUpdateCommData R u z α p q γ) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (h : R.LocMeasureCondition_2 V z) :
    R.MeasureUniformOnCondition (coeffEqSupport u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ (Unit ⊕ Empty) ↪ ρ :=
    ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
      rintro (_ | _ | x) (_ | _ | y) hx <;>
        first | rfl | exact absurd hx s.natDegreeEqEval | exact absurd hx.symm s.natDegreeEqEval | exact x.elim | exact
            y.elim⟩
  have hc := h.comp e
  have hP : R.IsCMCondition (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty →
      submoduleProjectiveVarieties) (z p) (z q) Empty.elim u :=
    { hElimGt := by
        convert hc using 1 <;> funext x <;> rcases x with _ | _ | x <;> first | rfl | exact x.elim
      idealQuotient := s.pair.mono fun _ hi => hi.1
      hLogBound_4 := by filter_upwards [hu.1, s.pair] with i h1 h2 using ⟨h1, h2.2⟩
      depth := hu.2.2 u rfl
      transLt := h.2.1 q
      size := s.logGt_3 h }
  exact hP.addGtLog_2 ()

theorem PairFilterLogUpdateCommData.updateInProof_12 (s : PairFilterLogUpdateCommData R u z α p q γ) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (h : R.LocMeasureCondition_2 V z) :
    R.LocMeasureCondition_2 (update V α (V α + (coeffEqSupport u • V p + V q))) z :=
  updateGtAdd h α (fun i x => (u i : ℤ) * x p + x q)
    (fun _ _ _ hx => by simp only [hx p s.hPDistinct.symm, hx q s.hQDistinct_2.symm]) (s.addGtLog hu h) s.top

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem infIdentity_7 (hn : 0 < R.n) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (s : PairFilterLogUpdateCommData R u z α p q γ) (h : R.LocMeasureCondition_2 V z)
    (hpq : SubMembershipCondition (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (coeffEqSupport u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have hV' := s.updateInProof_12 hu h
  have e1 := DistGtValuationSubringFilterDepth.updateIdentity_12 W hn hu (hu.2.2 u rfl) h s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have e2 := DistGtValuationSubringFilterDepth.updateIdentity_12 W hn hu (hu.2.2 u rfl) hV' s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  rw [update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm] at e2
  change W.ν _ (W.K (update V p (coeffEqSupport u • V p + V q)) w) = _ at e1
  change W.ν _ (W.K (update _ p (coeffEqSupport u • V p + V q)) w) = _ at e2
  have hG : ConeActMulActionDepthData.FamImpl R (update V p (coeffEqSupport u • V p + V q)) := by
    simpa only [one_smul] using ConeActMulActionDepthData.FamImpl.mvPolynomialDvdAeval (ConeActMulActionDepthData.FamImpl.famInProof_2 h) s.natDegreeEqEval (β := coeffEqSupport u) (χ :=
        1)
      hu.2.1 (hu.1.mono fun i (hi : 2 ≤ u i) => by simp only [coeffEqSupport]; omega) ⟨_,
          by rw [one_smul]; exact s.addGtLog hu h⟩
  have e3Impl := updateIdentity_23 W.toConeActMulActionDepthData hG s.hPDistinct ⟨z α, by
    rw [update_of_ne s.hPDistinct, update_self]
    simpa using UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.addGtLog hV' α⟩
    (b := w) (fun l => by simp only [updateComm, le_refl])
  rw [update_of_ne s.hPDistinct, update_self, update_comm s.hPDistinct.symm] at e3Impl
  rw [← e2, e3Impl, e1]

theorem infIdentity_4 (hn : 0 < R.n) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (s : PairFilterLogUpdateCommData R u z α p q γ) (h : R.LocMeasureCondition_2 V z)
    (hpq : SubMembershipCondition (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j))
    (updateComm_2 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have hA := updateInProof_4 h s.hNeInProof_3 s.signIdentity
  have hV₁ := updateInProof_4 h s.hQDistinct s.low
  have hsq : R.MeasureUniformOnCondition (V q + V γ) (z q) := by simpa using UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.addGtLog hV₁ q
  rw [← infIdentity_7 W hn hu s hA hpq updateComm,
    ← updateIdentity_23 W.toConeActMulActionDepthData (ConeActMulActionDepthData.FamImpl.famInProof_2 (s.updateInProof_12 hu hA)) s.hQDistinct
      ⟨z q, by simpa [update_of_ne s.hQDistinct_2.symm, update_of_ne s.hNeInProof_3.symm] using hsq⟩ (fun l => by simp
          only [updateComm_2, le_refl]),
    ← updateIdentity_23 W.toConeActMulActionDepthData (ConeActMulActionDepthData.FamImpl.famInProof_2 h) s.hQDistinct ⟨z q, hsq⟩ (fun l => by simp only [updateComm_2,
        le_refl]),
    ← infIdentity_7 W hn hu s hV₁ hpq updateComm]
  congr 2
  funext δ i ω
  by_cases valuationInProof_99 : δ = α
  · subst valuationInProof_99
    simp [update_of_ne, s.hQDistinct_2, s.natDegreeEqEval, s.hQDistinct_2.symm, s.hPDistinct.symm]
    ring
  by_cases hQParamIdentity : δ = q
  · subst hQParamIdentity
    simp [update_of_ne, s.hQDistinct_2, s.hQDistinct_2.symm, s.hNeInProof_3.symm]
  simp [update_of_ne, valuationInProof_99, hQParamIdentity]

end ArithmeticProofFramework.Ultralimits.UltrafilterLamPlaceClsData
