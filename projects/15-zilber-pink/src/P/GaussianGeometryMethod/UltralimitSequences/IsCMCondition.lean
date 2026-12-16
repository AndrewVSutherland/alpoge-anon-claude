module
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import P.GaussianGeometryMethod.UltralimitSequences.SubfieldGtElim
import P.ResidueGeometry.FiltrationSystems.ExistsEtaleChart

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
open IndexOfDiscreteTheory OfDiscreteFiniteIcoTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {κ τ : Type} [Fintype κ] [Fintype τ]
structure IsCMCondition (R : UltrafilterFilterAtTopUniformOnData) (X Y : κ → submoduleProjectiveVarieties) (W : τ → submoduleProjectiveVarieties) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hElimGt : R.LocMeasureCondition_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealQuotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLogBound_4 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.logHeightLeFinrank_2 fun i => Real.log (u i)
  transLt : R.FilterLogCondition y
  size : R.FilterLogCondition fun i => x i + Real.log (u i)
variable {X Y : κ → submoduleProjectiveVarieties} {W : τ → submoduleProjectiveVarieties} {x y w u}
private theorem IsCMCondition.tendstoGtLog_27 (h : R.IsCMCondition X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.transLt.2
  refine tendstoFilter_2 (C := c) ?_
  filter_upwards [h.hLogBound_4, hc, oneLeLog_13 (R := R), valuePos_18] with i hu hy hl hJImpl
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 hJImpl.le), div_le_iff₀ hJImpl]
  linarith [hu.2]
private theorem IsCMCondition.tendstoGtFilter_5 (h : R.IsCMCondition X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 y)) := by
  have := h.transLt.tendstoGtAtTop_5.add ((tendstoGtLog_8 (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.idealQuotient] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem IsCMCondition.tendstoGtLog_20 (h : R.IsCMCondition X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.logHeightLeFinrank_2 fun i => Real.log (u i))) :=
  (hz.add h.tendstoGtLog_27).congr fun _ => (add_div _ _ _).symm
private theorem IsCMCondition.tendstoGtLog_21 (h : R.IsCMCondition X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.logHeightLeFinrank_2 fun i => Real.log (u i))) :=
  (hz.sub h.tendstoGtLog_27).congr fun _ => (sub_div _ _ _).symm
private theorem IsCMCondition.logEqExp (h : R.IsCMCondition X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.hLogBound_4, h.idealQuotient, valuePos_18, oneLeLog_13] with i hu hx hJImpl hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log hJImpl] at h1
  refine ⟨hJImpl, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log hJImpl, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log hJImpl, sq]
private theorem IsCMCondition.oneLeExp_8 (h : R.IsCMCondition X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.logEqExp] with i ⟨hJImpl, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem IsCMCondition.oneLeExp_4 (h : R.IsCMCondition X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.tendstoGtLog_27.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (tendstoGtLog_8 (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.logHeightLeFinrank_2 fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.logEqExp, h1, h2] with i ⟨hJImpl, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ hJImpl] at h1
  rw [div_lt_iff₀ hJImpl] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hJImpl]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem IsCMCondition.logGt_2 (h : R.IsCMCondition X Y W x y w u) : R.FilterLogCondition fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.transLt.1, h.logEqExp] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.idealQuotient, h.logEqExp] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem zIdentity_49 (Z : submoduleProjectiveVarieties) : coeffEqSupport (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem IsCMCondition.addGtLog_3 (h : R.IsCMCondition X Y W x y w u) (k : κ) :
    R.MeasureUniformOnCondition (X k + coeffEqSupport u • Y k) fun i => y i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.oneLeExp_4 h.logGt_2
  rw [zIdentity_49, add_comm] at this
  exact this
theorem IsCMCondition.addGtLog_2 (h : R.IsCMCondition X Y W x y w u) (k : κ) :
    R.MeasureUniformOnCondition (coeffEqSupport u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.oneLeExp_8 h.size
  rw [zIdentity_49] at this
  exact this
theorem IsCMCondition.logIdentity_32 (h : R.IsCMCondition X Y W x y w u) : R.logHeightLeFinrank_2 (fun i => Real.log (u i)) ≤ R.logHeightLeFinrank_2 y ∧ R.logHeightLeFinrank_2 x = R.logHeightLeFinrank_2 y ∧
    R.logHeightLeFinrank_2 (fun i => x i + Real.log (u i)) = R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 (fun i => Real.log (u i)) ∧
    R.logHeightLeFinrank_2 (fun i => y i + Real.log (u i)) = R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendstoGtLog_27 h.transLt.tendstoGtAtTop_5 ?_, limsupENNRealIdentity h.tendstoGtFilter_5,
    limsupENNRealIdentity (h.tendstoGtLog_20 h.tendstoGtFilter_5), limsupENNRealIdentity (h.tendstoGtLog_20 h.transLt.tendstoGtAtTop_5)⟩
  filter_upwards [h.hLogBound_4, h.logEqExp] with i hu ⟨hJImpl, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJImpl.le
theorem IsCMCondition.subfieldGtElim (h : R.IsCMCondition X Y W x y w u) :
    R.subfieldInProof_2 (Sum.elim (fun k => X k + coeffEqSupport u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logHeightLeFinrank_2 y - R.logHeightLeFinrank_2 fun i => Real.log (u i)) fun β => R.logHeightLeFinrank_2 (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.LocMeasureCondition_2 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.hElimGt.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := subfieldGtElim_2 hc h.oneLeExp_4 (h.tendstoGtLog_20 h.transLt.tendstoGtAtTop_5) (h.tendstoGtLog_21 h.tendstoGtFilter_5)
  rw [show (fun k => X k + coeffEqSupport u • Y k) = fun k => coeffEqSupport u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem IsCMCondition.subfieldGtElim_3 (h : R.IsCMCondition X Y W x y w u) :
    R.subfieldInProof_2 (Sum.elim (fun k => coeffEqSupport u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.logHeightLeFinrank_2 y + R.logHeightLeFinrank_2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logHeightLeFinrank_2 y - R.logHeightLeFinrank_2 fun i => Real.log (u i)) fun β => R.logHeightLeFinrank_2 (w β))) :=
  subfieldGtElim_2 h.hElimGt h.oneLeExp_8 (h.tendstoGtLog_20 h.tendstoGtFilter_5) (h.tendstoGtLog_21 h.transLt.tendstoGtAtTop_5)
theorem existsProjectiveVarietiesReal_2 {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i))
    (detEqFromCols : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.MeasureUniformOnCondition_3 Z fun α i => ∏ b with c b = detEqFromCols α, Q b i) :
    ∃ H : κ → Set ProjectiveVarietiesImpl, ProjectiveVarietiesPairwiseCondition H ∧ ∀ b, ∀ g ∈ H b, ∀ α, detEqFromCols α = c b → R.RealZMODCondition (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : ProjectiveVarietiesImpl := fun i => if hi : P i then (exists_etaleChart detEqFromCols c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset MixedAlphabetIndex := fun b i => {α | detEqFromCols α = c b}.toFinset.image fun α => ResidueGeometry.coordIndex (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : subgroupEquiv).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine FilterRealCondition.mono' (FilterRealCondition.algebraMapInProof_6 hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (exists_etaleChart detEqFromCols c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (exists_etaleChart detEqFromCols c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (ResidueGeometry.coordIndex (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
