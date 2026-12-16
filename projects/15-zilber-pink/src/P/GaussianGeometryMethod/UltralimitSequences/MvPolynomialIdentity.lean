module
public import P.GaussianGeometryMethod.UltralimitSequences.TowerConstants
public import P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem logPos_3 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem expBound_23 {t v : ℝ} (ht : 0 < t) (hvImpl : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht hvImpl
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ hvImpl).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ hvImpl).1 (Nat.le_ceil (t / v))]

theorem filterUpwardsEventually {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.FilterExpCondition_2 (coeffEqSupport u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  rw [div_lt_iff₀ hJImpl] at hi
  simpa [coeffEqSupport] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem filterInProof_17 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem finInProof_6 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (valuationSubringInProof.fin u).SubringLamCondition R :=
  ⟨filterInProof_17 hw h, filterUpwardsEventually h, fun _ h' => nomatch h'⟩

theorem tendstoGtLog_15 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem realZMODCondition_5 {Q Q' : ℕ → ℕ} {Z Z' : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.RealZMODCondition Q' Z Z' := by
  refine UltrafilterFilterAtTopUniformOnData.FilterRealCondition.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem mulLeCard_2 (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.detEqFromCols α = c b → R.RealZMODCondition (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have hQ1Impl : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have hTendstoGtLog : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => tendstoGtLog_15 _ h0 hu r
  have hunif : R.MeasureUniformOnCondition_3 d.Z fun α => Q (d.detEqFromCols α) :=
    d.valuationIdentity_2 Q hQ1Impl fun k => ⟨filterUpwardsEventually (hTendstoGtLog k), (UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (hTendstoGtLog k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => filterInProof_17 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal_2 (fun α => ((d.hElimGt (d.detEqFromCols α)).1 ⟨α, rfl⟩)) d.detEqFromCols c
    (fun b i => u b i ^ r) two hunif

theorem mvPolynomialIdentity_10 (W : ConeActMulActionDepthData R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subInProof i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValuationCondition 𝔖 P)
    (ok : (valuationSubringInProof.fin fun i => ∏ P ∈ Ps i, P).SubringLamCondition R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, ConeActMulActionDepthData.TowerConstantsImpl R 𝔖 (z α) ∧ 0 < R.logHeightLeFinrank_2 (z α)) {Z : σ → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarietiesImpl)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCondition (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ depthInProof_6 R.n r * r * √W.z2Impl := by
  set filterInProof : valuationSubringInProof := .fin fun i => ∏ P ∈ Ps i, P
  set e := depthInProof_6 R.n r * r * √W.z2Impl
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z := fun α => ⟨_, h.addGtLog α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2
  have move : ∀ g : G, dist (g • W.ν filterInProof y) (W.ν filterInProof y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.projectiveVarieties_8, W.impSmulGt _ _ _ sizes]
    refine W.distLeE Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.distLeMul_41 (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) hσ hz h (h.smul g) hr
      fun α => realZMODCondition_5 (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B filterInProof) := ⟨fun g => isometry_smul (W.B filterInProof) (g : ProjectiveVarietiesImpl)⟩
  obtain ⟨p, hfix, hp⟩ := ArithmeticProofFramework.IsCompleteCAT0.distLeR (G := G) (W.ν filterInProof y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
