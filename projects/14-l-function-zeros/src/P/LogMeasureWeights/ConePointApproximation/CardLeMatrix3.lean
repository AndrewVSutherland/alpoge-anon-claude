module

public import P.LogMeasureWeights.ConePointApproximation.ArtinLSeriesCondition
public import P.LogMeasureWeights.ConePointApproximation.SubfieldSubmonoidEnd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.BoxTileEstimates.InftyHsuppTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.BoxTileEstimates

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

private theorem submoduleMatrixFoldr {Γ ι : Type} {T : MixedSampleSpace → Γ} (f : ι → W.M.F) (hf : ∀ j, IsFixedByStabilizer T (f j)) :
    ∀ l : List ι, IsFixedByStabilizer T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (submoduleMatrixIsClosed T).1.zero
  | a :: l => (submoduleMatrixIsClosed T).1.box _ (hf a) _ (submoduleMatrixFoldr f hf l)

private theorem submonoidEndBound_12 {Γ ι : Type} {T : MixedSampleSpace → Γ} (hT : Loc T) (η : MonotoneCharZeroCondition p W.M)
    (hMatrixNonneg_4 : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η) (s : OnePoint (PrimeFieldClosure p)) (f : ι → W.M.F)
    (hf : ∀ j, IsFixedByStabilizer T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → submonoidEnd.isIntegralToSubring s (f j₀) η ≤ submonoidEnd.isIntegralToSubring s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := submonoidEnd.addBound_8 η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := hMatrixNonneg_4 _ (IsFixedByStabilizer.impMono (submoduleMatrixFoldr f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := submonoidEndBound_12 hT η hMatrixNonneg_4 s f hf j₀ l hl
      rw [RadialMetricAction.boxMidIdentityEq]
      have hb := submonoidEnd.addBound_8 η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := hMatrixNonneg_4 _ (IsFixedByStabilizer.impMono (hf a) hT)
      linarith

private theorem submonoidEndBound_11 {Γ ι : Type} [Fintype ι] {T : MixedSampleSpace → Γ} (hT : Loc T) (η : MonotoneCharZeroCondition p W.M)
    (hMatrixNonneg_4 : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η) (s : OnePoint (PrimeFieldClosure p)) (f : ι → W.M.F)
    (hf : ∀ j, IsFixedByStabilizer T (f j)) (j₀ : ι) {e : W.M.F} (he : SubmoduleMatrixSubmoduleSize e) :
    submonoidEnd.isIntegralToSubring s (f j₀) η ≤ submonoidEnd.isIntegralToSubring s (boxSum Finset.univ f ⊞₂ e) η := by
  have h1 : submonoidEnd.isIntegralToSubring s (f j₀) η ≤ submonoidEnd.isIntegralToSubring s (boxSum Finset.univ f) η :=
    submonoidEndBound_12 hT η hMatrixNonneg_4 s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := submonoidEnd.addBound_8 η s (boxSum Finset.univ f) e
  have h3 := hMatrixNonneg_4 e he
  linarith

private theorem matrixBound_111 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, conePairing (z w) u ≤ conePairing (fibZMod p N z s) u := by
  have h1 := matrixBound_18 N z u
  have h2 := submonoidEnd.matrixBound_5 (submonoidEnd.coeffEqSupport _ u) (subfieldInvFun N z) (onePointEmbedding (K := PrimeFieldClosure p) p s)
  rw [submonoidEnd.zIdentity_3, subfieldSubmoduleIdentity] at h2
  rw [RadialMetricAction.matrixIdentity (fibZMod p N z s) u]
  linarith

private theorem evalAddMonoidHomZModGt {ι : Type} [Fintype ι] [DecidableEq ι] {G : MixedSampleSpace → ι → ZMod (p ^ n)} (h : IsUniformLocal G)
    (i : ι) : IsUniformLocal fun ω => G ω i :=
  h.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem evalAddMonoidHomZModGt_4 {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : MixedSampleSpace → ι → ZMod (p ^ n)}
    (h : IsUniformLocal (pairVariables G G')) (i : ι) : IsUniformLocal (pairVariables (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem zInProof_2 {Γ Δ Θ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {T : MixedSampleSpace → Θ} (h : IsDeterminedBy Z Z')
    (h' : IsDeterminedBy Z' T) : IsDeterminedBy Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem submoduleMatrix_104 {Γ : Type} {T : MixedSampleSpace → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (hT : IsDeterminedBy (pairVariables E₁ E₂) T) (v : OnePoint (ZMod p)) :
    IsFixedByStabilizer T (labSpanRange S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := zModInfty (p := p) hE v
  have h1 : IsFixedByStabilizer T (spanRange S n a (onePointZMod E₁ E₂ v)) :=
    (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.submoduleMatrixSpanRange_2 S ha (ExportDependsOnTheory.submoduleSubmoduleHA hu)).mono
      (zInProof_2 (zInProof_2 (ExportDependsOnTheory.submoduleInjective _ _) hf) hT)
  have h2 : IsFixedByStabilizer T (spanRange S n c (onePointZMod_2 E₁ E₂ v)) :=
    (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.submoduleMatrixSpanRange_2 S hc (ExportDependsOnTheory.submoduleHASubmodule hu)).mono
      (zInProof_2 (zInProof_2 (ExportDependsOnTheory.submoduleInjective_2 _ _) hf) hT)
  exact (submoduleMatrixIsClosed T).1.box _ h1 _ h2


private theorem coneIdentity_76 (a : ℕ → ℝ → ℝ≥0) (r : ℝ≥0) :
    cardEqT p n a (coneInProof_2 n fun _ => r) = r * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n a := by
  unfold cardEqT ZeroFreeHalfPlane.Cone.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [coneInProof_2, if_pos hm']
  unfold weightInner weightMass
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, hμ, mul_comm]


open Classical in
theorem cardLeMatrix_11 (hW : IooCondition) {Pl rInProof_4 : Type} [Fintype Pl] [Fintype rInProof_4]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : rInProof_4 → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, MeasurableCondition n (a π)) (hc : ∀ π, MeasurableCondition n (c π)) (hd : ∀ i, MeasurableCondition n (d i))
    (hac : ∀ π m, ∀ μ ∈ windowRange p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (ha1Impl : ∀ π m μ, a π m μ ≤ 1) (hd1Impl : ∀ i m μ, d i m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (realInProof_163 : ∀ i m μ, d i m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → MixedSampleSpace → ZMod (p ^ n)) (F : rInProof_4 → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p))) (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
      z v = boxSum Finset.univ (Sum.elim (fun π => labSpanRange S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => spanRange S n (σ • d i) (F i))) ⊞₂ e)
    (hzi : ∃ e : W.M.F, SubmoduleMatrixSubmoduleSize e ∧
      z OnePoint.infty = boxSum Finset.univ (Sum.elim (fun π => spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π))
        (fun i => spanRange S n (coneInProof_2 n fun _ => hi) (F i))) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (hhs : 8 * √(n : ℝ) * radius (fibZMod p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * (∑ π, artinLSeries_11 p n (a π) (c π) + ∑ i, cardEqT p n (d i) (d i)) +
        hi * (∑ π, eNNRealLeMetric p n (c π) + ∑ i, eNNRealLeMetric p n (d i)) - 2 * Fintype.card Pl ≤
      conePairing (fibZMod p (insert OnePoint.infty N) z s)
        (boxSum Finset.univ (Sum.elim (fun π => labSpanRange S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => spanRange S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨hSuppLogBound, hIndepIff_13, overIndep_2⟩ := (indepIff (E := fun o π => E₁ π o)
    (E' := pairVariables (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have hPolynomialIdentity_2 : IsUniformLocal fun o π => E₂ π o := ExportDependsOnTheory.submoduleSubmoduleHA hIndepIff_13
  have boundInProof_9 : IsUniformLocal fun o i => F i o := ExportDependsOnTheory.submoduleHASubmodule hIndepIff_13
  have hAB : IsUniformLocal (pairVariables (fun o π => E₁ π o) fun o π => E₂ π o) :=
    indepIff.2 ⟨hSuppLogBound, hPolynomialIdentity_2, overIndep_2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective _ _)⟩
  have U1Impl : ∀ π, IsUniformLocal (pairVariables (E₁ π) (E₂ π)) := fun π => evalAddMonoidHomZModGt_4 hAB π
  have U2Impl : ∀ i, IsUniformLocal (F i) := fun i => evalAddMonoidHomZModGt boundInProof_9 i
  have hOnePoint : ∀ π, IsDeterminedBy (pairVariables (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have hByIdentity_103 : ∀ i, IsDeterminedBy (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have algebraMapIdentity_40 : ∀ (v : OnePoint (ZMod p)) j, IsFixedByStabilizer (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => labSpanRange S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => spanRange S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact submoduleMatrix_104 S (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ (ha π)) (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ (hc π)) (U1Impl π)
        (hOnePoint π) v
    · exact (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.submoduleMatrixSpanRange_2 S (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ (hd i)) (U2Impl i)).mono (hByIdentity_103 i)
  have hSubmoduleMatrixGt_2 : ∀ j, IsFixedByStabilizer (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π))
        (fun i => spanRange S n (coneInProof_2 n fun _ => hi) (F i)) j) := by
    intro j
    rcases j with π | i
    · exact (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.submoduleMatrixSpanRange_2 S (MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n hi)
        (ExportDependsOnTheory.submoduleHASubmodule (U1Impl π))).mono (zInProof_2 (ExportDependsOnTheory.submoduleInjective_2 _ _) (hOnePoint π))
    · exact (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.submoduleMatrixSpanRange_2 S (MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n hi) (U2Impl i)).mono (hByIdentity_103 i)
  have finsuppEqAdd : ∀ π, (N.card : ℝ) * σ * artinLSeries_11 p n (a π) (c π) + hi * eNNRealLeMetric p n (c π) - 2 ≤
      conePairing (fibZMod p (insert OnePoint.infty N) z s) (labSpanRange S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine ArtinLSeries.InftyHsuppTheory.subfieldSubmonoidEnd S hW (ha π) (hc π) (hac π) (ha1Impl π) hlo hlh hhi (hsupp π) (U1Impl π) N
      hOnePointNotMemN hσ hp z ?_ ?_ s hhs
    · intro v hvImpl η' hplImpl
      obtain ⟨e, he, hSubringMemDep⟩ := hz v hvImpl
      rw [hSubringMemDep]
      exact submonoidEndBound_11 hT η' hplImpl _ _ (algebraMapIdentity_40 v) (Sum.inl π) he
    · intro η' hplImpl
      obtain ⟨e, he, hSubringMemDep⟩ := hzi
      rw [hSubringMemDep]
      have hl : labSpanRange S n (coneInProof_2 n fun _ => hi) 0 (E₁ π) (E₂ π) OnePoint.infty =
          spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π) := by
        show spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π) ⊞₂ spanRange S n 0 (E₁ π) = _
        rw [valueEqZero_37 S (ExportDependsOnTheory.submoduleSubmoduleHA (U1Impl π)), RadialMetricAction.boxEqTop]
      rw [hl]
      exact submonoidEndBound_11 hT η' hplImpl _ _ hSubmoduleMatrixGt_2 (Sum.inl π) he
  have idle : ∀ i, (N.card : ℝ) * σ * cardEqT p n (d i) (d i) + hi * eNNRealLeMetric p n (d i) ≤
      conePairing (fibZMod p (insert OnePoint.infty N) z s) (spanRange S n (d i) (F i)) := by
    intro i
    have hu : SubmoduleMatrixSubmoduleSize (spanRange S n (d i) (F i)) :=
      IsFixedByStabilizer.impMono (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.submoduleMatrixSpanRange_2 S (hd i) (U2Impl i)) (U2Impl i).1
    have hsum := matrixBound_111 (insert OnePoint.infty N) z (spanRange S n (d i) (F i)) s
    rw [Finset.sum_insert hOnePointNotMemN] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}, MeasurableCondition n a' → IsUniformLocal E →
        0 ≤ conePairing (spanRange S n (d i) (F i)) (spanRange S n a' E) := fun ha' hEImpl => by
      rw [RadialMetricAction.matrixIdentity]
      exact valuePos_11 S ha' hEImpl hu
    have hLogBound_36 : ∀ v π, 0 ≤ conePairing (spanRange S n (d i) (F i)) (labSpanRange S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v) := by
      intro v π
      obtain ⟨hAlgebraMapBound_8, -, -⟩ := zModInfty (p := p) (U1Impl π) v
      have h1 := RadialMetricAction.matrixBound (spanRange S n (d i) (F i)) (spanRange S n (σ • a π) (onePointZMod (E₁ π) (E₂ π) v))
        (spanRange S n (σ • c π) (onePointZMod_2 (E₁ π) (E₂ π) v))
      have h2 := hpos (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ (ha π)) (ExportDependsOnTheory.submoduleSubmoduleHA hAlgebraMapBound_8)
      have h3 := hpos (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ (hc π)) (ExportDependsOnTheory.submoduleHASubmodule hAlgebraMapBound_8)
      exact le_trans (by linarith) h1
    have elimNode : ∀ w ∈ N, (σ : ℝ) * cardEqT p n (d i) (d i) ≤ conePairing (z w) (spanRange S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, hSubringMemDep⟩ := hz w hw
      rw [hSubringMemDep, RadialMetricAction.matrixIdentity]
      have h1 := RadialMetricAction.matrixBound (spanRange S n (d i) (F i)) (boxSum Finset.univ
        (Sum.elim (fun π => labSpanRange S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => spanRange S n (σ • d i) (F i)))) e
      have h2 := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (spanRange S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => labSpanRange S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => spanRange S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ conePairing (spanRange S n (d i) (F i)) e := valuePos_11 S (hd i) (U2Impl i) he
      have h4 : 0 ≤ ∑ π, conePairing (spanRange S n (d i) (F i)) (labSpanRange S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ => hLogBound_36 w π
      have h5 : conePairing (spanRange S n (d i) (F i)) (spanRange S n (σ • d i) (F i)) ≤
          ∑ i', conePairing (spanRange S n (d i) (F i)) (spanRange S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => conePairing (spanRange S n (d i) (F i)) (spanRange S n (σ • d i') (F i')))
          (fun i' _ => hpos (ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory.measurableCondition_7 σ (hd i')) (U2Impl i')) (Finset.mem_univ i)
      have h6Impl : conePairing (spanRange S n (d i) (F i)) (spanRange S n (σ • d i) (F i)) = σ * cardEqT p n (d i) (d i) := by
        rw [matrixMatrixMembershipMem S (hd i) σ (U2Impl i), RadialMetricAction.matrixIdentity_2, matrixIdentity_47 S (hd i) (hd i) (U2Impl i)]
      linarith
    have hinf : (hi : ℝ) * eNNRealLeMetric p n (d i) ≤ conePairing (z OnePoint.infty) (spanRange S n (d i) (F i)) := by
      obtain ⟨e, he, hSubringMemDep⟩ := hzi
      rw [hSubringMemDep, RadialMetricAction.matrixIdentity]
      have h1 := RadialMetricAction.matrixBound (spanRange S n (d i) (F i)) (boxSum Finset.univ
        (Sum.elim (fun π => spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π))
          (fun i => spanRange S n (coneInProof_2 n fun _ => hi) (F i)))) e
      have h2 := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (spanRange S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π))
          (fun i => spanRange S n (coneInProof_2 n fun _ => hi) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ conePairing (spanRange S n (d i) (F i)) e := valuePos_11 S (hd i) (U2Impl i) he
      have h4 : 0 ≤ ∑ π, conePairing (spanRange S n (d i) (F i)) (spanRange S n (coneInProof_2 n fun _ => hi) (E₂ π)) :=
        Finset.sum_nonneg fun π _ =>
          hpos (MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n hi) (ExportDependsOnTheory.submoduleHASubmodule (U1Impl π))
      have h5 : conePairing (spanRange S n (d i) (F i)) (spanRange S n (coneInProof_2 n fun _ => hi) (F i)) ≤
          ∑ i', conePairing (spanRange S n (d i) (F i)) (spanRange S n (coneInProof_2 n fun _ => hi) (F i')) :=
        Finset.single_le_sum (f := fun i' => conePairing (spanRange S n (d i) (F i)) (spanRange S n (coneInProof_2 n fun _ => hi) (F i')))
          (fun i' _ => hpos (MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n hi) (U2Impl i')) (Finset.mem_univ i)
      have h6Impl : conePairing (spanRange S n (d i) (F i)) (spanRange S n (coneInProof_2 n fun _ => hi) (F i)) = hi * eNNRealLeMetric p n (d i) := by
        rw [matrixIdentity_47 S (hd i) (MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory.measurableConditionGt_2 n hi) (U2Impl i), coneIdentity_76]
      linarith
    have hN := Finset.sum_le_sum elimNode
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have hmainImpl := ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (fibZMod p (insert OnePoint.infty N) z s) Finset.univ
    (Sum.elim (fun π => labSpanRange S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => spanRange S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at hmainImpl
  simp only [Sum.elim_inl, Sum.elim_inr] at hmainImpl
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => finsuppEqAdd π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith


end ArtinLSeries.BoxTileEstimates.InftyHsuppTheory
