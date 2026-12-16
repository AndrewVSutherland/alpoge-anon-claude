module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevLeBound
public import P.WittLinearExtension.ProjectiveLineCones.FilterRange
public import P.WittLinearExtension.ProjectiveLineCones.ConeBound
public import P.WittLinearExtension.ProjectiveLineCones.LogHeightBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones ArtinLSeries.MeasurablePiIffSumRangeOneTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}

private theorem coneIdentity_74 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 X) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 Y) i = ZeroFreeHalfPlane.Cone.coneInProof_2 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2]
  split_ifs <;> simp

private theorem coneInProof_26 {X Y : ℝ → ℝ≥0} (hX : MeasurableCondition_4 X) (hY : MeasurableCondition_4 Y) :
    MeasurableConditionCondition 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 X) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 Y)) := by
  intro i
  rw [coneIdentity_74]
  obtain ⟨hXm, TrdegSubmoduleCondition, hBX⟩ := hX
  obtain ⟨hSubgroupZModEqSubmodule, matrixInProof_129, matrixInProof_88⟩ := hY
  refine ZeroFreeHalfPlane.Cone.measurableConditionGt ((hXm.const_smul _).add hSubgroupZModEqSubmodule) ⟨(r - (i : ℕ)) • TrdegSubmoduleCondition + matrixInProof_129, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (matrixInProof_88 μ)

private theorem coneNonneg (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ ZeroFreeHalfPlane.Cone.finrankZMod p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem gamEqCone {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : FinSignTypeAttributeData r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = ZeroFreeHalfPlane.Cone.coneInProof_2 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, gam_2 (filterRange a (μ k)) (U k) i =
      ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • gam (U k)) := by
  funext m x
  simp only [Finset.sum_apply, gam_2, filterRange, ha, ZeroFreeHalfPlane.Cone.coneInProof_2]
  split_ifs <;> simp [Finset.sum_apply]

private theorem toNNRealIdentity_28 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • gam (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • gam (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • gam (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem valuationEqOne_21 (hW : ZeroFreeHalfPlane.IooCondition) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, MeasurableCondition_4 (ω v)) (hc : ∀ v, MeasurableCondition_4 (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p ∧ ∃ lam : ℝ≥0, SubringLamCondition p (gam (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) i)
        (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k))) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k))) i) ≤ δ) ∧
      (∀ v, ZeroFreeHalfPlane.Cone.finrankZMod p 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k))) ≤ δ) ∧
      (∀ v, ZeroFreeHalfPlane.Cone.finrankZMod p 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → FinSignTypeAttributeData r := fun j =>
    if j.1 = 0 then artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω j.2)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c j.2))
    else if j.1 = 1 then fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω j.2) else fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c j.2)
  have hA0Impl : ∀ v, A (0, v) = artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, MeasurableCondition_4 X → ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 X) := fun hX =>
    ZeroFreeHalfPlane.Cone.measurableConditionGt hX.1 hX.2 le_rfl
  have hA : ∀ j, MeasurableConditionCondition 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [hA0Impl]; exact coneInProof_26 (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := tendstoIdentity (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, gam_2 (filterRange (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v))) (μ k)) (U k) i =
        artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • gam (U k)))
          (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • gam (U k))) i := fun i => by
      rw [gamEqCone U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => coneIdentity_74 _ _ i),
        coneIdentity_74, toNNRealIdentity_28]
    rw [hA0Impl] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, gam_2 (filterRange (fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (μ k)) (U k) i =
        ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • gam (U k)) := fun i =>
      gamEqCone U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := coneNonneg (p := p) 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v))
      (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • gam (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, gam_2 (filterRange (fun _ : Fin (r + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) (μ k)) (U k) i =
        ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • gam (U k)) := fun i =>
      gamEqCone U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := coneNonneg (p := p) 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v))
      (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • gam (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem gam_13 (hW : ZeroFreeHalfPlane.IooCondition) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p) (a : κ → ℝ≥0) : MeasurableCondition_4 (∑ k, a k • gam (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • gam (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, gam]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem finrankNonneg (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem subIdentity_228 (f g : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (f - g) = ZeroFreeHalfPlane.aevalEqRange p f - ZeroFreeHalfPlane.aevalEqRange p g := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem coneRevIdentity_10 {n : ℕ} {a b : FinSignTypeAttributeData r} (h : ∀ i m, ZeroFreeHalfPlane.aevalEqRange p (a i m) = ZeroFreeHalfPlane.aevalEqRange p (b i m))
    (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v : SpecAlgebraicClosureCarrier) : coneRev S n a Z v = coneRev S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, ZeroFreeHalfPlane.aevalEqRange p (c m) = ZeroFreeHalfPlane.aevalEqRange p (d m)) → ∀ E : MixedSampleSpace → ZMod (p ^ n),
      ZeroFreeHalfPlane.spanRange S n c E = ZeroFreeHalfPlane.spanRange S n d E := by
    intro c d hcd E
    have e : ∀ m, ZeroFreeHalfPlane.aevalEqRange p (c m - c (m + 1)) = ZeroFreeHalfPlane.aevalEqRange p (d m - d (m + 1)) := fun m => by
      rw [subIdentity_228, subIdentity_228, hcd, hcd]
    simp only [ZeroFreeHalfPlane.spanRange, e]
  have hm : ∀ (c d : FinSignTypeAttributeData r), (∀ i m, ZeroFreeHalfPlane.aevalEqRange p (c i m) = ZeroFreeHalfPlane.aevalEqRange p (d i m)) →
      ∀ E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), ZeroFreeHalfPlane.Cone.lNeCard S n c E = ZeroFreeHalfPlane.Cone.lNeCard S n d E := by
    intro c d hcd E
    simp only [ZeroFreeHalfPlane.Cone.lNeCard]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem coneIdentity_77 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 X) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 Y) i m) =
      ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ZeroFreeHalfPlane.aevalEqRange p X)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ZeroFreeHalfPlane.aevalEqRange p Y)) i m) := by
  funext μ
  simp only [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2, ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem indicatorMeasurableSetIoo_3 (hW : ZeroFreeHalfPlane.IooCondition) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) :
    MeasurableCondition_4 (ZeroFreeHalfPlane.aevalEqRange p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem boundIdentity_5 (hW : ZeroFreeHalfPlane.IooCondition) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 =
      bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ZeroFreeHalfPlane.aevalEqRange p (ω v)))
        (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ZeroFreeHalfPlane.aevalEqRange p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [ZeroFreeHalfPlane.Cone.toNNRealInProof_5, ZeroFreeHalfPlane.Cone.coneInProof_2, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]

private theorem coneRevBound (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → FinSignTypeAttributeData r}
    (ha : ∀ v, MeasurableConditionCondition 1 (a v)) (ha' : ∀ v, MeasurableConditionCondition 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p 1 (a v i) (a' v i) ≤ δ) :
    radius (fibZMod p N (fun v => coneRev S 1 (a v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) ≤
      radius (fibZMod p N (fun v => coneRev S 1 (a' v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have hZImpl : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity
  have hd : dist (fibZMod p N (fun v => coneRev S 1 (a v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s)
      (fibZMod p N (fun v => coneRev S 1 (a' v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (DupNamespaceIsDenseTheory.distBound_81 N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (coneRev S 1 (a v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) (coneRev S 1 (a' v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (distBound _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := MeasureTheoryBigOperatorsTheory.distEqCone_3 S hZImpl (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, radius x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (fibZMod p N (fun v => coneRev S 1 (a v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s)
    (fibZMod p N (fun v => coneRev S 1 (a' v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem aLeB_36 {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem sMemEval (hW : ZeroFreeHalfPlane.IooCondition) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, MeasurableCondition_4 (ω v)) (hc : ∀ v, MeasurableCondition_4 (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    {Δ : Type} {Z' : MixedSampleSpace → Δ} (hZ' : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).LocSetoidCondition Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)))
            (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 +
        radius (fibZMod p N y s) ^ 2 := by
  set F := radius (fibZMod p N (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)))
        (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 with hG
  set Y := radius (fibZMod p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have hG0Impl : 0 ≤ G := finrankNonneg N _ _ 0
  have hY0Impl : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := valuationEqOne_21 (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, MeasurableCondition_4 (∑ k, a v k • gam (U k)) := fun v =>
      gam_13 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, MeasurableCondition_4 (∑ k, b v k • gam (U k)) := fun v =>
      gam_13 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := coneRevBound S N ι ℓ y s
      (a := fun v => artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)))
      (a' := fun v => artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k)))
        (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k))))
      (fun v => coneInProof_26 (hω v) (hc v)) (fun v => coneInProof_26 (hA' v) (hB' v)) hT
    have h2 := coneRevLeBound_2 S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := boundBound_6 (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (powBoundInProof_612 _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have hSubMemPow : 0 ≤ 1 + ε := by linarith
    have h6Impl := mul_le_mul_of_nonneg_left h2 hSubMemPow
    have h7 := mul_le_mul_of_nonneg_left h3 hSubMemPow
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have hOneDivIdentity_3 : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact aLeB_36 (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hOneDivIdentity_3) hK0)
      (mul_nonneg hOneDivIdentity_3 (sq_nonneg _))) (key ε hε)
  have evalAlgebraMapInProof_5 : 0 ≤ 3 * G + Y := by linarith
  refine aLeB_36 evalAlgebraMapInProof_5 fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hm2Impl : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have h8Impl := mul_le_mul_of_nonneg_right hm2Impl evalAlgebraMapInProof_5
  have h9Impl := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le hG0Impl)
  linarith

theorem coneRevLeBound (hW : ZeroFreeHalfPlane.IooCondition) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, IsBoundedWeight p (ω v)) (hc : ∀ v, IsBoundedWeight p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    {Δ : Type} {Z' : MixedSampleSpace → Δ} (hZ' : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).LocSetoidCondition Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)))
            (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)) 0 +
        radius (fibZMod p N y s) ^ 2 := by
  have hL : (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ω v)) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (c v)))
        (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) = (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ZeroFreeHalfPlane.aevalEqRange p (ω v)))
        (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (ZeroFreeHalfPlane.aevalEqRange p (c v)))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [coneRevIdentity_10 S (coneIdentity_77 (ω v) (c v))]
  rw [hL, boundIdentity_5 hW N ω c]
  exact sMemEval S hW N _ _ (fun v => indicatorMeasurableSetIoo_3 hW (hω v)) (fun v => indicatorMeasurableSetIoo_3 hW (hc v)) ι ℓ hℓ hZ' hy s

end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
