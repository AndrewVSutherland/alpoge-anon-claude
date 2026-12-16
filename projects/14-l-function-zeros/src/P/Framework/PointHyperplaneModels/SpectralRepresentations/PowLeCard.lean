module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ConCardSdiffOfSubset
import P.Framework.PointHyperplaneModels.ModelConstruction.Approx
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms

theorem powEqMatrix_7 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (a b : ℝ≥0) : radius (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      radius x ^ 2 + 2 * (a - b) * conePairing x n + (a - b) ^ 2 * radius n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := matrixIdentity_21 h
  have hn' : IdealIndRenameBindData n n' n' := (matrixIdentitySmul (by rw [boxMidIdentityEq]; exact h)).symm
  have e := IdealIndRenameBindData.matrixBound (valueEqZero_12 h a) (hx.stepCondition a) (hn'.stepCondition a)
  have hxn : conePairing x n' = -conePairing x n := by unfold IdealIndRenameBindData at hx; linarith
  rw [matrixIdentity_2, matrixIdentity n' n, h2, matrixIdentity n' x, hxn] at e
  rw [powEqMatrix, powEqMatrix, valuationIdentity_3, valuationIdentity_3, matrixIdentity_2, matrixIdentity_2, matrixIdentity _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → OneCoordFiltration M} {n n' : OneCoordFiltration M}

omit [Infinite K] in
theorem iffStepAddComm (h : L2Filtration.IsOpposite n n') {x : OneCoordFiltration M} : L2Filtration.PairingsCancelOnSteps n n' x ↔ IdealIndRenameBindData n n' x :=
  h.iffStepAddComm
omit [Infinite K] in
theorem evalIffSmul_4 (h : L2Filtration.IsOpposite n n') : L2Filtration.IsOpposite n' n := h.symm

theorem matrixIdentity_468 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (s) :
    conePairing (frobeniusLimit p N z s) n = ∑ v ∈ N, conePairing (z v) n := by
  have hp := h.iffStepAddComm.1 (onePointLab p N z s h hk)
  have h3 : ∑ v ∈ N, conePairing (z v) n + ∑ v ∈ N, conePairing (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v hvImpl => h.iffStepAddComm.1 (hk v hvImpl)
  unfold IdealIndRenameBindData at hp; linarith [matrixBound_6 p N z s n, matrixBound_6 p N z s n']

theorem powEqMatrix_6 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    radius (frobeniusLimit p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = radius (frobeniusLimit p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, conePairing (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * radius n ^ 2 := by
  have hk' : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n' n (z v ⊞₂ a v • n) := fun v hvImpl =>
    (h.stepInProof (hk v hvImpl) (h.smulStep h.constSmul (a v))).symm
  rw [sumIdentity_6 p N _ s h.symm hk' b, sumIdentity_6 p N z s h hk a,
    powEqMatrix_7 h (h.iffStepAddComm.1 (onePointLab p N z s h hk)), matrixIdentity_468 h hk]

section cardEraseOfMem
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sumEqOne_6 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem onePointEqSum (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v hvImpl =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase hvImpl]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem eraseBound_2 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    radius (frobeniusLimit p N z s) ≤ ∑ v ∈ N.erase a, radius (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v hvImpl =>
    (h.stepInProof (hk v hvImpl) (h.smulStep h.constSmul _)).symm
  have e := sumIdentity_6 p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [onePointEqSum ha c] using hc)
  rw [sumIdentity_6 p N z s h hk, sumEqOne_6 ha, hw, one_smul, one_smul,
    h.xIdentity_4 (onePointLab p N z s h hk)] at e
  rw [← e]; refine (sumBound_5 p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', boxEqTop, one_smul, h0, valueEqZero_8, zero_add]
  exact Finset.sum_congr rfl fun v hvImpl => by simp [Finset.ne_of_mem_erase hvImpl, boxEqTop]

theorem powBoundInProof_325 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, radius (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → conePairing (z v) (z v') = t) (s) :
    radius (frobeniusLimit p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M (z a)
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have hcqImpl : (q : ℝ) * c = 1 := by simp [c, hq0Impl.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, radius (d.mapFiltration (z v) ⊞₂ c • d.mapFiltration (z a)) ^ 2 = X := fun v hvImpl => by
    obtain ⟨hva, hvImpl⟩ := Finset.mem_erase.1 hvImpl
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, d.matrixIdentityEq_3, d.matrixIdentityEq_3, g.lowIdentity, mul_pow, hm a ha,
      hm v hvImpl, ht v hvImpl a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (smulContLe p N z s d s).trans (eraseBound_2 (z := fun v => d.mapFiltration (z v)) g.topInProof
    (fun v _ => g.comapBound _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using hcqImpl) s)
  rw [Finset.sum_congr rfl fun v hvImpl =>
    show radius _ = √X by rw [← hsq v hvImpl, Real.sqrt_sq (valueNonneg _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc radius (frobeniusLimit p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (valueNonneg _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * hcqImpl

theorem powEqCard_6 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v))
    (h0 : ∀ v ∈ N, conePairing (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    radius (frobeniusLimit p N y s) ^ 2 = radius (frobeniusLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * radius n ^ 2 := by
  have e := powEqMatrix_6 (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [sumEqOne_6 ha, onePointEqSum ha, Finset.sum_eq_zero h0] at e
  rw [rangeConditionOnePointEq p N y _ s fun v hvImpl => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, boxEqTop]
  · simp [hy v hvImpl hva, hva, boxEqTop]

end cardEraseOfMem
omit [Infinite K] in
theorem existsSub_11 (hM : M.mass = 1) {b b' : OneCoordFiltration M} (h : L2Filtration.IsOpposite b b') :
    ∃ (M' : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
      (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
      (c : FiniteMassSubmoduleSystem.LaxHom M M'), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c b (FiniteMassSubmoduleSystem.mapFiltration φ hφ b') ∧
        ∀ x, L2Filtration.PairingsCancelOnSteps b b' x → c.mapFiltration x = FiniteMassSubmoduleSystem.mapFiltration φ hφ x := by
  let a : Action Unit M :=
    { hom := fun _ => SubmoduleSystem.Hom.idImpl _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      rank_hom_app := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := existsExtSrc (⟨M, a, hM⟩ : FamIsClosedIInterData K Unit).dataAt b b' h
    (fun _ => Action.xIdentity_9 _) fun _ => Action.xIdentity_9 _
  exact ⟨_, E.i.hom, E.i.logLeNatAbs Unit, c.toLaxHom, hg, hk⟩

theorem powLeCard_4 (hM : M.mass = 1) {m : ℝ} (hy : OnePointTopNormConData N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, conePairing (z v) (y v') = 0) (s) :
    radius (frobeniusLimit p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      radius (frobeniusLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := existsSub_11 hM (hy.topInProof a ha b hb hab)
  have hparImpl : ∀ x, conePairing (c.mapFiltration x) (c.mapFiltration (y a)) + conePairing (c.mapFiltration x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ (y b)) = 0 := fun x =>
    hg.topInProof.iffStepAddComm.1 (hg.comapBound x)
  have hz0Impl : ∀ v ∈ N, conePairing (c.mapFiltration (z v)) (c.mapFiltration (y a)) = 0 := fun v hvImpl => by
    rw [hg.lowIdentity, h0 v hvImpl a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.mapFiltration (y v) = FiniteMassSubmoduleSystem.mapFiltration φ hφ (y b) := fun v hvImpl hva => by
    have e1 := hg.lowIdentity (y v)
    rw [matrixIdentity (y v), (matrixIdentity_21 (hy.topInProof a ha v hvImpl (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := hparImpl (y v)
    have e3Impl : radius (FiniteMassSubmoduleSystem.mapFiltration φ hφ (y b)) = m := by rw [(matrixIdentity_21 hg.topInProof).1, c.matrixIdentityEq_3, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [integrableOnEqIoi, c.matrixIdentityEq_3, hy.norm v hvImpl, e3Impl]; linarith
  have e := powEqCard_6 (p := p) (z := fun v => c.mapFiltration (z v))
    (y := fun v => c.mapFiltration (z v ⊞₂ y v)) hg.topInProof (fun v _ => hg.comapBound _) hz0Impl ha
    (c.continuousContinuousEq (hg.lowIdentity (z a))) (fun v hvImpl hva => by
      rw [c.continuousContinuousEq, hyv v hvImpl hva]; rw [hyv v hvImpl hva, h0 v hvImpl v hvImpl]
      linarith [hparImpl (z v), hz0Impl v hvImpl]) s
  rw [rangeConditionOnePointEq p N _ (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) s fun v hvImpl => hc _
      ((hy.topInProof a ha b hb hab).iffStepAddComm.2 (by simp [IdealIndRenameBindData, h0 v hvImpl a ha, h0 v hvImpl b hb])),
    appRangeCondition, coneIdentity_4, c.matrixIdentityEq_3, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (valueNonneg _) (smulContLe p N _ s c s) 2).trans e.le

end ArithmeticProofFramework.ResidueGeometry
