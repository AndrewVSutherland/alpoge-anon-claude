module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.LevelLift

open RadialMetricAction IsCompleteCAT0

section Cone

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type}

private theorem foldrIdentity_5 [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, xIdentity]
      simp [Ne.symm hb]

theorem spanIdentity {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    boxSum s u = boxSum s v := by
  unfold boxSum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem spanIdentity_14 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    boxSum {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold boxSum
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, boxEqTop]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [boxMidIdentityEq]

theorem spanIdentity_6 (u : Fin 2 → X) : boxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact spanIdentity_14 (by decide) u

theorem spanEqZero_4 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : boxSum s u = 0 := by
  rw [spanIdentity (v := fun _ => 0) h, boxSum]
  induction s.toList <;> simp_all [boxEqTop]

theorem spanIdentity_9 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : boxSum s u = u a := by
  classical
  rw [boxSum, foldrIdentity_5 s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem SmulBoxMatrixInfixlData.elimBoxEq {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.elimInProof ha hb (h.box c hc d hd), ← h.elimInProof hb hc hd, boxMidIdentityEq b c,
    h.elimInProof hc hb hd, ← h.elimInProof ha hc (h.box b hb d hd)]

theorem spanIdentity_5 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) :
    boxSum s u ⊞₂ boxSum s v = boxSum s fun i => u i ⊞₂ v i := by
  classical
  have hc : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [boxSum, boxEqTop]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [spanIdentity_4 h ha hu, spanIdentity_4 h ha hvImpl,
      spanIdentity_4 h ha fun i hi => h.box _ (hu i hi) _ (hvImpl i hi),
      SmulBoxMatrixInfixlData.elimBoxEq h (hu a ha') (hc.spanInProof (hs hu)) (hvImpl a ha') (hc.spanInProof (hs hvImpl)),
      ih (hs hu) (hs hvImpl)]

theorem matrixIdentity_31 (ξ x : X) : conePairing ξ (x ⊞₂ ξ) = conePairing ξ x + radius ξ ^ 2 := by
  rw [boxMidIdentityEq, conePairing, powEqMatrix, distIdentity_4]
  ring

theorem matrixIdentity_654 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : conePairing x n = 0 ∧ conePairing x n' = 0)
    (hy : conePairing y n = 0 ∧ conePairing y n' = 0) : conePairing (x ⊞₂ y) n = 0 ∧ conePairing (x ⊞₂ y) n' = 0 := by
  have e1 := matrixBound n x y; have e2 := matrixBound n' x y; have e3Impl := matrixBound (x ⊞₂ y) n n'
  rw [h, matrixEqZero] at e3Impl
  simp only [matrixIdentity n, matrixIdentity n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem grpOverLeAdd (u : ℕ → X) (N : ℕ) : (N + 1) * radius (grpOver u N) ≤ radius (succBoxMem u (N + 1)) := by
  have self := (sumEqPow _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * conePairing (u i) (grpOver u N) = radius (grpOver u N) ^ 2 at self
  have up := (rangeLeMatrix (grpOver u N) u (N + 1)).trans ((le_abs_self _).trans (matrixLeMul _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [matrixIdentity (grpOver u N), self] at up
  rcases (valueNonneg (grpOver u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact valueNonneg _
  · nlinarith

theorem grpOverLeDist {ξ : X} {P N : ℕ → X} (topInProof : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, conePairing ξ (N i) = 0 ∧ conePairing ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → conePairing (N i') (N i) = 0 ∧ conePairing (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, radius (N i) ^ 2 = C) (n : ℕ) :
    radius (grpOver (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ radius ξ ^ 2 + C / (n + 1) ∧
      dist (grpOver (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, conePairing x (N i) = 0 ∧ conePairing x (P i) = 0 → RadialMetricAction.IdealIndRenameBindData (N i) (P i) x := fun hx => by
    rw [RadialMetricAction.IdealIndRenameBindData, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → conePairing (succBoxMem w m) (N i) = 0 ∧ conePairing (succBoxMem w m) (P i) = 0) ∧
      conePairing ξ (succBoxMem w m) = m * radius ξ ^ 2 ∧ radius (succBoxMem w m) ^ 2 = m ^ 2 * radius ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [succBoxMem]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := matrixIdentity_654 (topInProof m) (o m le_rfl) (hξ m)
      have e : succBoxMem w (m + 1) = succBoxMem w m ⊞₂ ξ ⊞₂ N m := by
        rw [succBoxMem, hw, RadialMetricAction.IdealIndRenameBindData.elimInProof (topInProof m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact matrixIdentity_654 (topInProof i) (matrixIdentity_654 (topInProof i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, RadialMetricAction.IdealIndRenameBindData.matrixBound (topInProof m) (par q) (par (hξ m)), matrixIdentity_31, (hξ m).1, powEqMatrix,
        powEqMatrix, q.1, hC, matrixIdentity _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : radius (grpOver w n) ^ 2 ≤ radius ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (valueNonneg _)) (grpOverLeAdd w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (grpOverMembership w n).1 ξ
  have powNeZero : ∀ i, conePairing (w i) ξ = radius ξ ^ 2 := fun i => by
    show conePairing (ξ ⊞₂ N i) ξ = _
    rw [matrixIdentity, boxMidIdentityEq, matrixIdentity_31, (hξ i).1, zero_add]
  simp only [powNeZero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [integrableOnEqIoi]; linarith⟩

theorem unfoldFderivEqEq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : grpOver u N = grpOver v N := by
  have := (grpOverMembership u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K}

theorem evalIffSmul_2 {a a' x : M.F} (h : L2Filtration.IsOpposite a a') (hx : L2Filtration.PairingsCancelOnSteps a a' x) :
    RadialMetricAction.IdealIndRenameBindData a a' x :=
  h.iffStepAddComm.1 hx

theorem evalIffSmul_4 {a a' : M.F} (h : L2Filtration.IsOpposite a a') : L2Filtration.IsOpposite a' a :=
  h.symm

theorem evalIffSmul {a a' : M.F} (h : L2Filtration.IsOpposite a a') : SmulBoxSpanDisjointUnionRightData {x | L2Filtration.PairingsCancelOnSteps a a' x} :=
  ⟨by simpa using h.smulStep h.constSmul 0, fun c x hx => h.smulStep hx c,
    fun x hx y hy => h.stepInProof hx hy⟩

theorem leAntisymmTransEq (Ξ x : M.F) : IsAsymptotic Ξ x x :=
  leAntisymmTransEq_2 (t := 0) rfl

theorem leAntisymmTransEq_3 {Ξ x y : M.F} (h : IsAsymptotic Ξ x y) : IsAsymptotic Ξ y x :=
  (distMeasureIdentity_2 Ξ y x).trans h

theorem valuationStrictBound_3 {Ξ x y z : M.F} (h : IsAsymptotic Ξ x y) (h' : IsAsymptotic Ξ y z) : IsAsymptotic Ξ x z := by
  have := distMeasureBound Ξ x y z
  rw [show asymptoticDist Ξ x y = 0 from h, show asymptoticDist Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (distMeasureNonneg Ξ x z)

theorem subfieldGe {Ξ x y : M.F} (h : IsAsymptotic Ξ x y) (c : ℝ≥0) : IsAsymptotic Ξ (c • x) (c • y) := by
  show asymptoticDist Ξ (c • x) (c • y) = 0
  rw [distMeasureIdentity, show asymptoticDist Ξ x y = 0 from h, mul_zero]

theorem distMeasureBound_2 {Ξ x y : M.F} {hyInProof_2 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • hyInProof_2) (y' ⊞₂ t • hyInProof_2)) :
    asymptoticDist Ξ x y ≤ asymptoticDist hyInProof_2 x' y' := by
  unfold asymptoticDist
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem subringIff {I : Finset MixedAlphabetIndex} {y : W.M.F} : (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y ↔ RenamingDisjointCondition I y := by
  simp [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.cardLeMul]

theorem iffInvOneOneSmul {I : Finset MixedAlphabetIndex} {y : W.M.F} : (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial W y ↔ StepIntegrableCondition W I y := by
  simp [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul]

theorem oneSmulDisjointEq (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).existsCharZeroIsAlgClosed W = negCoordinateFiltration W I := by
  simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul]

theorem arithmeticCondition_8 (g : mixedRenamingGroup) {I J : Finset MixedAlphabetIndex} (h : Disjoint I J) :
    (FamElimInrDepNilData.mk g (I ∪ J)).ArithmeticCondition ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem yIdentity_8 {X : Type} [MulAction mixedRenamingGroup X] {B : FamElimInrDepNilData} {y : X} (hy : B.subringInProof_3 y) {γ : mixedRenamingGroup}
    (h₁ : ∀ ω, B.existsArithmeticAbelianHeights (γ.1 ω) ω) (h₂ : ∀ a b, B.evalEqFderiv a b → B.evalEqFderiv (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, hJImpl⟩ := (B.g⁻¹ * γ * B.g).2
  have supportEqAlgebraMap : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (hJImpl.1 ω) ⟨n.1, fun hJImpl => n.2 (Finset.mem_sdiff.2 ⟨hJImpl, hn⟩)⟩
    · obtain ⟨realInProof_56, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : MixedSampleSpace := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
      have e₂ := congrFun (hJImpl.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, realInProof_56⟩
      exact e₁.trans e₂
  have := hy _ _ supportEqAlgebraMap Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]

theorem topInProof_4 {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subringInProof_3 y) : RadialMetricAction.IdealIndRenameBindData (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  (FamElimInrDepNilData.topInProof B).iffStepAddComm.1 (FamElimInrDepNilData.topInProof_3 h)

omit [W.IsDense] in
theorem topEqZero (B : FamElimInrDepNilData) : B.existsCharZeroIsAlgClosed W ⊞₂ B.top W = 0 :=
  (boxMidIdentityEq _ _).trans (FamElimInrDepNilData.topInProof B)

omit [W.IsDense] in
private theorem rangeGe (x : W.M.F) : SmulBoxSpanDisjointUnionRightData (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, RadialMetricAction.valueEqZero_3 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (addIdentity_5 a b x).symm⟩

theorem matrixIdentity_27 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hu : IsFixedByStabilizer Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  obtain ⟨B, hB, hB'⟩ := h.rangeIdentity
  have := (distIdentity_39 (rangeGe x) (FamElimInrDepNilData.isClosedInProof_4 B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [matrixIdentity_4, matrixEqZero_8 hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.existsMvPolynomialAeval hB') (hu.existsMvPolynomialAeval hB')).2.1
  simpa using this

theorem distMeasureIdentity_3 {I J : Finset MixedAlphabetIndex} (hd : Disjoint J I) {Ξ finiteSet_5 x y : W.M.F} (hN : IsPolarToInvariants finiteSet_5)
    (h₂ : RenamingDisjointCondition J finiteSet_5) (powerSeriesCoeff_13 : RenamingDisjointCondition I Ξ) (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I y) :
    asymptoticDist (Ξ ⊞₂ finiteSet_5) x y = asymptoticDist Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : RenamingDisjointCondition I z) (hw : RenamingDisjointCondition I w) =>
    distIdentity_21 (B := FamElimInrDepNilData.cardLeMul J) (hN.smul t) (subringIff.2 ((isClosedInProof J).1.smul t _ h₂))
      (iffInvOneOneSmul.2 (hz.existsMvPolynomialAeval hd)) (iffInvOneOneSmul.2 (hw.existsMvPolynomialAeval hd))
  have hI : ∀ (t : ℝ≥0) {z}, RenamingDisjointCondition I z → RenamingDisjointCondition I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (isClosedInProof I).1.box _ hz _ ((isClosedInProof I).1.smul t _ powerSeriesCoeff_13)
  have key : ∀ (t : ℝ≥0) z, RenamingDisjointCondition I z → z ⊞₂ t • (Ξ ⊞₂ finiteSet_5) = t • finiteSet_5 ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [boxIdentity, boxMidIdentityEq z, boxMidIdentityEq (t • Ξ), ← (c t ((isClosedInProof I).1.smul t _ powerSeriesCoeff_13) hz).2,
        boxMidIdentityEq z]
  unfold asymptoticDist
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end ArithmeticProofFramework.ResidueGeometry.LevelLift
