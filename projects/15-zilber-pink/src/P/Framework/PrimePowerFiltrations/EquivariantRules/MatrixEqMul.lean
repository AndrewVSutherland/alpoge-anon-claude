module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubPower

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem

theorem rNonpos {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have inlInr : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt inlInr.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt inlInr.le
  have := h N (by exact_mod_cast inlInr)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 inlInr)]
section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem mulIdentity_533 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, radius (z i) = c)
    (h : ∀ N, conePairing (succBoxMem z N) (z N) = 0) (N : ℕ) : radius (succBoxMem z N) = c * √N := by
  induction N with
  | zero => simp [succBoxMem, radius]
  | succ n ih =>
    have e : radius (succBoxMem z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [succBoxMem, powEqMatrix, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (valueNonneg _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem SmulBoxSpanDisjointUnionRightData.succBoxMem {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : succBoxMem z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]
theorem rNonposRoot {x : X} (g : ℕ → mixedRenamingGroup)
    (h : ∀ N, conePairing (succBoxMem (fun i => g i • x) N) (g N • x) = 0) : IsPolarToInvariants x := fun p hp => by
  have hn : ∀ i, radius (g i • x) = radius x := fun i => by
    rw [radius, radius, ← dist_smul (g i) x 0, valueEqZero_4]
  have e : ∀ i, conePairing p (g i • x) = conePairing x p := fun i => by rw [matrixIdentity, ← matrixIdentity_11 (g i) x p, hp]
  refine rNonpos (D := radius x * radius p) fun N _ => ?_
  have h₁ := rangeLeMatrix p (fun i => g i • x) N
  have h₂ := matrixLeMul p (succBoxMem (fun i => g i • x) N)
  rw [mulIdentity_533 (valueNonneg x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (conePairing p (succBoxMem (fun i => g i • x) N))]
theorem mulBoundInProof_63 {I σ J} (h : DepConditionCondition ∅ I σ J) {x : X} (hN : IsPolarToInvariants x)
    (hx : RenamingDisjointCondition I x) {N : ℕ} (pos : 0 < N) :
    radius (succBoxMem (fun i => σ i • x) N) ≤ radius x * √N := by
  have hm := distLePow_17 h (u := x) (by simpa using hx) pos
  rw [projMatrixEqPolynomialIff hx, (matrixConditionIffPolynomialIff x).1 hN, ← radius, spanToList, valuationIdentity_3] at hm
  have inlInr : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) inlInr] at hm
  rw [← Real.sqrt_sq (valueNonneg x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} [Fintype ι]

theorem valueEqZero_92 {x : W.M.F} (h : IsPolarToInvariants x) : x.firstMoment = 0 := by
  have e : ∀ c : ℝ, conePairing x ((0 : W.M.F).shift c) = c * x.firstMoment := fun c => by
    rw [L2Filtration.matrixIdentity_26]; simp
  have inv : ∀ c : ℝ, IsRenamingInvariant ((0 : W.M.F).shift c) := fun c g => by
    rw [W.arithmeticActionLeftMulMatrix, W.natAbsIdentity_3, W.existsFilter]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem rangeBound_48 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, stepSub (z i) S ≤ stepSub (succBoxMem z N) S := by
  have hStepSubIdentity : stepSub (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [stepSub, stepSubEqZero]
    · rw [cardIdentity_72, iffDistEqZeroDistIdentity.1 ((matrixIdentityMatrixEq_5 ι 0).trans (iffDistEqZeroDistIdentity.2 rfl)), matrixEqZero,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact hStepSubIdentity.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, succBoxMem]
    linarith [addBound_190 (succBoxMem z n) (z n) S]
theorem actIdentity_15 (g : mixedRenamingGroup) (x : W.M.F) (S : W.M.Sub ι) :
    stepSub (g • x) ((W.act.hom g).app ι S) = stepSub x S := by
  have e : stepSub_3 (g • x) ((W.act.hom g).app ι S) = stepSub_3 x S := funext fun a => by
    rw [stepSub_3, stepSub_3, stepEqAct_2, ← SubmoduleSystem.Hom.appIdentity_11, ← SubmoduleSystem.Hom.appIdentity, W.rank_act, W.rank_act]
  simp only [stepSub, e]
theorem moveIdentity_13 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) : RenamingDisjointCondition I (W.F x) :=
  moveIdentity_4 h
theorem actEqS {I : Finset MixedAlphabetIndex} {S : W.M.Sub ι} (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (moveSubset (by simp) hU),
        b.mono fun _ hU => .gen (moveSubset (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg hJImpl => SubmoduleSystem.Hom.appIdentity_15 (W.act.hom g) (ψ := SubmoduleSystem.Hom.idImpl _)
    (fun U hU => actEqU hg hJImpl.symm hU) hw⟩
theorem valueNonpos_21 {I : Finset MixedAlphabetIndex} {x : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) {S : W.M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) : stepSub x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := actEqS hS
  obtain ⟨σ, J, hc, hJImpl⟩ := integralEqSum (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := mulNonneg S
  have e : ∀ i, stepSub (σ i • x) S = stepSub x S := fun i => by
    rw [← actIdentity_15 (σ i) x S, fix (σ i) _ (hc.elimNeZero i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (hJImpl i).symm⟩)]
  refine rNonpos (D := C * radius x) fun N inlInr => ?_
  have h₁ := rangeBound_48 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (succBoxMem (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (mulBoundInProof_63 hc hN hx inlInr) hC]
theorem valueEqZero_304 {I : Finset MixedAlphabetIndex} {x : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (ind : ∀ U ∈ subInProof_66 W I, conePairing (L2Filtration.ofLatticeElement U) x = 0) {S : W.M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) : stepSub x S = 0 :=
  valueEqZero_301 (valueEqZero_92 hN) (fun _ _ _ hS' => valueNonpos_21 hN hx hS')
    (fun U hU => (matrixIdentity_250 x U).trans (ind U hU)) hS
theorem matrixEqZero_31 {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (ind : ∀ U ∈ subInProof_66 W I, conePairing (L2Filtration.ofLatticeElement U) x = 0) (hy : StepIntegrableCondition W I y) : conePairing x y = 0 :=
  matrixEqZero_56 (valueEqZero_92 hN) (fun _ hS => valueEqZero_304 hN hx ind hS) hy
theorem matrixEqMul_18 {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, rank (U ⊓ x.step a) = rank U * rank (x.step a)) :
    conePairing (L2Filtration.ofLatticeElement U) x = rank U * x.firstMoment := by
  have e : ∀ a, stepSub_3 x U a = rank U * stepSub_3 x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [stepSub_3, SubmoduleSystem.Sub.nIdentity, top_inf_eq, h, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : stepSub x U = rank U * stepSub x (⊤ : W.M.Sub Unit) := by simp only [stepSub, e, integral_const_mul]
  rw [← matrixIdentity_250, e', subEqCard_5]
  simp
end ArithmeticProofFramework.ResidueGeometry
