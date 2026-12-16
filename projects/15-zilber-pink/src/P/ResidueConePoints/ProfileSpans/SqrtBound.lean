module
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
import P.GaloisReductionEstimates.LiftingModels.Surjective
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

private theorem coneEqZero_2 (hF : IsUniformLocal F) : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
    (∀ α x, Cone (S.rangeEqTop n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.rangeEqTop n (fun ω => F ω α)) x → Cone (S.rangeEqTop n (fun ω => F ω α')) x' →
      conePairing x x' = 0 :=
  S.matrixEqZero_5 (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem coordGt (hF : IsUniformLocal F) (α : σ) : IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem distEqMatrix_2 (x y : W.M.F) : dist x y ^ 2 = conePairing x x + conePairing y y - 2 * conePairing x y := by
  simp only [conePairing, dist_self]
  ring

private def zMod_26 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def zMod_150 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem evalAddMonoidHomZModGt_3 {E E' : MixedSampleSpace → σ → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E E')) (α : σ) :
    IsUniformLocal (pairVariables (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem evalAddMonoidHomZModGt_6 (hF : IsUniformLocal F) {α γ : σ} (hαγ : α ≠ γ) :
    IsUniformLocal (pairVariables (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def zMod_9 {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem matrixEqPow (x : W.M.F) : conePairing x x = radius x ^ 2 := by
  simp only [conePairing, dist_self]
  ring

private theorem measureEqLog : (logMeasure p).real Set.univ = Real.log p := by
  have h1 : (logMeasure p).real Set.univ = ((logMeasure p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have differentiableOnEqExp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, DisjointLeftFactTheory.measureEqVolume, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal differentiableOnEqExp]

theorem spanIdentityEqv (hA : ∀ α, MeasurableCondition n (A α)) : IsCenteredEquivariant (lNeCard S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [lNeCard, spanIdentity_2]
    exact spanIdentity fun α _ => (spanRange_4 S (hA α)).eqv g _ (coordGt hE α)
  · obtain ⟨ℒ, coneInProof_45, hmem, hN, -⟩ := coneEqZero_2 S hE
    exact (hN _ (coneInProof_45.spanMembership fun α _ => hmem α _ (coneSpanRange S (hA α)))).1

theorem submoduleMatrix_15 (hA : ∀ α, MeasurableCondition n (A α)) (hF : IsUniformLocal F) : IsFixedByStabilizer F (lNeCard S n A F) := by
  obtain ⟨ℒ, coneInProof_45, hmem, hN, -⟩ := coneEqZero_2 S hF
  exact (hN _ (coneInProof_45.spanMembership fun α _ => hmem α _ (coneSpanRange S (hA α)))).2

theorem addIdentity_18 (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α)) (hF : IsUniformLocal F) :
    lNeCard S n (A + B) F = lNeCard S n A F ⊞₂ lNeCard S n B F := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := coneEqZero_2 S hF
  refine Eq.trans ?_ (coneInProof_45.spanIdentity_5 (fun α _ => hmem α _ (coneSpanRange S (hA α))) fun α _ => hmem α _ (coneSpanRange S (hB α)))
  exact spanIdentity fun α _ => addEqCastAdd S (hA α) (hB α) (coordGt hF α)

theorem coreIdentityConeEq (hA : ∀ α, MeasurableCondition n (A α)) (t : ℝ≥0) (hF : IsUniformLocal F) :
    lNeCard S n (t • A) F = t • lNeCard S n A F := by
  simp only [lNeCard, spanIdentity_3]
  exact spanIdentity fun α _ => matrixMatrixMembershipMem S (hA α) t (coordGt hF α)

theorem matrixEqSum (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α)) (hF : IsUniformLocal F) :
    conePairing (lNeCard S n A F) (lNeCard S n B F) = ∑ α, cardEqT p n (A α) (B α) := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, hYIdentity_2⟩ := coneEqZero_2 S hF
  simp only [lNeCard]
  rw [coneInProof_45.matrixIdentity_76 (fun α _ => hmem α _ (coneSpanRange S (hA α))) fun α _ => hmem α _ (coneSpanRange S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => hYIdentity_2 α β _ _ (Ne.symm hβ) (coneSpanRange S (hA α)) (coneSpanRange S (hB β)))
    (by simp)]
  exact matrixIdentity_47 S (hA α) (hB α) (coordGt hF α)

theorem distEqCone (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α)) (hF : IsUniformLocal F) :
    dist (lNeCard S n A F) (lNeCard S n B F) ^ 2 = ∑ α, finrankZMod p n (A α) (B α) := by
  rw [distEqMatrix_2, matrixEqSum S hA hA hF, matrixEqSum S hB hB hF, matrixEqSum S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := coordGt hF α
  rw [← distEqFinrankZMod S (hA α) (hB α) hα, distEqMatrix_2, matrixIdentity_47 S (hA α) (hA α) hα, matrixIdentity_47 S (hB α) (hB α) hα,
    matrixIdentity_47 S (hA α) (hB α) hα]

theorem inlIdentity_7 {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : MixedSampleSpace → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, MeasurableCondition n (A α)) (hF : IsUniformLocal F) :
    lNeCard S n A F = lNeCard S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      lNeCard S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := coneEqZero_2 S hF
  have hu : ∀ α, spanRange S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (coneSpanRange S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [lNeCard]
  rw [huniv, coneInProof_45.spanIdentity_29 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    coneInProof_45.spanIdentity_7 _ (fun i _ => hu _), coneInProof_45.spanIdentity_7 _ (fun i _ => hu _)]
  rfl

theorem updateIdentity (hA : ∀ α, MeasurableCondition n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ windowRange p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : IsUniformLocal F) :
    lNeCard S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      lNeCard S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : IsUniformLocal fun ω => zMod_9 hαγ β c (F ω) := hF.comp (uniqueApplySymmApply _)
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := coneEqZero_2 S hF
  obtain ⟨ℒ', hHmemHF, hmemImpl, -, -⟩ := coneEqZero_2 S hF'
  have hγ' : (fun ω => zMod_9 hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => zMod_9 hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show boxSum Finset.univ (fun j => spanRange S n (A j) fun ω => zMod_9 hαγ β c (F ω) j) =
    boxSum Finset.univ fun j => spanRange S n (A j) fun ω => F ω j
  rw [hHmemHF.spanIdentity_6 hαγ (fun j => hmemImpl j _ (coneSpanRange S (hA j))), coneInProof_45.spanIdentity_6 hαγ (fun j => hmem j _ (coneSpanRange S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact spanRangeIdentity_4 S (hA α) (hA γ) i h β χ (evalAddMonoidHomZModGt_6 hF hαγ)
  · exact spanIdentity fun j hj => by
      rw [show (fun ω => zMod_9 hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem towerBoundInProof_3 (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α))
    (h : ∀ α i, ∀ μ ∈ windowRange p, A α i μ ≤ B α i μ) : Le (lNeCard S n A) (lNeCard S n B) := by
  intro E E' hEE
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := coneEqZero_2 S (F := fun ω => zMod_26 (E ω, E' ω))
    (hEE.comp (uniqueApplySymmApply zMod_26))
  obtain ⟨ℒ', hHmemHF, hmemImpl, -, -⟩ := coneEqZero_2 S (F := fun ω => zMod_150 (E ω, E' ω))
    (hEE.comp (uniqueApplySymmApply zMod_150))
  refine (coneInProof_45.spanIdentity_5 (s := Finset.univ) (u := fun α => spanRange S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => spanRange S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (coneSpanRange S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (coneSpanRange S (hB α)))).symm.trans (Eq.trans ?_ (hHmemHF.spanIdentity_5
    (u := fun α => spanRange S n (A α) fun ω => E ω α) (v := fun α => spanRange S n (B α) fun ω => E' ω α)
    (fun α _ => hmemImpl (Sum.inl α) _ (coneSpanRange S (hA α))) (fun α _ => hmemImpl (Sum.inr α) _ (coneSpanRange S (hB α)))))
  exact spanIdentity fun α _ => toSubmoduleBound S (hA α) (hB α) (h α) _ _ (evalAddMonoidHomZModGt_3 hEE α)

theorem hEAddMonoidHomGt (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ ϱ) :
    Le (lNeCard S n A) fun F => ϱ • entropyFiltration W F := by
  intro E E' hEE
  have hEImpl : IsUniformLocal E' := by
    have := hEE.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have logHeightInProof_10 : entropyFiltration W E' = boxSum Finset.univ fun α => entropyFiltration W fun ω => E' ω α :=
    spanIdentity_18 (e := fun α ω => E' ω α) hEImpl Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := coneEqZero_2 S (F := fun ω => zMod_26 (E ω, E' ω))
    (hEE.comp (uniqueApplySymmApply zMod_26))
  obtain ⟨ℒ', hHmemHF, hmemImpl, -, -⟩ := coneEqZero_2 S (F := fun ω => zMod_150 (E ω, E' ω))
    (hEE.comp (uniqueApplySymmApply zMod_150))
  show lNeCard S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • entropyFiltration W E' = lNeCard S n A E ⊞₂ ϱ • entropyFiltration W E'
  rw [logHeightInProof_10, spanIdentity_3]
  refine (coneInProof_45.spanIdentity_5 (s := Finset.univ) (u := fun α => spanRange S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • entropyFiltration W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (coneSpanRange S (hA α)))
    (fun α _ => coneInProof_45.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (hHmemHF.spanIdentity_5 (u := fun α => spanRange S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • entropyFiltration W fun ω => E' ω α) (fun α _ => hmemImpl (Sum.inl α) _ (coneSpanRange S (hA α)))
    (fun α _ => hHmemHF.smul ϱ _ (hmemImpl (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact spanIdentity fun α _ => spanRangeGt S (hA α) (h α) _ _ (evalAddMonoidHomZModGt_3 hEE α)

theorem distLeMul_19 (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : MixedSampleSpace → σ → ZMod (p ^ n)} (h₁ : IsUniformLocal F₁) (h₂ : IsUniformLocal F₂) :
    dist (lNeCard S n A F₁) (lNeCard S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using distLeAdd (spanIdentityEqv S hA).eqv (valuationIffComap.1 (hEAddMonoidHomGt S hA h)) h₁ h₂

theorem sqrtBound_2 (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ ϱ) (hF : IsUniformLocal F) :
    radius (lNeCard S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := measureEqLog (p := p)
  have differentiableOnEqExp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (ZeroFreeHalfPlane.aevalEqRange p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, hμ]
  have hg : ∀ α, cardEqT p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (A α i)) (ZeroFreeHalfPlane.aevalEqRange p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂logMeasure p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (ZeroFreeHalfPlane.aevalEqRange p (A α i) μ)
      dsimp only
      nlinarith
    calc cardEqT p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : radius (lNeCard S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← matrixEqPow, matrixEqSum S hA hA hF]
    calc ∑ α, cardEqT p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc radius (lNeCard S n A F) = √(radius (lNeCard S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end ZeroFreeHalfPlane.Cone
