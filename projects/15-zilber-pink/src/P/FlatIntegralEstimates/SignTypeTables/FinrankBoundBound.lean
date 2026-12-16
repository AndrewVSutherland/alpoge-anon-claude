module
public import P.FlatIntegralEstimates.SignTypeTables.TendstoFilterGt
import P.FlatIntegralEstimates.SignTypeTables.FinrankBoundEqZMod

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

variable {R : UltrafilterFilterAtTopUniformOnData} {δ : ℝ} {a b c : ℕ → ℕ} (h : notInPrime R δ a b c) {k : FrameElimCondition} (hk : k.SignTypeAtomData)
  (ha : (valuationSubringInProof.fin a).depth R < k.hZeroGe) (F : FinValuationSubringDepthAtomData R k.r₀ a b c)

private def LogMaxCondition_7 (R : UltrafilterFilterAtTopUniformOnData) (t : ℝ≥0) (u : uniformOnInProof) : Prop :=
  R.FilterExpCondition_2 u ∧ R.logHeightLeFinrank_2 (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem notMemNil {t : ℝ≥0} (ht : 0 < t) : LogMaxCondition_7 R t 0 := by
  simpa [LogMaxCondition_7] using tendstoFilterGt R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem notMemNil_2 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (valuationSubringInProof.fin u).depth R < t) :
    LogMaxCondition_7 R t (coeffEqSupport u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.valuationSubringIdentity_7 hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem transLt_5 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    LogMaxCondition_7 R t (coeffEqSupport u) :=
  notMemNil_2 h hu ((h.valuationSubringIdentity_7 hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem valuePos_214 (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem spanLeW (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨hvImpl, hc⟩ := valuePos_214 h (F.v f) i
    rw [F.eq f i] at hvImpl hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left hvImpl
    have hu := Nat.pos_of_mul_pos_right hvImpl
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem lieIffSubmoduleLie {k : FrameElimCondition} {x : Pt uniformOnInProof} (h₀ : LogMaxCondition_7 R k.hZeroGe (x 0)) (h₁ : LogMaxCondition_7 R k.signType_3 (x 1))
    (h₂ : LogMaxCondition_7 R k.hZeroGe (x 2)) (h₃ : LogMaxCondition_7 R k.signType_3 (x 3)) (h₄ : LogMaxCondition_7 R 1 (x 4)) (h₅ : LogMaxCondition_7 R 1 (x 5))
    (h₆ : LogMaxCondition_7 R (3 / 2) (x 6)) : IntegralIdentityLogCondition R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem toSubmoduleInProof_6 : IntegralIdentityLogCondition R k.τ (z₁ a b) ∧ IntegralIdentityLogCondition R k.τ (z₂ a b) ∧ (∀ f, IntegralIdentityLogCondition R k.τ (valuationSubringValuation a b (F.u f) (F.u' f))) ∧
    ∀ v, IntegralIdentityLogCondition R k.τ (toSubmoduleInProof a b (![a, b, c] v)) := by
  have hA : LogMaxCondition_7 R k.hZeroGe (coeffEqSupport a) := notMemNil_2 h (valuePos_214 h 0) ha
  have hB : LogMaxCondition_7 R k.signType_3 (coeffEqSupport b) := transLt_5 h (valuePos_214 h 1) hk.signType_3.1
  have hb : 0 < k.signType_3 := lt_trans (by norm_num) hk.signType_3.1
  refine ⟨lieIffSubmoduleLie hA hB (notMemNil hk.hZeroGe.1) (notMemNil hb) (notMemNil one_pos) (notMemNil one_pos)
      (notMemNil (by norm_num)), lieIffSubmoduleLie hA hB hA hB (notMemNil one_pos) (notMemNil one_pos)
      (notMemNil (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := spanLeW h F f
    exact lieIffSubmoduleLie hA hB (notMemNil hk.hZeroGe.1) (notMemNil hb) (transLt_5 h hu (by norm_num))
      (transLt_5 h hu' (by norm_num)) (transLt_5 h hu (by norm_num))
  · exact lieIffSubmoduleLie hA hB hA hB (notMemNil one_pos) (notMemNil one_pos) 
      (transLt_5 h (valuePos_214 h v) (by norm_num))

private theorem forAllDataIff_3 {α : Type} {q : α → Prop} {x y : submoduleInProof_6 α} : (x ⊔ y).ForAllDataInProof q ↔ x.ForAllDataInProof q ∧ y.ForAllDataInProof q := Iff.rfl

private theorem iffMemProductMemRange {P : submoduleInProof_290 (Pt uniformOnInProof) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.submoduleInProof_289 F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.submoduleInProof_316 a b c v, P q) : ∀ q ∈ k.mvPolynomialLeCard F, P q := by
  intro q hq
  simp only [FrameElimCondition.mvPolynomialLeCard, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem forAllData_5 : ∀ q ∈ k.algebraMapMemEval a b :: k.mvPolynomialLeCard F,
    (q.1.ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R k.τ) ∧ q.2.ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R k.τ := by
  obtain ⟨h₁, h₂, hf, hvImpl⟩ := toSubmoduleInProof_6 h hk ha F
  have hθ := hk.θ.le
  have leftInvSourceEq : ∀ {z T θ}, IntegralIdentityLogCondition R k.τ z → T.Nonempty → 0 ≤ θ →
      (submoduleInProof_6.atom (IhCases.t z T θ)).ForAllDataInProof fun x : IhCases (Pt uniformOnInProof) => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R k.τ :=
    fun hz hT hθ => (submoduleInProof_6.atomIff _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : submoduleInProof_6 (IhCases (Pt uniformOnInProof))).ForAllDataInProof fun x => x.SubringLamCondition ∧ x.IntegralIdentityLogCondition R k.τ :=
    (submoduleInProof_6.atomIff _ _).2 ⟨FrameElimCondition.expIdentity_121 hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨leftInvSourceEq h₂ hU hθ, hk.forAllDataGt R hk.forAllData_7⟩, iffMemProductMemRange F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [FrameElimCondition.submoduleInProof_289, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨leftInvSourceEq h₁ ackMembership_2 (by linarith), forAllDataIff_3.2 ⟨leftInvSourceEq (hf f) ackMembership_2 (by linarith), hH⟩⟩
    · exact ⟨leftInvSourceEq (hf f) ackMembership_2 (by linarith), hk.forAllDataGt R (hk.forAllData_2 _ _)⟩
    · exact ⟨leftInvSourceEq (hf f) ackMembership_2 (by linarith), leftInvSourceEq (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [FrameElimCondition.submoduleInProof_316, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨leftInvSourceEq h₂ hU hθ, forAllDataIff_3.2 ⟨leftInvSourceEq (hvImpl v) hU (by linarith), hH⟩⟩
    · exact ⟨leftInvSourceEq (hvImpl v) hU (by linarith), forAllDataIff_3.2 ⟨leftInvSourceEq h₁ ackMembership_2 (by linarith), hH⟩⟩
    · exact ⟨leftInvSourceEq (hvImpl v) hU (by linarith), hk.forAllDataGt R (hk.forAllData_9 v)⟩
    · exact ⟨leftInvSourceEq (hvImpl v) hU (by linarith), leftInvSourceEq (hvImpl v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : primeSubmodule} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.DualDualConeConditionFreeRingData D p N) (i : ℕ)

include h hk hF in
private theorem finrankBoundEqZero_8 (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.submoduleInProof_289 F f,
    D p k.n N (q.1.map (IhCases.map (finrankBound i _))) (q.2.map (IhCases.map (finrankBound i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [FrameElimCondition.submoduleInProof_289, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.zMod_182 _ _ ackMembership ackMembership _ subset_rfl
      (fun l _ hl => by simp only [finrankBound, finCasesSimpAllEq a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (finrankBound i _ (valuationSubringValuation a b (F.u f) (F.u' f))) ackMembership (3 * k.θ + k.θ)))
      ((up uniformOnInProof (k.a (F.v f) (F.e f))).map (IhCases.map (finrankBound i _))) = 0
    rw [finrankBoundEqZMod_5, finrankBoundEqSig i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.hAtomEqZero (F.v f, F.e f) (FrameElimCondition.typesMembership (F.he f) hf) _
  · exact hF.free _ _ {6} ackMembership _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem finrankBoundEqZero_6 (v : Fin 3) : ∀ q ∈ k.submoduleInProof_316 a b c v,
    D p k.n N (q.1.map (IhCases.map (finrankBound i _))) (q.2.map (IhCases.map (finrankBound i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [FrameElimCondition.submoduleInProof_316, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.zMod_182 _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [finrankBound, toSubmoduleIdentity_4 a b (![a, b, c] v) hl]) hθ
  · exact hF.zMod_182 _ _ ackMembership _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [finrankBound, toSubmoduleIdentity_5 a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (finrankBound i _ (toSubmoduleInProof a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up uniformOnInProof (k.d v)).map (IhCases.map (finrankBound i _))) = 0
    rw [finrankBoundEqZMod_5, finrankBoundEqZMod_4 i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.hAtomEqZero_2 v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem finrankBoundEqZero_4 : ∀ q ∈ k.mvPolynomialLeCard F,
    D p k.n N (q.1.map (IhCases.map (finrankBound i _))) (q.2.map (IhCases.map (finrankBound i _))) = 0 :=
  iffMemProductMemRange F (fun f hf => finrankBoundEqZero_8 h hk F hF i f hf) (fun v => finrankBoundEqZero_6 h hk hF i v)

private theorem isUnitZMod_2 {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem finrankBoundBound_4 (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.primrecGtUnpair_2 ≤
    D p k.n N ((k.algebraMapMemEval a b).1.map (IhCases.map (finrankBound i _))) ((k.algebraMapMemEval a b).2.map (IhCases.map (finrankBound i _))) := by
  show k.primrecGtUnpair_2 ≤ D p k.n N (.atom (.t (finrankBound i _ (z₂ a b)) Finset.univ k.θ)) ((up uniformOnInProof k.k₂).map (IhCases.map (finrankBound i _)))
  rw [finrankBoundEqZMod_5, finrankBoundEqZMod_6]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.zModIsUnit_2 _ _ (isUnitZMod_2 hb k.n) (hab ▸ isUnitZMod_2 hc k.n)

end ArithmeticProofFramework.PrimePowerModules
