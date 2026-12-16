module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueConePoints.PrimewiseSpans.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.FilterCongrDecidableSumProductTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem zModEqF {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem measureRealMonoLe_6 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

private theorem addBound_550 {A B C D : MixedSampleSpace → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    eventProbability A ≤ eventProbability B + eventProbability C + eventProbability D := by
  unfold eventProbability
  calc productUniformMeasure.real {o | A o} ≤ productUniformMeasure.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ productUniformMeasure.real ({o | B o} ∪ {o | C o}) + productUniformMeasure.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem rangeLeMul_10 {Q q : ℕ} (hqQ : q ≤ Q) :
    ((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card * 2 ≤ q * q := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hj : ∀ j ∈ Finset.range q, (∑ i ∈ Finset.range Q, if Q ≤ i + j then 1 else 0) = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.card_filter]
    have e : (Finset.range Q).filter (fun i => Q ≤ i + j) = Finset.Ico (Q - j) Q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hj, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem addBound_128 {Q q : ℕ} [NeZero Q] [NeZero q] (hqQ : q ≤ Q) {Z : MixedSampleSpace → ZMod Q × ZMod q}
    (hZImpl : IsUniformLocal Z) : eventProbability (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := ExportDependsOnTheory.filterIdentity_3 (hZImpl.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, eventProbability (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [ExportDependsOnTheory.propextSubmoduleEq (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), hZImpl.2, Fintype.card_prod,
      ZMod.card, ZMod.card]
    · push_cast; rfl
    · intro o
      simp only [Function.comp, hf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext ?_ ?_
        · rw [← h1, ZMod.natCast_zmod_val]
        · rw [← h2, ZMod.natCast_zmod_val]
      · intro h
        rw [h]
        exact ⟨ZMod.val_cast_of_lt hc.1, ZMod.val_cast_of_lt hc.2⟩
  refine (le_of_eq e).trans ?_
  rw [Finset.sum_congr rfl fun c hc' => hc c (Finset.mem_filter.1 hc').1, Finset.sum_const, nsmul_eq_mul]
  have hk : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast rangeLeMul_10 hqQ
  have hLeMulOfOneLeRightIdentity_2 : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem zModBound_20 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : MixedSampleSpace → ∀ α, ZMod (Q α)} {X : MixedSampleSpace → ∀ α, ZMod (q α)} (hU : IsUniformLocal (pairVariables A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : MixedSampleSpace → σ → ZMod m, IsUniformLocal (pairVariables E E') ∧
      (∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, eventProbability (fun o => E' o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, eventProbability (fun o => E o α + E' o α ≠ submoduleInProof_2 m (fun o' => ((zMod_2 (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hq0Impl : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hAevalGtElim : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have inlInProof_57 : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hq0Impl α).le
    linarith [hm α]
  have hmqImpl : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, hq0Impl α, inlInProof_57 α]
  have hqQ : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, hAevalGtElim α, inlInProof_57 α]
  have hSubalgebraEqBy_14 : ∀ α, m ≤ q α := fun α => by exact_mod_cast hmqImpl α
  have hValCastOfLt_3 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast hqQ α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (hq0Impl α)]; linarith [hm α]
  have hBMemRoots : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (hq0Impl α) (hqQ α)).trans (hbq α)
  obtain ⟨F, F', K, K', hU2Impl, hA, hX⟩ :=
    ArithmeticCondition.addBound_100 hU (m := m) (fun α => (hSubalgebraEqBy_14 α).trans (hValCastOfLt_3 α)) hSubalgebraEqBy_14
  obtain ⟨tagInProof_11, hFMemSubmoduleDep_2, hI⟩ := indepIff.1 hU2Impl
  have hP : IsUniformLocal (pairVariables F F') := indepIff.2 ⟨ExportDependsOnTheory.submoduleSubmoduleHA tagInProof_11, ExportDependsOnTheory.submoduleSubmoduleHA hFMemSubmoduleDep_2,
    hI.mono (ExportDependsOnTheory.submoduleInjective F K) (ExportDependsOnTheory.submoduleInjective F' K')⟩
  have hw : ∀ α, eventProbability (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have hZImpl : IsUniformLocal (fun o => (A o α, X o α)) := IsUniformLocal.comp hU (cardEqFintypeCardCardSubtype g hg)
    refine (addBound_128 (hValCastOfLt_3 α) hZImpl).trans ?_
    rw [div_le_iff₀ (by linarith [hAevalGtElim α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (measureRealMonoLe_6 ?_).trans ((hA α).trans ((hBMemRoots α).trans (by linarith [inlInProof_57 α])))
    intro o ho he
    have heImpl : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (zModEqF heImpl).symm
  · refine (measureRealMonoLe_6 ?_).trans ((hX α).trans ((hbq α).trans (by linarith [inlInProof_57 α])))
    intro o ho he
    have heImpl : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (zModEqF heImpl).symm
  · refine (addBound_550 (B := fun o => lieLeNorm (fun o => A o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => lieLeNorm (fun o => X o α) o ≠ lieLeNorm (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have h1Impl : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (hValCastOfLt_3 α))
      have hvImpl : (zMod_2 (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((zMod_2 (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [hvImpl, Nat.cast_add, Int.cast_add, zModEqF h1Impl, zModEqF h2']
    · linarith [hA α, hX α, hw α, hBMemRoots α, hbq α, inlInProof_57 α]

end ArtinLSeries.FullImpl.FilterCongrDecidableSumProductTheory
