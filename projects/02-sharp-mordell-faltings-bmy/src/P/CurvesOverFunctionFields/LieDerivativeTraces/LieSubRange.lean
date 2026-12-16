import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace SmulDivAssocNeOfMemOfNotMemTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem prodGtIdentity_5 (X : Frame k F) (n : ℤ) (z : F) (P : PlaceImpl k F) (i : ℤ)
    (h1 : ∀ i f g, P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g)
    (h2 : ∀ i (c : k) f, P.aevalEqZero_4 z i (c • f) = c * P.aevalEqZero_4 z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = prodGt X n z P i q :=
  ⟨{ toFun := prodGt X n z P i
     map_add' := fun f g => by simp only [prodGt, add_div, h1]
     map_smul' := fun c f => by simp only [prodGt, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [IrreducibleSubmoduleCondition k F]

theorem algebraMapInProof_22 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {m : ℤ} (c : k) {f : F} (hf : P.oneLeFinrank m f) :
    P.oneLeFinrank m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.inlInProof_5 m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc hc]; exact hf)

theorem framePlaceCondition (hC : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (n : ℤ) {x P : PlaceImpl k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.oneLeFinrank (-(n * X.K P)) f := by
  rw [Frame.R, hC.placeCondition k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem existsDerivationConditionHzero (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (X : Frame k F) {n : ℤ} (hg : 2 ≤ genusImpl k F)
    (hn : 2 ≤ n) (P : PlaceImpl k F) (z : F) (hz : P.valuationIdentity z = 1) : ∃ e, ValuationSubringSubfieldDerivation X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, h9Impl, -⟩ := hAnalyticAtLeMax k F X P z hz
  have hDz : X.D z ≠ 0 := X.valueNeZero_19 hC.ratFunc hC.frameCondition hC.derivationCondition P hz
  have hgeImpl := fun (i : ℤ) (f : F) => (h9Impl n i f).trans (h5 i _)
  have hzeroImpl : X.R 1 (-(n • X.K)) = ⊥ := by
    show pImpl k _ = ⊥
    refine hC.arithmeticCondition_5 k F _ ?_
    have hg' : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mapNegEq, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, prodGt X n z P (valuationSubringInProof_2 i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.dualInProof_7 k F X (n • X.K) {P} fun _ => z ^ valuationSubringInProof_2 j * X.D z ^ n).mpr (by
    intro q hq
    rw [hzeroImpl, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.ratFunc_13 k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, hgeImpl] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ valuationSubringInProof_2 j * X.D z ^ n) / X.D z ^ n + z ^ valuationSubringInProof_2 j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have hcoefImpl : ∀ l < 0, P.aevalEqZero_4 z l (f / X.D z ^ n) = if l = valuationSubringInProof_2 j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.placeCondition k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - valuationSubringInProof_2 j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, valuationSubringInProof_2]
        ring
      rw [hE, show -(n * X.K P - valuationSubringInProof_2 j) = valuationSubringInProof_2 j - n * X.K P by ring, hgeImpl]
      intro l hl
      rw [hcoefImpl l (by unfold valuationSubringInProof_2 at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.aevalEqZero_4 z (valuationSubringInProof_2 i) (f / X.D z ^ n) = _
    rw [hcoefImpl _ (by unfold valuationSubringInProof_2; omega)]
    by_cases hij : i = j <;> simp [hij, valuationSubringInProof_2]

theorem aEqAdd (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (hL : DerivationPlaceCondition) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (PlaceImpl k F)} {z : PlaceImpl k F → F} {N : ℕ}
    {e : PlaceImpl k F → ℕ → F} (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (hp : ValuationConditionCondition a D z N) (he : ∀ P ∈ D, ValuationSubringSubfieldDerivation X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    lieSub X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.placeCondition k F] at hh ⊢
  have hE : ∀ P : PlaceImpl k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, coprimeCard⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, h9Impl, -⟩ := hAnalyticAtLeMax k F X P (z P) hz
    have hgeImpl := fun (i : ℤ) (f : F) => (h9Impl n i f).trans (h5 i _)
    have hlowImpl := ((hLP P (z P) hz).1 N coprimeCard (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, hgeImpl] at hlowImpl
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, hgeImpl]
    intro l hAlgebraMapNeZero
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = valuationSubringInProof_2 j' := ⟨(-l - 1).toNat, by unfold valuationSubringInProof_2; omega⟩
    obtain ⟨φ, hφ⟩ := prodGtIdentity_5 X n (z P) P (valuationSubringInProof_2 j') h1 h2
    change prodGt X n (z P) P (valuationSubringInProof_2 j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact hlowImpl _ (by rw [Finset.mem_range, not_lt] at hj; unfold valuationSubringInProof_2; omega)
    · have h0 := framePlaceCondition hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, hgeImpl] at h0
      rw [show prodGt X n (z P) P (valuationSubringInProof_2 j') (e x j) = 0 from h0 _ (by unfold valuationSubringInProof_2; omega), mul_zero]
  · have hz := P.evalIdentity_6 hC.ratFunc_3
    have hMulIdentity_16 := (((hLP P P.aevalIff_4 hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hMulIdentity_16 (P.sumMembership hC.addValuationWithTop _ _ _ fun x hx =>
      P.sumMembership hC.addValuationWithTop _ _ _ fun j _ => algebraMapInProof_22 hC P _ ?_)
    exact framePlaceCondition hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end SmulDivAssocNeOfMemOfNotMemTheory

theorem lieSubRange : ArithmeticCondition_297 := by
  intro hC hAnalyticAtLeMax hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => SmulDivAssocNeOfMemOfNotMemTheory.existsDerivationConditionHzero hC hAnalyticAtLeMax X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      lieSub X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine SmulDivAssocNeOfMemOfNotMemTheory.aEqAdd hC hAnalyticAtLeMax hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
