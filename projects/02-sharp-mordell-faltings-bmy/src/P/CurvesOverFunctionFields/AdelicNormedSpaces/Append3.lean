import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.VDetReindexSelfTheory

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def appendInProof_6 (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem appendEqCastAdd_2 (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • appendInProof_6 e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [appendInProof_6, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem univIdentity_26 (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem appendGt_6 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : UnivSupCondition b ν e) (heImpl : UnivSupCondition b ν' e') :
    UnivSupCondition b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (appendInProof_6 e e') := by
  intro a
  rw [appendEqCastAdd_2, univIdentity_26]
  exact congrArg₂ (· ⊔ ·) (he _) (heImpl _)

theorem linearIndependentAppend_2 {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (heImpl : LinearIndependent Ω e') : LinearIndependent Ω (appendInProof_6 e e') := by
  rw [Fintype.linearIndependent_iff] at he heImpl ⊢
  intro g hg k
  rw [appendEqCastAdd_2, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact heImpl _ hg.2 j

theorem submoduleEqProd_4 {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (appendInProof_6 e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [appendInProof_6, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [appendInProof_6, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := appendEqCastAdd_2 e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem spanIdentity_27 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : PeriodPairMatrixPrimData b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), UnivSupCondition b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, appendInProof_8⟩ := hW
  have hm : m = n := by
    rw [← PeriodPairMatrixPrimData.finrankIdentity_3 appendInProof_8 hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, appendInProof_8, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem integralIdentityIdentity_44 (hN : ValuationCondition_14) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : PeriodPairMatrixPrimData b ν W) (hW' : PeriodPairMatrixPrimData b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (heImpl : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    logLeNatAbs (integralIdentity Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (appendInProof_6 e e')) =
      logLeNatAbs (integralIdentity Ω ν e) + logLeNatAbs (integralIdentity Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := spanIdentity_27 hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := spanIdentity_27 hW' heImpl hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with hGdef
  have hG : appendInProof_6 (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • appendInProof_6 f f' l := by
    funext k
    rw [appendEqCastAdd_2]
    induction k using Fin.addCases with
    | left i => simp [hGdef, appendInProof_6]
    | right j => simp [hGdef, appendInProof_6]
  rw [hG, (hN Ω (V × V') V b).integralIdentityEqProd _ _ _ G (appendGt_6 hf hf'),
    (hN Ω V V b).integralIdentityEqProd _ _ _ g hf, (hN Ω V' V' b).integralIdentityEqProd _ _ _ g' hf', hGdef,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    mulBoundInProof_5 ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section NumberFieldFinrankCondition_13

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem algEquivOfRingEquiv {N N' : GenElimCondition L t} (h : N.1 ≤ N'.1) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {e : Fin r → V}
    (hr : AlgOfSizeQuotOfSizeCondition N ν e) : AlgOfSizeQuotOfSizeCondition N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem appendGt_5 {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : AlgOfSizeQuotOfSizeCondition N ν e) (h' : AlgOfSizeQuotOfSizeCondition N ν' e') :
    AlgOfSizeQuotOfSizeCondition N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (appendInProof_6 e e') := by
  intro γ b b' hm a
  rw [appendEqCastAdd_2, appendEqCastAdd_2]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end NumberFieldFinrankCondition_13

end VDetReindexSelfTheory

open VDetReindexSelfTheory in
theorem vFiniteDimensional_2 : ValuationConditionVSpanCondition := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, hspImpl⟩ := linearIndependentEqW W
  obtain ⟨hi', hspImpl_2⟩ := linearIndependentEqW W'
  obtain ⟨hs1, hd1Impl, ⟨N₁, hr1⟩, hPrimrecSuccIdentity⟩ :=
    hB L Ω t hb V V' V'' ν _ (algebraMapIdentity W) (by rw [hspImpl]; exact hν) hi
  obtain ⟨hs2Impl, hd2Impl, ⟨N₂, hr2Impl⟩, hPrimrecSuccIdentity_2⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (algebraMapIdentity W') (by rw [hspImpl_2]; exact hν') hi'
  rw [hspImpl] at hd1Impl
  rw [hspImpl_2] at hd2Impl
  have hspanImpl := submoduleEqProd_4 hspImpl hspImpl_2
  have hA : SubmoduleSpanCondition_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', heImpl⟩ := hν'.1 b
      exact ⟨r + r', appendInProof_6 e e', submoduleEqProd_4 hs hs', appendGt_6 he heImpl⟩
    · have := N₁.2
      have := N₂.2
      let N : GenElimCondition L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, appendInProof_6 (algebraMapIdentity W) (algebraMapIdentity W'), hspanImpl,
        appendGt_5 (algEquivOfRingEquiv (N' := N) le_sup_left hr1)
          (algEquivOfRingEquiv (N' := N) le_sup_right hr2Impl), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ hPrimrecSuccIdentity hPrimrecSuccIdentity_2
      exact ⟨a, ha, fun b hb => appendGt_6 (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, hD3EqAdd, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (appendInProof_6 (algebraMapIdentity W) (algebraMapIdentity W'))
    (by rw [hspanImpl]; exact hA) (linearIndependentAppend_2 hi hi')
  rw [hspanImpl] at hD3EqAdd
  rw [hD3EqAdd, hd1Impl, hd2Impl, ← hML.vInProof.add _ _ hs1 hs2Impl]
  congr 1
  funext b
  exact integralIdentityIdentity_44 hN (hν.1 b) (hν'.1 b) hi hi' hspImpl hspImpl_2

end Arithmetic.FunctionFieldCurves
