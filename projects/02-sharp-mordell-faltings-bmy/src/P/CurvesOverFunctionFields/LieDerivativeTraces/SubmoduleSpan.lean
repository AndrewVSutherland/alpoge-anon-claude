import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped NNReal

namespace SupSigmaUnivSigmaUnivTheory

theorem univGt_15 {Ω κ : Type} [Field Ω] [Fintype κ] (b : Valuation Ω ℝ≥0) :
    PeriodPairMatrixPrimData b (fun a : κ → Ω => Finset.univ.sup fun k => b (a k)) ⊤ := by
  classical
  let σ := Fintype.equivFin κ
  have key : ∀ (c : Fin (Fintype.card κ) → Ω) p,
      (∑ k, c k • (Pi.single (σ.symm k) (1 : Ω) : κ → Ω)) p = c (σ p) := fun c p => by
    simp [Finset.sum_apply, Pi.single_apply, Equiv.eq_symm_apply]
  refine ⟨Fintype.card κ, fun k => Pi.single (σ.symm k) 1, ?_, fun c => ?_⟩
  · refine eq_top_iff.2 fun a _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => a (σ.symm k), ?_⟩
    funext p
    simpa using key (fun k => a (σ.symm k)) p
  · simp only [key]
    apply le_antisymm
    · exact Finset.sup_le fun p _ => Finset.le_sup (f := fun k => b (c k)) (Finset.mem_univ (σ p))
    · refine Finset.sup_le fun k _ => ?_
      simpa using Finset.le_sup (f := fun p => b (c (σ p))) (Finset.mem_univ (σ.symm k))

theorem appendSumUnivAdd_4 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}
    {ν : V → ℝ≥0} {W W' : Submodule Ω V} (hN : ContinuousEtaleCoordinatesCondition Ω V V b) (h : PeriodPairMatrixPrimData b ν W) (hle : W' ≤ W) :
    PeriodPairMatrixPrimData b ν W' := by
  obtain ⟨r, s, e, e', hs, -, hon⟩ := hN.sub ν W W' h hle
  refine ⟨r, e, hs, fun a => ?_⟩
  have := hon (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at this
  rw [this]
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => simpa [Fin.append_left] using Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    | right j => simp [Fin.append_right]
  · refine Finset.sup_le fun i _ => ?_
    simpa [Fin.append_left] using
      Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k)) (Finset.mem_univ (Fin.castAdd s i))

end SupSigmaUnivSigmaUnivTheory

open SupSigmaUnivSigmaUnivTheory in
theorem submoduleSpanInProof_16 : ArithmeticCondition_117 := by
  intro A L Ω F _ _ _ _ _ _ t ht hg X b S M hM W h s hW
  classical
  let R : S.ι → Submodule Ω F := fun i => Submodule.span Ω {h i} ⊔ W.map (LinearMap.mulRight Ω (s i))
  have submoduleSpanInProof_52 : ∀ i, PeriodPairMatrixPrimData b.1 (M.v i) (R i) := fun i => by
    have h1 : (Pi.single i (1 : F) : S.ι → F) ≠ 0 := fun h0 =>
      (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h0 i)
    have := hM.dim (Pi.single i 1) (R i) h1 inferInstance
    have key :
        (fun q => Finset.univ.sup fun j => M.v j (q * (Pi.single i (1 : F) : S.ι → F) j)) = ⇑(M.v i) := by
      funext q
      apply le_antisymm
      · refine Finset.sup_le fun j _ => ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · simpa using Finset.le_sup (f := fun j => M.v j (q * (Pi.single i (1 : F) : S.ι → F) j)) (Finset.mem_univ i)
    rwa [key] at this
  choose r e hspanImpl hon using submoduleSpanInProof_52
  let G : ((Σ i, Fin (r i)) → Ω) →ₗ[Ω] (S.ι → F) :=
    LinearMap.pi fun i => ∑ j, (LinearMap.proj (⟨i, j⟩ : Σ i, Fin (r i))).smulRight (e i j)
  have hG : ∀ a i, G a i = ∑ j, a ⟨i, j⟩ • e i j := fun a i => by simp [G]
  let univSup_24 : (S.ι → F) → ℝ≥0 := fun f => Finset.univ.sup fun i => M.v i (f i)
  let univSup_26 : ((Σ i, Fin (r i)) → Ω) → ℝ≥0 := fun a => Finset.univ.sup fun p => b.1 (a p)
  have hiso : ∀ a, univSup_24 (G a) = univSup_26 a := fun a => by
    simp only [univSup_24, univSup_26, hG, ← Finset.univ_sigma_univ, Finset.sup_sigma]
    exact Finset.sup_congr rfl fun i _ => hon i fun j => a ⟨i, j⟩
  let Φ : Submodule Ω (S.ι → F) := W.map (LinearMap.pi fun i => LinearMap.mulRight Ω (s i))
  let U : Submodule Ω (S.ι → F) := Submodule.span Ω {h} ⊔ Φ
  have hUInclusion : ∀ f ∈ U, ∀ i, f i ∈ R i := fun f hf i => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hz
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ⟨w, hw, rfl⟩)
  have topInProof_66 : U ≤ LinearMap.range G := fun f hf => by
    have ex : ∀ i, ∃ c : Fin (r i) → Ω, ∑ j, c j • e i j = f i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hspanImpl i).symm ▸ hUInclusion f hf i)
    choose c hc using ex
    exact ⟨fun p => c p.1 p.2, funext fun i => (hG _ i).trans (hc i)⟩
  have hByIdentity_604 : PeriodPairMatrixPrimData b.1 univSup_24 U := by
    obtain ⟨n, e', hs', ho'⟩ := appendSumUnivAdd_4 (A.norm Ω _ _ b.1) (univGt_15 (κ := Σ i, Fin (r i)) b.1)
      (le_top : U.comap G ≤ ⊤)
    refine ⟨n, G ∘ e', ?_, fun c => ?_⟩
    · rw [Set.range_comp, ← Submodule.map_span, hs', Submodule.map_comap_eq, inf_eq_right.2 topInProof_66]
    · simp only [Function.comp_apply, ← map_smul, ← map_sum, hiso]
      exact ho' c
  obtain ⟨-, hq⟩ := (A.norm Ω (S.ι → F) ((S.ι → F) ⧸ Φ) b.1).realInProof_16 univSup_24 Φ.mkQ U hByIdentity_604
  have hSubmoduleIdentity_20 : h ∈ U := Submodule.mem_sup_left (Submodule.mem_span_singleton_self h)
  obtain ⟨v, -, hvImpl, hVDistinct⟩ := hq (Φ.mkQ h) (Submodule.mem_map_of_mem hSubmoduleIdentity_20)
  obtain ⟨w', hw', hSpanEqSumMem⟩ := Submodule.mem_map.1 ((Submodule.Quotient.eq Φ).1 hvImpl)
  refine ⟨-w', W.neg_mem hw', fun w hw => ?_⟩
  have e1 : ∀ i, h i - -w' * s i = v i := fun i => by
    have := congrFun hSpanEqSumMem i
    simp only [LinearMap.pi_apply, LinearMap.mulRight_apply, Pi.sub_apply] at this
    rw [neg_mul, sub_neg_eq_add, this, add_sub_cancel]
  have lhs : (Finset.univ.sup fun i => M.v i (h i - -w' * s i)) = univSup_24 v := by simp only [e1, univSup_24]
  rw [lhs, hVDistinct]
  have hMulIdentity_173 : (fun i => w * s i) ∈ Φ := ⟨w, hw, rfl⟩
  refine csInf_le (OrderBot.bddBelow _) ⟨h - fun i => w * s i, U.sub_mem hSubmoduleIdentity_20 (Submodule.mem_sup_right hMulIdentity_173), ?_, rfl⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, sub_sub_cancel_left]
  exact Φ.neg_mem hMulIdentity_173

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
