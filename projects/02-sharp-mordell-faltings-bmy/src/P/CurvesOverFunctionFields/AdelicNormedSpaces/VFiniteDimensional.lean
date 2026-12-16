import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves

namespace AppendCastAddNatAddCsInfEqTheory

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem appendIdentity_8 {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem appendEqSum (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem sMembership_49 {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem univEqMax (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem valueEqZero_264 (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem appendInProof_2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : UnivSupCondition b ν (Fin.append e₀ e₁)) : UnivSupCondition b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [appendEqSum, univEqMax, valueEqZero_264] at h1
  simpa using h1

theorem appendIdentity_5 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (hvImpl : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem hvImpl (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [appendEqSum, hx, sub_add_cancel]⟩

theorem appendGt_4 (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    adjoinRootMaximalIdeal ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have hAddIdentity_12 : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (sMembership_49 hk i)).1
  have hk0Impl : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (sMembership_49 hk i)).2
  unfold adjoinRootMaximalIdeal
  congr 1
  ext s
  constructor
  · rintro ⟨v, hvImpl, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := appendIdentity_5 hk hc a hvImpl hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [appendEqSum]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (hAddIdentity_12 i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [appendEqSum, map_add, map_sum, map_smul, hk0Impl]

theorem appendGtAppendGt {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : UnivSupCondition b ν (Fin.append k c)) : UnivSupCondition b (adjoinRootMaximalIdeal ν f W) fun j => f (c j) := by
  intro a
  show adjoinRootMaximalIdeal ν f W (∑ j, a j • f (c j)) = _
  rw [appendGt_4 ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, univEqMax]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [valueEqZero_264]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem submoduleEqLinearMap (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨hk1Impl, hk2Impl⟩ := linearIndependentEqW (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := linearIndependentEqW (W.map f)
  choose c hcWImpl hcf using fun j => Submodule.mem_map.mp (framePreMembership (W.map f) j)
  have he : (fun j => f (c j)) = algebraMapIdentity (W.map f) := funext hcf
  exact ⟨_, _, algebraMapIdentity (W ⊓ LinearMap.ker f), c, hk2Impl, hk1Impl, hcWImpl, he ▸ hy1, he ▸ hy2⟩

theorem linearIndependentAppend_3 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have hk0Impl : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (sMembership_49 hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), appendEqSum] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, hk0Impl] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem submoduleEqW_3 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (sMembership_49 hk i)).1
    | right j => simpa using hc j
  · intro v hvImpl
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem hvImpl
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := appendIdentity_5 hk hc a hvImpl ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem matrixNeZero_4 {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem integralIdentityIdentity_46 (hN : ValuationCondition_14) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (appendInProof_8 : UnivSupCondition b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    logLeNatAbs (integralIdentity Ω ν (Fin.append k c)) = logLeNatAbs (integralIdentity Ω ν k) + logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (sMembership_49 he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using sMembership_49 he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ sMembership_49 hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : integralIdentity Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).integralIdentityEqProd ν n e₀ (Matrix.of g₁) (appendInProof_2 appendInProof_8)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : integralIdentity Ω (adjoinRootMaximalIdeal ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).integralIdentityEqProd (adjoinRootMaximalIdeal ν f W) m (fun j => f (e₁ j)) h (appendGtAppendGt he₀ he1 appendInProof_8)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : integralIdentity Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).integralIdentityEqProd ν (n + m) (Fin.append e₀ e₁) G appendInProof_8
  have hdetImpl : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hG0Impl : G.det ≠ 0 := matrixNeZero_4 G (hG ▸ hi)
  rw [hdetImpl] at hG0Impl
  rw [v1, v2, v3, hdetImpl, map_mul, mulBoundInProof_5]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hG0Impl)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hG0Impl)

end Local

section NumberFieldFinrankCondition_13

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem appendGtDsimpGt {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : AlgOfSizeQuotOfSizeCondition N ν (Fin.append k c)) :
    AlgOfSizeQuotOfSizeCondition N (fun b => adjoinRootMaximalIdeal (ν b) f W) fun j => f (c j) := by
  intro γ b b' algebraMapInProof_147 a
  show adjoinRootMaximalIdeal (ν b') f W (∑ j, a j • f (c j)) = adjoinRootMaximalIdeal (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [appendGt_4 (ν b') hk hc a, appendGt_4 (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' algebraMapInProof_147 (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [appendIdentity_8 (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' algebraMapInProof_147 (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [appendIdentity_8 (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end NumberFieldFinrankCondition_13

end AppendCastAddNatAddCsInfEqTheory

open Module AppendCastAddNatAddCsInfEqTheory

theorem vFiniteDimensional_3 : ValuationConditionVSubmodule_11 := by
  intro hN hM hSub hx'UInProof _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, hfsImpl⟩ := submoduleEqLinearMap f W
  have hi := linearIndependentAppend_3 hk hki hfi
  have hs := submoduleEqW_3 hk hc hfsImpl
  have hWa : SubmoduleSpanCondition_2 ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, hLogBound⟩, frameInProof_4⟩ := hx'UInProof L Ω t hB V V' V'' ν _ _ hWa hi
  have hq : SubmoduleSpanCondition_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).realInProof_16 (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), hfsImpl,
      appendGtDsimpGt hk hc hLogBound, ?_⟩
    obtain ⟨a, ha, hp⟩ := frameInProof_4
    exact ⟨a, ha, fun b hb => appendGtAppendGt hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : SubmoduleSpanCondition_2 ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : SubmoduleSpanCondition_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [hfsImpl]; exact hq
  obtain ⟨hK1, hK2, -⟩ := hx'UInProof L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨hQ1Impl, hQ2Impl, -⟩ := hx'UInProof L Ω t hB V' V' V' (fun b => adjoinRootMaximalIdeal (ν b) f W) m _ hq' hfi
  have hptImpl : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) (Fin.append k c))) =
      (fun b => logLeNatAbs (integralIdentity Ω (ν b) k)) + fun b => logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, appendInProof_8⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := PeriodPairMatrixPrimData.finrankIdentity_3 (appendInProof_2 appendInProof_8) h₀
    have hr2Impl : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := PeriodPairMatrixPrimData.finrankIdentity_3 appendInProof_8 h₁
    have hs2Impl : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have hsmImpl : s = m := by omega
    subst hrn hsmImpl
    exact integralIdentityIdentity_46 hN h₀ h₁ appendInProof_8 hk hc hi
  have e1 : integralIdentity_2 ν W = eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : integralIdentity_2 ν (W ⊓ LinearMap.ker f) = eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) k) := by
    rw [← hK2, hk]
  have e3Impl : integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) =
      eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal (ν b) f W) fun j => f (c j)) := by
    rw [← hQ2Impl, hfsImpl]
  rw [e1, e2, e3Impl, hptImpl, (hM L Ω t hB).vInProof.add _ _ hK1 hQ1Impl]
  ring

end Arithmetic.FunctionFieldCurves
