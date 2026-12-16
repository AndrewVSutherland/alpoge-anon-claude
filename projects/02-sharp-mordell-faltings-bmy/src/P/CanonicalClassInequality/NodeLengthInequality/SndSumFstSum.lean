import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical Matrix

namespace SubmoduleConditionSubmoduleCondition_2

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem onePointIdentity_2 : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem updateIdentity_3 (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem algebraMapIdentity_30 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def consInProof_13 (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → submoduleAddSubmonoid K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem linearIndependentCons_5 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (consInProof_13 (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [consInProof_13, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have hvImpl : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have hdetImpl : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra hNeInProof
    exact hdetImpl (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hNeInProof, hvImpl⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem cardEqIdeal : Fintype.card (Fin (r + 1)) = finrank K (submoduleAddSubmonoid K r) := by
  simp [Module.finrank_prod]

theorem sumEqUniv (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (submoduleAddSubmonoid K r), CastSuccLastCondition ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (linearIndependentCons_5 ε hε) cardEqIdeal, ?_, ?_⟩
  · intro i
    simp [consInProof_13]
  · simp [consInProof_13]

theorem subalgebraCondition {M : Submodule K (submoduleAddSubmonoid K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (hvImpl : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction hvImpl using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [onePointIdentity_2]; exact M.zero_mem
  | add a c _ _ ha hc => rw [updateIdentity_3]; exact M.add_mem ha hc
  | smul c a _ ha => rw [algebraMapIdentity_30]; exact M.smul_mem _ ha

theorem mEqTop_3 {M : Submodule K (submoduleAddSubmonoid K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (hspanImpl : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : submoduleAddSubmonoid K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : submoduleAddSubmonoid K r) ∈ M := by
    intro v
    have hvImpl : ((v, 0) : submoduleAddSubmonoid K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [hvImpl]
    exact M.sum_mem fun j _ => M.smul_mem _ (subalgebraCondition E hE (hspanImpl ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : submoduleAddSubmonoid K r) = (c / σ) • ((w, σ) : submoduleAddSubmonoid K r) + ((v - (c / σ) • w, 0) : submoduleAddSubmonoid K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem submoduleEqTop_2 {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : SchemeBranchSmoothCurveIntegralData) (existsCastSubmatrix : CharZeroIsHomogeneousCondition_2) (hL : ElimInrCondition L t)
    (hx : ElimInrCondition Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (submoduleAddSubmonoid K r)} {D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases : IsPrimeTrdegCondition K} (hS : submoduleInProof_7 A A' κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases) :
    Submodule.span K (G : Set (submoduleAddSubmonoid K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.algebraMapIff_4 hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((existsCastSubmatrix K ⊤).2.1 D u hu).1
  have hValuePos_26 := ((existsCastSubmatrix K ⊤).2.1 IsOpenIsConnectedCondition θ hθ).1
  have hy0 := ((existsCastSubmatrix K ⊤).2.1 (-MatrixPderivGtNotAndCases) y hy).1
  set M := Submodule.span K (G : Set (submoduleAddSubmonoid K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (submoduleAddSubmonoid K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, appendInProof_8⟩ := hS.spanRange_3.1 b
  have hspanImpl : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := appendInProof_8 (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact mEqTop_3 _ hE hspanImpl w (mul_ne_zero (mul_ne_zero hu0 hValuePos_26) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end SubmoduleConditionSubmoduleCondition_2

theorem sndSum : ArithmeticCondition_325 := by
  intro k sndSum_2 existsCastSubmatrix L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases hS
  exact ⟨SubmoduleConditionSubmoduleCondition_2.submoduleEqTop_2 k existsCastSubmatrix hL hx hS, fun ε hε => SubmoduleConditionSubmoduleCondition_2.sumEqUniv ε hε⟩
