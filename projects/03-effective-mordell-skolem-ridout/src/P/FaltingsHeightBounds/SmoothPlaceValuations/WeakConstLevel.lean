module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
import P.FaltingsHeightBounds.GaussValuationExtensions.ComapSubmodule

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Ω] {g : ℕ}

namespace ValuationCondition_25

theorem smulSmulEq {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    natDegreeIdentity L ψ T = ψ • natDegreeIdentity L 1 T := by
  simp [natDegreeIdentity, smul_smul]

theorem unfoldNegSmulEq {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    natDegreeIdentity L (-ψ) T = -natDegreeIdentity L ψ T := by
  simp [natDegreeIdentity, neg_smul]

theorem constLevel {s : FieldPointAbsoluteValueStrictData} {w : Valuation Ω ℝ≥0} (h : ArithmeticCondition_4 s w) : AlgebraMapCondition_9 s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem formNeZero (hB : CharZeroMatrixCondition) {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent AlgebraicClosureCarrier T) (hψ : ψ ≠ 0) : natDegreeIdentity AlgebraicClosureCarrier ψ T ≠ 0 := by
  rw [smulSmulEq]
  exact smul_ne_zero hψ ((hB AlgebraicClosureCarrier K n T).2.1.1 hT)

theorem spanMatrix (hB : CharZeroMatrixCondition) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : OrthonormalCondition w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : natDegreeIdentity AlgebraicClosureCarrier α V = natDegreeIdentity AlgebraicClosureCarrier β U ∨ natDegreeIdentity AlgebraicClosureCarrier α V = -natDegreeIdentity AlgebraicClosureCarrier β U)
    (hβ : β ≠ 0) (hw : w α = w β) : OrthonormalCondition w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have hdetImpl : ∀ φ : Ω, natDegreeIdentity AlgebraicClosureCarrier φ V = natDegreeIdentity AlgebraicClosureCarrier (φ * A.det) U := fun φ => (hB AlgebraicClosureCarrier Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, natDegreeIdentity AlgebraicClosureCarrier ψ U = natDegreeIdentity AlgebraicClosureCarrier ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB AlgebraicClosureCarrier Ω n U).2.2 hU.basis).1 (natDegreeIdentity AlgebraicClosureCarrier ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have hvalImpl : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((hdetImpl α).symm.trans h)]
    · rw [uniq _ _ (((hdetImpl α).symm.trans h).trans (unfoldNegSmulEq β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have schemeAt_5 : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, hvalImpl, hw]
  have hDetDistinct_5 : A.det ≠ 0 := fun h₀ => by simp [h₀] at schemeAt_5
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have hNoetherian : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hDetDistinct_5, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, schemeAt_5, inv_one, one_mul]
    exact hadj i j
  have hDU : ∀ j, KaehlerDifferential.D AlgebraicClosureCarrier Ω (U j) = ∑ k, N j k • KaehlerDifferential.D AlgebraicClosureCarrier Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, hNoetherian]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB AlgebraicClosureCarrier Ω n U).2.2 hU.basis).2.1 V ((hB AlgebraicClosureCarrier Ω n V).2.1.2 ?_)
    rw [hdetImpl 1, one_mul, smulSmulEq]
    exact smul_ne_zero hDetDistinct_5 ((hB AlgebraicClosureCarrier Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [hDU, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end ValuationCondition_25

public theorem appendIdentity_9 (hP : ArithmeticAbelianHeightsCondition_24) (a b : F →ₐ[AlgebraicClosureCarrier] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : BijectiveOfRealCondition AlgebraicClosureCarrier x) (h : natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ T) (h' : natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ' T') :
    arithmeticAbelianHeights_29 a b φ x = natDegreeIdentity AlgebraicClosureCarrier (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[AlgebraicClosureCarrier] Ω) := fun j => bif j then b else a
  let e : Fin (g + g) ≃ Bool × Fin g := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm
  have key := hP Bool (fun _ => F) Ω i g (g + g) e (fun _ => φ) (fun j => bif j then ψ' else ψ) (fun _ => x)
    (fun j => bif j then T' else T) (fun _ => hx) (fun j => by cases j <;> assumption)
  have vec : ∀ y y' : Fin g → F, (fun n => i (e n).1 ((bif (e n).1 then y' else y) (e n).2)) =
      Fin.append (a ∘ y) (b ∘ y') := by
    intro y y'
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n <;>
      simp only [e, i, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left, Fin.append_right] <;> simp
  calc arithmeticAbelianHeights_29 a b φ x = natDegreeIdentity AlgebraicClosureCarrier (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold arithmeticAbelianHeights_29
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = natDegreeIdentity AlgebraicClosureCarrier (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem weakConstLevel : ValuationConditionFilterCondition_3 := by
  intro K logHeightInProof_9 F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ hLtInProof_10 hw transcendentalAlgebraMap_9 h₁ h₂
  have weak := ValuationCondition_25.constLevel hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.dualInProof_10 F s (filterInProof_3 w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.dualInProof_10 F s (filterInProof_3 w b) g).2 _ _ h₂
  subst v₁ v₂
  have inlInProof_8 : OrthonormalCondition w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (logHeightInProof_9 F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 transcendentalAlgebraMap_9
  have hFilterEqComapSubmodule : ArithmeticCondition_4 s (filterInProof_3 w c) := hw.comapSubmodule c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, ValuationPlaceFrameData s (filterInProof_3 w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower AlgebraicClosureCarrier F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.dualInProof_44 F Φ s w g (g + g) x _ hx inlInProof_8.basis (K.dualInProof_23 Φ s w _ _ hw inlInProof_8)
    exact (K.dualInProof_10 F s (filterInProof_3 w c) g).1 T' hFilterEqComapSubmodule hT' hG
  obtain ⟨hDualFrame, e₃, -⟩ := ((K.dualInProof_6 AlgebraicClosureCarrier F g T₃).2.2 c₃.frame.basis).1 (natDegreeIdentity AlgebraicClosureCarrier φ x)
  refine ⟨filterInProof_3 w c hDualFrame, ⟨hFilterEqComapSubmodule, T₃, hDualFrame, c₃.frame, e₃, rfl⟩, ?_⟩
  have subalgebraUnits : arithmeticAbelianHeights_29 a b φ x = natDegreeIdentity AlgebraicClosureCarrier (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    appendIdentity_9 K.dualInProof_32 a b hx e₁ e₂
  have pV : arithmeticAbelianHeights_29 c b φ x = natDegreeIdentity AlgebraicClosureCarrier (c hDualFrame * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    appendIdentity_9 K.dualInProof_32 c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[AlgebraicClosureCarrier] Φ} {T : Fin g → F}, OrthonormalCondition (filterInProof_3 w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have hValuationConditionDistinct_2 : natDegreeIdentity AlgebraicClosureCarrier φ x ≠ 0 := ValuationCondition_25.formNeZero K.dualInProof_6 hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact hValuationConditionDistinct_2 (by rw [e₁]; simp [natDegreeIdentity])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact hValuationConditionDistinct_2 (by rw [e₂]; simp [natDegreeIdentity])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have hDualIdentity_11 := fun ω t => (K.dualInProof_10 Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c hDualFrame * b ψ₂) := by
    have instIsUltrametricDistMatrix : ArithmeticConditionCondition s w (arithmeticAbelianHeights_29 a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, inlInProof_8, subalgebraUnits, rfl⟩
    rcases hLtInProof_10 with h | h
    · exact (hDualIdentity_11 _ _ instIsUltrametricDistMatrix).2 _ _ (integral c₃.frame) (by rw [← h, pV])
    · have := (hDualIdentity_11 _ _ instIsUltrametricDistMatrix).2 _ (-(c hDualFrame * b ψ₂)) (integral c₃.frame)
        (by rw [ValuationCondition_25.unfoldNegSmulEq, ← pV, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have hFilterEqLeOfMulLeMulRight : filterInProof_3 w a ψ₁ ≤ filterInProof_3 w c hDualFrame := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨hFilterEqLeOfMulLeMulRight, fun hf => le_antisymm ?_ hFilterEqLeOfMulLeMulRight, fun heq => ?_⟩
  · have hWeakIdentity := (logHeightInProof_9 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have nV : ArithmeticConditionCondition s w (arithmeticAbelianHeights_29 c b φ x) (w (c hDualFrame * b ψ₂)) := ⟨hw, _, _, hWeakIdentity, pV, rfl⟩
    have le₂ : w (c hDualFrame * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases hLtInProof_10 with h | h
      · exact (hDualIdentity_11 _ _ nV).2 _ _ (integral c₁.frame) (by rw [h, subalgebraUnits])
      · have := (hDualIdentity_11 _ _ nV).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, subalgebraUnits, ValuationCondition_25.unfoldNegSmulEq])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (logHeightInProof_9 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (ValuationCondition_25.spanMatrix K.dualInProof_6 inlInProof_8
      (integral c₃.frame) (by rw [← subalgebraUnits, ← pV]; exact hLtInProof_10)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end Arithmetic.AbelianHeights.SmoothPlaces
