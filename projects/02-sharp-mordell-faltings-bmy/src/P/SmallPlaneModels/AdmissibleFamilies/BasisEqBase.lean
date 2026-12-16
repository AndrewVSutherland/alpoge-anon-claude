module
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsSize2
import all P.SmallPlaneModels.AdmissibleFamilies.ExistsSize2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section Size
variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b g r m : ℕ}
include hG

private theorem arithmeticPos (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.succLeCastSucc (hG.mulLeMax hr hm)

private theorem powBoundInProof_966 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : arithmeticInProof_226 r m ≤ G^[i + 3] b :=
  hG.coordLeWithZero (hG.mulLeMax (hG.subalgebraBound (i := i) (by norm_num)) (arithmeticPos hG hr hm))

private theorem powBoundInProof_1319 (hm : m ≤ G^[i] b) : arithmeticInProof_190 m ≤ G^[i + 4] b :=
  hG.add_memInProof (hG.mulLeMax (hG.subalgebraBound (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.subalgebraBound (i := i + 1) (x := 2) (by norm_num))

private theorem mulLePow_93 (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.mulLeMax (mulLePow_19 hG hg) (hG.up hm (by omega))

private theorem powBoundInProof_1097 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    arithmeticInProof_239 g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.add_memInProof (hG.mulLeMax (hG.subalgebraBound (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.subalgebraBound (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.mulLeMax (mulLePow_93 hG hg hm) (hG.up (arithmeticPos hG hr hm) (by omega))
  exact hG.add_memInProof (hG.up h₃ (by omega)) hp

private theorem mulLePow_101 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * arithmeticInProof_239 g r m ≤ G^[i + 7] b :=
  hG.mulLeMax (hG.subalgebraBound (i := i + 4) (by norm_num)) (powBoundInProof_1097 hG hg hr hm)

private theorem inlInrLePow_3 {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : ArithmeticCarrier_9 g Γ r m) : inlInr_97 t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.subalgebraBound (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (finsuppBound hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.subalgebraBound (i := i + 5) (by norm_num)
  · show arithmeticInProof_226 r m ≤ G^[i + 7] b
    exact hG.up (powBoundInProof_966 hG hr hm) (by omega)
  · show 4 * arithmeticInProof_239 g r m ≤ G^[i + 7] b
    exact mulLePow_101 hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (mulLePow_93 hG hg hm)
    fin_cases j
    · show arithmeticInProof_190 m ≤ G^[i + 7] b
      exact hG.up (powBoundInProof_1319 hG hm) (by omega)
    · show arithmeticInProof_190 m + (e.1 + 1) * arithmeticInProof_226 r m ≤ G^[i + 7] b
      exact hG.up (hG.add_memInProof (hG.up (powBoundInProof_1319 hG hm) (by omega))
        (hG.mulLeMax he (hG.up (powBoundInProof_966 hG hr hm) (by omega)))) (by omega)
    · show arithmeticInProof_230 g r m e.1 ≤ G^[i + 7] b
      exact hG.coordLeWithZero (hG.coordLeWithZero (mulLePow_101 hG hg hr hm))

private theorem cardLePow_88 {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (ArithmeticCarrier_9 g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.cardLePow_4 (hG.subalgebraBound (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.cardLePow_4 (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.cardBound_20 (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.cardLePow_4 (mulLePow_93 hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.cardBound_20 (hG.up h₃ (by omega)) (hG.cardBound_20 hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.cardLePow_16 (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.cardLePow_16 (hG.cardLePow_40 (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.cardLePow_16 (hG.cardLePow_4 (hG.subalgebraBound (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (BranchCarrier g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.cardLePow_16 (cardLePow_34 hG hg) (hG.up h₂ (by omega))
  exact hG.cardLePow_16 (hG.up hA (by omega)) hB

end Size
theorem basisEqBase {G : ℕ → ℕ} (hG : ValuationCondition G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (mvPowerSeries_2 : Type) (_ : Fintype mvPowerSeries_2) (wt : mvPowerSeries_2 → ℕ) (valuePos_27 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → mvPowerSeries_2)
      (hEqInProof_3 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → mvPowerSeries_2) (hInfIdentity : ∀ j, wt (inf j) = 40)
      (β : DPosEtaTopIrredData ⟨g, hg, Γ, base, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩) (basis : BranchCarrier g → mvPowerSeries_2)
      (hBasisIdentity : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        BasisBranchData.LinearIndependentCondition ⟨⟨g, hg, Γ, base, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩, β, basis, hBasisIdentity⟩ ∧
        BasisBranchData.SizePolyCentreClassesData ⟨⟨g, hg, Γ, base, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩, β, basis, hBasisIdentity⟩
          (G^[i + 30] b) := by
  classical
  let σ : DepTauCardDepData := ⟨g, hg, Γ, base, ArithmeticCarrier_9 g Γ r m, inlInr_97, inlInrPos, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : DPosEtaTopIrredData σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := arithmeticInProof_239 g r m
      eta := .inr (.inr (.inr (.inl ())))
      hEtaEqMul := by change arithmeticInProof_226 r m + 1 = _; unfold arithmeticInProof_226; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      yEqZero_2 := fun _ _ => rfl
      finiteIndexInProof_3 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      hFiniteIndexEqMul := fun _ => rfl
      irredInProof_4 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      hTopEqMul := fun _ e => (addEqMul_29 e.2).2 }
  have aux : ∀ l, β.inlInf l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : BasisBranchData.SizePolyCentreClassesData ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (cardLePow_88 hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (inlInrLePow_3 hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (arithmeticPos hG hr hm') (by omega),
        hG.up (powBoundInProof_1097 hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.mvPowerSeries_2, σ.valuePosInf, σ.wt, σ.valuePos_27, σ.s, σ.hEqInProof_3, σ.inf, σ.hInfIdentity, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (addEqMul_29 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end Arithmetic.CurveReduction
