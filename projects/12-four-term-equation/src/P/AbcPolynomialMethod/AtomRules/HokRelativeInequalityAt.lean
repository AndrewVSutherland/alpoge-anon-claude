import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open scoped NNReal

namespace ForallMemMapMemToListTheory

variable {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ}

theorem oneBound_132 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem singleDep (β β' : G.FamElimInrDepNilData T.dep) : (Pi.single β (1 : ℝ≥0) : G.FamElimInrDepNilData T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeInProof
  · simp
  · simp [hNeInProof]

theorem rangeIdentity (h : T.ArithmeticBoundConditionCondition) (l : T.ι) : ∃ β : G.FamElimInrDepNilData T.dep, G.FamElimInrDepNilData.submatrixIdentity β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem cardBound_46 (h : T.ArithmeticBoundConditionCondition) : Fintype.card (G.FamElimInrDepNilData T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.FamElimInrDepNilData T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.FamElimInrDepNilData T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem depLePow (h : T.ArithmeticBoundConditionCondition) (U : Finset T.ι) : G.eighthPowerGapRatio T.dep U ≤ T.k ^ 2 := by
  unfold G.eighthPowerGapRatio
  exact (Finset.card_le_univ _).trans (cardBound_46 h)

theorem logBound_2 (h : OrderReductionHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem cardLePow_6 (h : OrderReductionHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := logBound_2 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem powBoundInProof_1506 (h : OrderReductionHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBound_2 h
  have h3 := cardLePow_6 h
  have hA := h.A
  have hA0Impl := s.cartanMatrixPosDef
  rw [abs_le]; constructor <;> linarith

theorem addLePow_205 (h : OrderReductionHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBound_2 h
  have h3 := cardLePow_6 h
  have hA := h.A
  have hA0Impl := s.cartanMatrixPosDef
  have hMulEqMulLeMulOfNonnegRight_3 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.valuePos_7.le
  have hN := h.N
  have hMulEqMulPos_16 : 0 < s.ε * s.N := mul_pos s.ε_pos s.valuePos_7
  rw [abs_le]; constructor <;> linarith

theorem mulLePow_121 (h : OrderReductionHypotheses T s m) {γ : ℝ} (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBound_2 h
  have h3 := cardLePow_6 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hValueNonneg_24 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hValueNonneg_24 s.valuePos_7.le
  rw [abs_le]; constructor <;> linarith

theorem depLogBound (h : OrderReductionHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.eighthPowerGapRatio T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBound_2 h
  have h3 := cardLePow_6 h
  have hnb : (G.eighthPowerGapRatio T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.eighthPowerGapRatio T.dep U ≤ m ^ 2 := (depLePow h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0Impl := s.cartanMatrixPosDef
  have hDepEqMulLeMul : (G.eighthPowerGapRatio T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0Impl.le (sq_nonneg _)
  have toIntegerInProof : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepEqMulNonneg : 0 ≤ (G.eighthPowerGapRatio T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0Impl.le
  have hNBound_7 : θ * s.N ≤ θ := mul_le_of_le_one_right hValuePos_26 h.N
  have hMulEqMulNonneg_70 : 0 ≤ θ * s.N := mul_nonneg hValuePos_26 s.valuePos_7.le
  rw [abs_le]; constructor <;> linarith

theorem relativeInequalityAtIntegral (h : OrderReductionHypotheses T s m) (β : G.FamElimInrDepNilData T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeInequalityAt.SubringLamCondition T m (G.UltrafilterTendstoAtTopRepData.integralIdentity (V := Pt T) T.dep β α) ∧ RelativeInequalityAt.DistCondition T (G.UltrafilterTendstoAtTopRepData.integralIdentity (V := Pt T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold RelativeInequalityAt.SubringLamCondition
  refine ⟨fun β' => ⟨singleDep β β', singleDep β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.FamElimInrDepNilData T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact oneBound_132

theorem relativeInequalityAtSingle (h : OrderReductionHypotheses T s m) (β : G.FamElimInrDepNilData T.dep) :
    RelativeInequalityAt.SubringLamCondition T m (⟨0, 0, Pi.single β 1, 0⟩ : RelativeInequalityAt T) ∧ RelativeInequalityAt.DistCondition T (⟨0, 0, Pi.single β 1, 0⟩ : RelativeInequalityAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeInequalityAt.SubringLamCondition
  refine ⟨fun β' => ⟨zero_le_one, singleDep β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.FamElimInrDepNilData T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact oneBound_132
  · have := cardLePow_6 h
    have := logBound_2 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem relativeInequalityAt_28 (h : OrderReductionHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hScIdentity_4 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeInequalityAt.SubringLamCondition T m (G.UltrafilterTendstoAtTopRepData.aevalEqRange (V := Pt T) T.dep s ω γ) ∧ RelativeInequalityAt.DistCondition T (G.UltrafilterTendstoAtTopRepData.aevalEqRange (V := Pt T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeInequalityAt.SubringLamCondition
  obtain ⟨l, hl⟩ := hScIdentity_4
  obtain ⟨β, hβ⟩ := rangeIdentity h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.FamElimInrDepNilData.submatrixIdentity β)
  rw [hβ]
  exact hl

theorem relativeInequalityAt_27 (h : OrderReductionHypotheses T s m) {y : Pt T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    RelativeInequalityAt.SubringLamCondition T m (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget (V := Pt T) T.dep s y U θ) := by
  unfold RelativeInequalityAt.SubringLamCondition
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := rangeIdentity h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, depLogBound h U hValuePos_26 (hθ.trans hk), hy⟩
  · show (if G.FamElimInrDepNilData.submatrixIdentity β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.FamElimInrDepNilData.submatrixIdentity β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact oneBound_132

theorem depInProof_64 (h : OrderReductionHypotheses T s m) :
    (G.UltrafilterTendstoAtTopRepData.M (V := Pt T) T.dep s).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a) := by
  have hDepIdentity_5 : ∀ β, (G.UltrafilterTendstoAtTopRepData.depInProof_7 (V := Pt T) T.dep s β).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a) :=
    fun β => ⟨relativeInequalityAtIntegral h β (powBoundInProof_1506 h), relativeInequalityAtSingle h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := rangeIdentity h.wf l
  have hNeInProof : (Finset.univ : Finset (G.FamElimInrDepNilData T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · rename_i he
    exact absurd he hNeInProof
  · exact (submoduleInProof_6.submoduleIffForAllData ..).2 ⟨hDepIdentity_5 _, List.forall_mem_map.2 fun β _ => hDepIdentity_5 β⟩

theorem depInProof_57 (h : OrderReductionHypotheses T s m) :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries (V := Pt T) T.dep s).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨depInProof_64 h, (submoduleInProof_6.forAllData ..).2 ⟨relativeInequalityAt_28 h (fun _ => le_rfl) ⟨l, oneBound_132⟩
    (mulLePow_121 h zero_le_one (logBound_2 h)), List.forall_mem_map.2 fun β _ => relativeInequalityAtIntegral h β (addLePow_205 h)⟩⟩

end ForallMemMapMemToListTheory

open ForallMemMapMemToListTheory

theorem depInProof_43 : ArithmeticOrderReductionHypotheses_5 := fun _ _ _ h => ⟨depInProof_64 h, depInProof_57 h⟩

theorem relativeInequalityAtDistCondition : ArithmeticOrderReductionHypotheses_4 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : RelativeInequalityAt T, RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a → RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine submoduleInProof_6.ForAllDataInProof.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hDecIdentity : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨submoduleInProof_6.ForAllDataInProof.mono hfix (depInProof_64 h), ⟨relativeInequalityAt_27 h hDecIdentity.1.1 hDecIdentity.1.2.1 hDecIdentity.1.2.2 (fun _ => hDecIdentity.2), rfl⟩⟩,
      submoduleInProof_6.ForAllDataInProof.mono hfix (depInProof_57 h)⟩
  | c ω γ =>
    have hDecIdentity : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨submoduleInProof_6.ForAllDataInProof.mono hfix (depInProof_64 h), hfix _ (relativeInequalityAt_28 h hDecIdentity.1 hDecIdentity.2.1
      (mulLePow_121 h hDecIdentity.2.2.1 (hDecIdentity.2.2.2.trans hk)))⟩, submoduleInProof_6.ForAllDataInProof.mono hfix (depInProof_57 h)⟩

theorem hokRelativeInequalityAt : ArithmeticOrderReductionHypotheses_6 := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : RelativeInequalityAt T, RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a → RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨submoduleInProof_6.ForAllDataInProof.mono hfix (depInProof_64 h),
    ⟨relativeInequalityAt_27 h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, submoduleInProof_6.ForAllDataInProof.mono hfix (depInProof_57 h)⟩

end Arithmetic.E.AtomRulesTheory
