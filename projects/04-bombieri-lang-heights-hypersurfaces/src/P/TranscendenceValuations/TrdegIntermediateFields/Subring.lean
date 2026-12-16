import P.TranscendenceValuations.TrdegIntermediateFields.VanishingIdealIff
import P.TranscendenceValuations.TrdegIntermediateFields.ZpowLeZpowRightOfLeOneOfNotNot
import P.TranscendenceValuations.TrdegIntermediateFields.MBound
set_option autoImplicit false

namespace UniformPoints.PowLePowRightValuationTheory.C
open UniformBounds Set IntermediateField Filter
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {π a : K}

theorem valuationEqPow_2 (d : IsDiscreteValuationRing O) (m : a ∈ O) (a0 : a ≠ 0) : ∃ n : ℕ, ∀ π, IooCarrierCondition O π → O.valuation a = O.valuation π ^ n := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : ∀ c ∈ O, c ≠ 0 → ∃ n : ℕ, O.valuation c = O.valuation ϖ ^ n := fun c m c0 => by
    obtain ⟨n, u, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨c, m⟩) (fun z => c0 (congrArg Subtype.val z)) i
    exact ⟨n, by rw [show c = (u : O) * (ϖ : K) ^ n from congrArg Subtype.val q, map_mul, map_pow, O.valuation_unit, one_mul]⟩
  refine (e a m a0).imp fun n q π u => q.trans (congrArg (· ^ n) (le_antisymm (u.2.2 _ ((O.valuation_lt_one_iff ϖ).1 i.not_isUnit)) ?_))
  obtain ⟨r, w⟩ := e π ((O.valuation_le_one_iff π).1 u.2.1.le) u.1
  exact w.trans_le (pow_le_of_le_one zero_le (O.valuation_le_one ϖ) fun z => u.2.1.ne (by rw [w, z, pow_zero]))
theorem valuationBound_56 (d : IsDiscreteValuationRing O) (u : IooCarrierCondition O π) (m : a ∈ O) (a0 : a ≠ 0) (n : ℕ) :
    (O.valuation a ≤ O.valuation π ^ n → n ≤ sSup {e | ∀ π, IooCarrierCondition O π → O.valuation a ≤ O.valuation π ^ e}) ∧
      (O.valuation π ^ n ≤ O.valuation a → sSup {e | ∀ π, IooCarrierCondition O π → O.valuation a ≤ O.valuation π ^ e} ≤ n) := by
  obtain ⟨r, q⟩ := valuationEqPow_2 d m a0
  rw [ProdLeOneLinearOrderedCommGroupTheory.P.valuationEqN u (q π u), q π u]
  exact ⟨(pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1, (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1⟩
theorem padicIntDistinct {m μ w : ℕ} (h : 0 < μ) (l : μ ≤ w) (N : ℕ) : N * m ≤ m ⌈/⌉ μ * (N * w) := by
  rw [mul_left_comm, mul_comm _ w]
  exact Nat.mul_le_mul_left N ((le_smul_ceilDiv h).trans (Nat.mul_le_mul_right _ l))
theorem overEqLift {g c : K} {m r : ℕ} (l : r ≤ m) (p : π ≠ 0) (h : (g * π ^ (m - r) * c) ^ 1 / π ^ m ∈ O) : O.valuation (g * c) ≤ O.valuation π ^ r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← map_pow, ← ValueGroupValuationLeOneIffTheory.W.natDegreeBound (pow_ne_zero _ p)]
  convert h using 1
  rw [Nat.add_sub_cancel_left]
  field_simp
  ring
variable [CharZero k]
theorem valuationSubringValuation (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (existsMvPolynomialTotalDegree : IsIntegralComapCondition) (fg : IntermediateFieldCharZeroCondition k K) {W : Set K} (f : W.Finite) (a0 : a ≠ 0) :
    {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ ∀ j ≠ i, u j ∈ W}.Finite := by
  refine ((Finite.pi' fun _ : σ => f.insert a).biUnion fun y _ => finite_iUnion fun i : σ => (?_ : {O | IsTranscendenceBasisValuation k O y i}.Finite)).subset ?_
  · refine (eq_empty_or_nonempty {O | IsTranscendenceBasisValuation k O y i}).elim (fun e => finite_empty.subset e.le) fun ⟨O, d⟩ => ?_
    obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero k K fg σ y d.1).1
    have := isHomogeneousIdentity.fin
    exact finite_of_encard_le_coe (PowLePowRightOfLeOneOptTheory.W.logLeFinrank fun O d => (existsMvPolynomialTotalDegree k K fg σ O y i d).1.imp fun _ h => h.2)
  · rintro O ⟨l, u, i, d, m⟩
    obtain ⟨comapInProof, valuationSubringInProof_7, -⟩ := uniformBounds k K fg σ O u i d
    exact mem_biUnion (x := Function.update u i a) ((Function.forall_update_iff u fun _ c => c ∈ insert a W).2 ⟨.inl rfl, fun j n => .inr (m j n)⟩)
      (mem_iUnion.2 ⟨i, ValueGroupValuationLeOneIffTheory.W.valuationEqOne_6 comapInProof.2 d.1 valuationSubringInProof_7 d.2.2 a0 l⟩)
theorem logHeightBound (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (existsMvPolynomialTotalDegree : IsIntegralComapCondition) (fg : IntermediateFieldCharZeroCondition k K) {W : Set K} (f : W.Finite) : ∃ N ≠ 0, ∀ a ∈ W, a ≠ 0 → ∀ (O : ValuationSubring K) (u : σ → K) i π,
    IsTranscendenceBasisValuation k O u i → (∀ j ≠ i, u j ∈ W) → IooCarrierCondition O π → O.valuation π ^ N ≤ O.valuation a := by
  obtain ⟨N, n, h⟩ := ((eventually_ne_atTop 0).and ((eventually_all_finite (f.subset (sep_subset W (· ≠ 0)))).2 fun a m =>
    (eventually_all_finite (valuationSubringValuation (σ := σ) vEqZero uniformBounds existsMvPolynomialTotalDegree fg f m.2)).2 fun O ⟨l, u, i, d, _⟩ => (valuationEqPow_2 (uniformBounds k K fg σ O u i d).1.1 ((O.valuation_le_one_iff a).1 l.le) m.2).elim
      fun r q => (eventually_ge_atTop r).mono fun N le π (u : IooCarrierCondition O π) => (pow_le_pow_of_le_one zero_le u.2.1.le le).trans_eq (q π u).symm)).exists
  exact ⟨N, n, fun a m a0 O u i π d w un => (lt_or_ge (O.valuation a) 1).elim (fun l => h a ⟨m, a0⟩ O ⟨l, u, i, d, w⟩ π un) (pow_le_one₀ zero_le un.2.1.le).trans⟩
theorem monicEqAlgebraMap {z : σ → K} {D : σ → Derivation k K K} (isHomogeneousIdentity : subringInProof_4 z D) : ∃ θ, adjoin k (insert θ (range z)) = ⊤ := by
  have := isHomogeneousIdentity.fin
  have := isHomogeneousIdentity.totalDegreeEqAeval_2
  refine (Field.exists_primitive_element (adjoin k (range z)) K).imp fun θ e => ?_
  rw [← union_singleton, ← adjoin_adjoin_left, e, restrictScalars_top]
omit [CharZero k] in
theorem subringInProof_255 {τ : Type} [Fintype τ] [DecidableEq τ] {z : σ → K} {D : σ → Derivation k K K} (isHomogeneousIdentity : subringInProof_4 z D) (e : τ ≃ σ) : subringInProof_4 (z ∘ e) (D ∘ e) :=
  ⟨isHomogeneousIdentity.fg, isHomogeneousIdentity.tb.comp_equiv e, fun a b => (isHomogeneousIdentity.dual _ _).trans (if_congr e.apply_eq_iff_eq rfl rfl)⟩

end UniformPoints.PowLePowRightValuationTheory.C
