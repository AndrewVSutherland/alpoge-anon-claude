import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.OneApplyLeOneValuationSubring
set_option autoImplicit false

noncomputable section
namespace UniformPoints.NsmulOneIsEquivValuationValuationTheory.C
open Polynomial WithZero UniformBounds UniformPoints.C Set

theorem valueNeZero_48 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) : UniformPoints.C.ValuationSubringInsertCondition := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E subringInProof_8 g submoduleZMod μ
  have rr := fun m => ((uniformPoints_9 k K subringInProof_8.fg σ z D subringInProof_8).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ submoduleInProof_30 D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ submoduleInProof_184 D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, i1Impl, i2Impl, i3Impl⟩ := degreeOfLeN g subringInProof_8 submoduleZMod
  have isIntegralZMod : I y = exp 1 := by simpa using i3Impl 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have isIntegrallyClosedMvPolynomial : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, isIntegralZMod, ← exp_nsmul, nsmul_one]
  have i4Impl : I y⁻¹ = exp (-1) := by rw [map_inv₀, isIntegralZMod, exp_neg]
  refine ⟨{O | RelativeInequalityAtValuation_2 E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ submoduleInProof_184 D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨i1Impl, fun O h => h.1⟩,
    ⟨inv_ne_zero (y0Impl subringInProof_8 submoduleZMod), q.lt_one_iff_lt_one.1 (by rw [i4Impl, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((valuationLtOne_10 (q.lt_one_iff_lt_one.2 l)).trans i4Impl.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (isIntegrallyClosedMvPolynomial f c).2 (sp I _ c i1Impl.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [i3Impl s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g subringInProof_8 submoduleZMod (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have natDegreeBound : ∀ P (u : σ → K) i, IsTranscendenceBasisValuation k P u i → IooCarrierCondition P (u i) → ∀ a π, IooCarrierCondition P π → BoundedByJacobianPower D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := coneImpl g subringInProof_8 submoduleZMod vEqZero uniformBounds d n (μ P)
    have comapInProof := (uniformBounds k K subringInProof_8.fg σ P u i d).1
    have t : ∀ s a π, IooCarrierCondition P π → (BoundedByJacobianPower D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(uniformBounds_2 k K subringInProof_8.fg σ z D subringInProof_8 P comapInProof).2.1 u i _ _ _ d n, one_mul, ← map_pow, submoduleExpSym s a π r]
    exact (t _ a π r).2 ((w2Impl p a).trans (h _ ⟨w1Impl, fun c => sp W 1 c w1Impl.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P comapInProof _ n)⟩))
  rw [aevalEqSupport]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (i2Impl p a).trans ((isIntegrallyClosedMvPolynomial _ c).1 l)
    rw [i3Impl _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases valuationIff k K subringInProof_8.fg σ z D subringInProof_8 P d with e | ⟨u, i, e, n⟩
  swap
  · exact natDegreeBound P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [mvPolynomialEqZero_2, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w w1Impl w2Impl using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (w2Impl j).elim (· ▸ this) (· ▸ inv_mem this))
    have := subringInProof_8.fin
    refine ht2Impl k K subringInProof_8.fg σ z D subringInProof_8 (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using w1Impl)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := uniformBounds k K subringInProof_8.fg σ O u i t
    have := natDegreeBound O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [mvPolynomialEqZero_2, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end UniformPoints.NsmulOneIsEquivValuationValuationTheory.C
