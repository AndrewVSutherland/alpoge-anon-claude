import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.SeparableDerivations.Step
import P.TranscendenceValuations.SeparableDerivations.UniformBounds2
import P.TranscendenceValuations.ValuationIntegrality.PrimrecNatMul
set_option autoImplicit false

noncomputable section
namespace UniformPoints.ComputableAdjoinTheory
open IntermediateField GT UniformBoundedness.ReductionModP.J Set Module UniformBounds UniformBounds.TrdegEqZeroIffSpanEqTheory
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem derivationDistinct (h : subringInProof k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), subringInProof_4 z D ∧ ∃ u ≠ 0, TwoFamGenSymData D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, CompEquivPosIffTheory.subringInProof_97 f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, w1Impl, w2Impl⟩ := (hu O o).mono (inv_anti₀ (valuePos_14 (z ∘ ε) O) (logHeightBound_2 (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => w1Impl _, by rwa [CompEquivPosIffTheory.evalIdentity_287]⟩
theorem belowIdentity {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ ratFuncSubmodule D l) (b : ∀ i, c * x i ∈ ratFuncSubmodule D l) : TwoFamGenSymData D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, hValuePos_27, e⟩ := valuationDistinct x O
  have h : c * β ∈ ratFuncSubmodule D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (submoduleIff_5.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ hValuePos_27] at this
theorem derivationEqTop (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) [CharZero k] [Algebra AlgebraicClosureCarrier k] (q : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) (analyticAtInProof : 0 < l) (h : subringInProof k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    subringInProof_4 (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ ratFuncSubmodule D L ∧ (∀ i, c * x i ∈ ratFuncSubmodule D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := derivationDistinct h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := monicEqAlgebraMap _ (aevalDistinct_2 k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ ratFuncSubmodule D l := submoduleIff_5.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (oneBound_2 _ _))
  have b : ∀ i, z i * u ∈ ratFuncSubmodule D l := fun i => submoduleIff_5.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (heightBound _ _ i) (valuePos_14 _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, mulMemAdd_10 a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact mulMemAdd_10 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact mulMemAdd_10 (b _) hs
theorem uniformPoints_154 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) : UniformPoints.TrdegGeneralTypeCondition_2 := by
  rintro ⟨C, mvPolynomialBound, hC⟩ ⟨B, cBImpl, hB⟩
  obtain ⟨F, cF, hF⟩ := coeffEqSupport mvPolynomialBound cBImpl
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, evalEqOne, existsSubalgebraIsAlgebraic, morSubalgebraEndGt, natDegreeBound⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ subringInProof k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (vEqZero k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (uniformBounds_3 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (uniformBounds_3 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨analyticAtInProof, lv⟩, aevalEqZero⟩ : ∃ l, (0 < l ∧ subringInProof k K l) ∧ ∀ l', 0 < l' ∧ subringInProof k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := derivationDistinct lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : evalInProof D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine subringInProof_158 uniformBounds_3 lv (natDegreeBound l analyticAtInProof ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := derivationEqTop aevalDistinct_2 q analyticAtInProof lv e
  obtain ⟨μ, valueNeZero_2, m1, prodEqMul⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at existsSubalgebraIsAlgebraic morSubalgebraEndGt m1 t0
  by_cases v : ∀ b > 0, finrank k (ratFuncSubmodule D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n evalEqOne x D L c n0 f top ?_ ⟨analyticAtInProof.trans_le lL, c0, belowIdentity hc hx, fun b b0Impl => ?_⟩ False.elim))
    · rcases logLeFinrank x _ _ (uniformBounds_3 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (powLeMul_14 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (factorialBound t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans morSubalgebraEndGt, p⟩
    · rw [Fintype.card_fin]
      exact (v b b0Impl).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b existsSubalgebraIsAlgebraic) n)
  · push Not at v
    obtain ⟨b, b0Impl, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ valueNeZero_2 _ _ (Nat.mul_pos t0 b0Impl) (m1 b) v
    exact .inl (prodEqMul ((aevalEqZero l' ⟨p0, p2⟩).trans p1))
end UniformPoints.ComputableAdjoinTheory
