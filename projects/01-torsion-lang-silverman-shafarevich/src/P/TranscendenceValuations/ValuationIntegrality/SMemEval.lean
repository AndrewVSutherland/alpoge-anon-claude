import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.UncountableBaseFields.VanishingIdealIff
set_option autoImplicit false

namespace UniformPoints.PowLePowRightValuationTheory
open IntermediateField Set UniformBounds
open ValuationHeightToolkit (Over valueGroupInProof)
open Fintype (card)
open UniformBoundedness.ReductionModP.J (evalInProof)

theorem cardBound_37 (uniformPoints_3 : UniformPoints.SubringSpanBoundCondition) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) (uniformBounds : UniformBounds.UpdateSubringCondition) (fix : UniformPoints.CharZeroIsAlgClosedCondition) (s e B C : ℕ)
    (tb : (fun s B : ℕ => DerivationSubringCondition fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → ValuationSubmonoidCondition k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.aevalIdentity_2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, RangeIsAlgClosedCondition k x σ O b → O.valuation φ * valueGroupInProof O (U j) ^ J ≤ valueGroupInProof O (U i) ^ J * ht x O ^ g) (B + s) C)
    (gam : (fun s e : ℕ => IsTranscendenceBasisSubringCondition s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, RangeIsAlgClosedCondition k x σ O b → (SubringUnivCondition k O fun a => x (J a) / x b) → IooCarrierCondition O π → singleIdentityLeD D (l * (2 * s + 1)) O π ∨
  ∃ g, TwoFamGenSymData D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (evalInProof D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => IsTranscendenceBasisSubringCondition s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.aevalIdentity_2 k U = submoduleInProof_153 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.aevalIdentity_2 k x ^ B) (s + 4 * s * e) B) :
    IsTranscendenceBasisSubringCondition s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity cl ne M hM x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm
  have idealIdentity := gam k K fg σ z D isHomogeneousIdentity cl ne M hM x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm
  have fx := fix s k K fg σ z D isHomogeneousIdentity cl ne M hM x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm
  beta_reduce at idealIdentity fx ⊢
  have evalEqOne := (cardLeM isHomogeneousIdentity.tb top).trans hM
  have r' : ∀ t, s ≤ t → ValuationSubmonoidCondition k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → ValuationSubringRelativeInequality D t x := fun t h m a => (normedFieldEqNorm m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (oneBound_2 x O) h)⟩
  have em := emb k K fg σ z D isHomogeneousIdentity cl ne M (hM.trans le_self_add) x l u x1 top smImpl (r' _ le_self_add)
    ⟨existsAnalyticAtMulPos.1, existsAnalyticAtMulPos.2.1, existsAnalyticAtMulPos.2.2.1, fun b h => (existsAnalyticAtMulPos.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ castAddEqEval U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, ijImpl, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
    obtain ⟨g, g0Impl, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine g0Impl ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (submoduleIff_5.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (castAddEqEval i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact finrankEqSubmodule x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨φ, toOverBaseChange, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, efImpl⟩ := (uniformPoints_3 k K fg σ z D isHomogeneousIdentity _ x top cl x1 smImpl).1 O b pd
    refine (idealIdentity (j + 1) j.1.succ_pos (by omega) O b J π pd efImpl un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨b0Impl, boundedDegreeRename_2, t, o, d, -⟩ := pd
    have comapInProof := (uniformBounds k K fg σ O t o d).1
    obtain ⟨finsuppStrictBound, a', -⟩ := uniformPoints_11 k K fg σ z D isHomogeneousIdentity O _ comapInProof.2 efImpl
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, boundedDegreeRename_2 a⟩, div_mul_cancel₀ _ b0Impl⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (heightLogHeight (by simpa only [e1, map_one] using hx a₀) hx) (heightBound x O b)
    have hu := (a' _ _ _).1 (existsAnalyticAtMulPos.2.2.1 O comapInProof)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine finiteDimensionalNeIsIntegral (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) b0Impl finsuppStrictBound (castAddEqEval i) (by rw [← e1]; exact boundedDegreeRename_2 a₀) (boundedDegreeRename_2 a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (aevalEqSpan (p := ψ j) (U := U j) comapInProof.2 (fun a => ?_) ((hU j).ge (submoduleIff_5.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuationBound_24 O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (submoduleIff_5.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O comapInProof)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero toOverBaseChange (pow_ne_zero (l * (g + 1)) (div_ne_zero (castAddEqEval j) (castAddEqEval i)))) (pow_ne_zero ((δ + 1) * (g + 1)) existsAnalyticAtMulPos.2.1)
  exact isHomogeneousIdentity.tb.1.transcendental ne.some (vanishingIdealIff top x1 h0 al _)

theorem sMemEval (uniformPoints_3 : UniformPoints.SubringSpanBoundCondition) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) (uniformBounds : UniformBounds.UpdateSubringCondition) (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) : UniformPoints.SubmoduleSizeNumberFieldCondition := by
  rintro ⟨gam_2, idealMvPolynomial_4, tb⟩ ⟨cG, morMvPolynomialGt, gam⟩ ⟨subalgebraMatrixOfReal, pE, emb⟩ fix
  have ad := fun f g a b => ((matrixInProof_23 f g).2 a b).1
  have mu := fun f g a b => ((matrixInProof_23 f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (idealMvPolynomial_4.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) morMvPolynomialGt))) i0)) (.const 1)) (mu _ _ (.const 2) morMvPolynomialGt), 
    fun s => cardBound_37 uniformPoints_3 uniformPoints_11 uniformBounds fix s _ _ _ (tb _) (gam s) (emb _)⟩

end UniformPoints.PowLePowRightValuationTheory
