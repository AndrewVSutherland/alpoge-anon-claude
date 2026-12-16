import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.VanishingIdealIff
import P.TranscendenceValuations.UncountableBaseFields.IdealMvPolynomial
set_option autoImplicit false

namespace UniformPoints.TowLtSuccSelfTheory.W
open IntermediateField Set UniformBounds PowLePowRightValuationTheory
open UniformPoints.W (RelativeInequalityAtElimCondition Bd)
open ValuationHeightToolkit (Over valueGroupInProof)
open Fintype (card)
open UniformBoundedness.ReductionModP.J (evalInProof)

theorem cardBound_37 (fixedFieldMemIcc : UniformPoints.W.NumberFieldSubmoduleCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (fix : UniformPoints.W.CharZeroIsAlgClosedCondition) (s e B C : ℕ)
    (tb : (fun s B : ℕ => DerivationSubringCondition fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → ValuationSubmonoidCondition k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.aevalIdentity_2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, RangeIsAlgClosedCondition k x σ O b → O.valuation φ * valueGroupInProof O (U j) ^ J ≤ valueGroupInProof O (U i) ^ J * ht x O ^ g) (B + s) C)
    (gam : (fun s e : ℕ => UniformPoints.W.IsTranscendenceBasisSubringCondition s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, RelativeInequalityAtElimCondition k x O b J → IooCarrierCondition O π → singleIdentityLeD D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((SubringUnivCondition k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, TwoFamGenSymData D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * evalInProof D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => UniformPoints.W.IsTranscendenceBasisSubringCondition s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.aevalIdentity_2 k U = submoduleInProof_153 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.aevalIdentity_2 k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : UniformPoints.W.IsTranscendenceBasisSubringCondition s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity cl submoduleInProof_54 ne M hM x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm
  have idealIdentity := gam k K fg σ z D isHomogeneousIdentity cl submoduleInProof_54 ne M hM x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm
  have fx := fix s k K fg σ z D isHomogeneousIdentity cl submoduleInProof_54 ne M hM x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm
  beta_reduce at idealIdentity fx ⊢
  have evalEqOne := (cardLeM isHomogeneousIdentity.tb top).trans hM
  have r' : ∀ t, s ≤ t → ValuationSubmonoidCondition k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → ValuationSubringRelativeInequality D t x := fun t h m a => (normedFieldEqNorm m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (oneBound_2 x O) h)⟩
  have em := emb k K fg σ z D isHomogeneousIdentity cl submoduleInProof_54 ne M (hM.trans le_self_add) x l u x1 top smImpl (r' _ le_self_add)
    ⟨existsAnalyticAtMulPos.1, existsAnalyticAtMulPos.2.1, existsAnalyticAtMulPos.2.2.1, fun b h => (existsAnalyticAtMulPos.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl submoduleInProof_54 M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ castAddEqEval U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => padicIntIffValuation (fixedFieldMemIcc k K fg σ z D isHomogeneousIdentity _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := logPos_2 (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) evalEqOne)) (Nat.mul_le_mul_right _ evalEqOne))
    fun i q => idealMvPolynomial_2 D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ UniformBounds.aevalIdentity_2 k x ^ (B + s) := fun i => ⟨fun q => by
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
  obtain ⟨i, j, ijImpl, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace ijImpl := f.strictMono ijImpl
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf ijImpl hg
  obtain ⟨φ, toOverBaseChange, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (idealIdentity (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, tendstoGtAtTop, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨b0Impl, boundedDegreeRename_2, t, o, d, -⟩ := pd
    obtain ⟨comapInProof, -, -, up, -⟩ := uniformBounds k K fg σ O t o d
    have a' := fun m g γ => (uniformBounds_2 k K fg σ z D isHomogeneousIdentity O comapInProof).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have elimInr_5 := (uniformBounds k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' elimInr_5
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, boundedDegreeRename_2 a⟩, div_mul_cancel₀ _ b0Impl⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (heightLogHeight (by simpa only [e1, map_one] using hx a₀) hx) (heightBound x O b)
    have hu := (a' _ _ _).1 (existsAnalyticAtMulPos.2.2.1 O comapInProof)
    beta_reduce at hu
    have finsuppStrictBound : evalInProof D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow existsAnalyticAtMulPos.1.ne', mul_zero] at hu
      exact existsAnalyticAtMulPos.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := starIdentity (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un elimInr_5
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (evalInProof D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (submoduleIff_5.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O comapInProof)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (aevalEqSpan (p := ψ j) (U := U j) comapInProof.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuationBound_24 O _ _)) ((hU j).ge (submoduleIff_5.2 g1)))⟩ fun ρ p => by
      rcases go with efImpl | ⟨sub, o', ddImpl⟩
      · exact absurd (p.trans_eq (tendstoGtAtTop efImpl)) ρ.not_lt_zero
      · choose J' hJImpl using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show IsTranscendenceBasisValuation k O (x ∘ J') o' from (funext hJImpl : x ∘ J' = _) ▸ ddImpl)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact finiteDimensionalNeIsIntegral b0Impl finsuppStrictBound (mul_ne_zero (castAddEqEval i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact boundedDegreeRename_2 a₀) (boundedDegreeRename_2 a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero toOverBaseChange (pow_ne_zero (l * (g + 1)) (div_ne_zero (castAddEqEval j) (castAddEqEval i)))) (pow_ne_zero ((δ + 1) * (g + 1)) existsAnalyticAtMulPos.2.1)
  exact isHomogeneousIdentity.tb.1.transcendental ne.some (vanishingIdealIff top x1 h0 al _)

theorem sMemEval (tb : UniformPoints.W.IsAlgClosedRangeCondition) (gam : UniformPoints.W.CardValuationCondition) (emb : UniformPoints.W.IsAlgClosedAlgCondition) (fix : UniformPoints.W.CharZeroIsAlgClosedCondition) (fixedFieldMemIcc : UniformPoints.W.NumberFieldSubmoduleCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) : UniformPoints.W.SubringPullCondition := by
  obtain ⟨gam_2, idealMvPolynomial_4, tb⟩ := tb
  obtain ⟨cG, morMvPolynomialGt, gam⟩ := gam
  obtain ⟨subalgebraMatrixOfReal, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => cardBound_37 fixedFieldMemIcc uniformBounds_2 uniformBounds fix s _ _ _ (tb _) (gam s) (emb _) rfl⟩
  have e : Bd 7 10000 s (cG s) := Bd.mono (morMvPolynomialGt s)
  have a : Bd 7 10010 s (s + 4 * s * cG s) := .add .subInProof_2 (.mul (.mul .ackBound .subInProof_2) e.mono)
  have b : Bd 7 20020 s (subalgebraMatrixOfReal (s + 4 * s * cG s) + s) := .add (Bd.eNNRealIdentity (pE _) a).mono .subInProof_2
  have c : Bd 7 100020020 s (gam_2 (subalgebraMatrixOfReal (s + 4 * s * cG s) + s)) := (Bd.eNNRealIdentity (idealMvPolynomial_4 _) b).mono
  have n : Bd 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .ackBound (.mul (.pow .subInProof_2 .subInProof_2) (.mul .subInProof_2 (.mul .subInProof_2 (.mul e.mono (.succImpl (.mul .ackBound .subInProof_2))))))
  exact Bd.mono (j := 100020030) (.add (.succImpl (.mul n.mono c.mono)) (.mul .ackBound e.mono))

end UniformPoints.TowLtSuccSelfTheory.W
