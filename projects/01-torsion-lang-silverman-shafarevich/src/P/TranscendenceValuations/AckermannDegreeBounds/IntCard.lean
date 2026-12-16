import P.TranscendenceValuations.AckermannDegreeBounds.IntCompElim
import P.TranscendenceValuations.AckermannDegreeBounds.OptionSubtypeNeSymmSelfOptionSubtypeNe
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
theorem natAbsBound_2 (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (η : Fin N → Ω) (O : ValuationSubring Ω) (hO : Over AlgebraicClosureCarrier O) (r : Ω) (B : O.ValueGroup)
    (h : ∀ i, O.valuation (r * Φ.eNNRealIdentity (mvPolynomialIsHomogeneous_2 η) i) ≤ B) (s : Fin N) {j : ℕ} (hj : j ≤ Φ.d) : O.valuation (r * η s ^ j) ≤ B := by
  obtain ⟨m, q, q1Impl, q2Impl⟩ := FunctionFieldHeights.natDegreeEqZMod Φ.F Φ.d Φ.hom Φ.hYEqZero
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (mvPolynomialIsHomogeneous_2 η i)
  change valueGroupInProof O (mvPolynomialIsHomogeneous_2 η) = _ at e
  have M1Impl : 1 ≤ valueGroupInProof O (mvPolynomialIsHomogeneous_2 η) := (map_one O.valuation).ge.trans (valuationBound_24 O (mvPolynomialIsHomogeneous_2 η) 0)
  have k : O.valuation (r * aeval (mvPolynomialIsHomogeneous_2 η) (∑ l, q i l * Φ.F l)) ≤ valueGroupInProof O (mvPolynomialIsHomogeneous_2 η) ^ m * B := by
    rw [map_sum, Finset.mul_sum]
    refine O.valuation.map_sum_le fun l _ => ?_
    rw [map_mul (aeval _), mul_left_comm, map_mul]
    exact mul_le_mul' ((aevalInProof_15 _ (q1Impl i l).totalDegree_le O hO).trans_eq (by rw [max_eq_right M1Impl])) (h l)
  rw [q2Impl, map_pow, aeval_X, map_mul, map_pow, ← e, pow_add, mul_left_comm] at k
  rw [map_mul, map_pow]
  exact (mul_le_mul' le_rfl ((pow_le_pow_left' (valuationBound_24 O (mvPolynomialIsHomogeneous_2 η) s.succ) j).trans (pow_le_pow_right' M1Impl hj))).trans
    (le_of_mul_le_mul_left k (pow_pos (zero_lt_one.trans_le M1Impl) m))
theorem dLeAdjoin {κ : Type} [Field κ] [Algebra κ Ω] {x y u : Ω} (hx : Transcendental κ x) (hy : y ≠ 0) {d : ℕ}
    (h : ∀ O : ValuationSubring Ω, Over κ O → ∀ j ≤ d, O.valuation (y * x ^ j) ≤ max 1 (O.valuation u)) :
    d ≤ (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) := by
  obtain ⟨c, hc⟩ := rankLeAdjoin (k := κ) ![u] (fun j : Fin (d + 1) => y * x ^ (j : ℕ)) fun O hO =>
    Finset.sup_le fun j _ => (h O hO j j.is_le).trans (max_le_max le_rfl (valuationBound_24 O ![u] 0))
  generalize (adjoin κ (range ![u])).relfinrank (adjoin κ (range ![u] ∪ range fun j : Fin (d + 1) => y * x ^ (j : ℕ))) = Δ at hc ⊢
  have li : LinearIndependent κ fun n : ℕ => x ^ n := by
    simpa [Function.comp_def] using (Polynomial.basisMonomials κ).linearIndependent.map' (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))
  have key : ∀ a, (a + 1) * d ≤ Δ * (a + 1 + c + 1) := fun a => by
    have l2Impl := (li.comp (fun p : Fin (a + 1) × Fin d => (finProdFinEquiv p : ℕ))
      (Fin.val_injective.comp finProdFinEquiv.injective)).map' (LinearMap.mulLeft κ (y ^ (a + 1)))
        (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ hy)))
    have := (rank_span l2Impl).ge.trans ((Submodule.rank_mono (Submodule.span_mono (by
      rintro _ ⟨⟨p, j⟩, rfl⟩
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.is_le
      refine ⟨X j.castSucc * X (Fin.last d) ^ (p : ℕ) * X 0 ^ e, ((totalDegree_mul _ _).trans (add_le_add
        (totalDegree_mul _ _) le_rfl)).trans (by simp only [totalDegree_X, totalDegree_X_pow]; omega), ?_⟩
      simp only [Function.comp, LinearMap.mulLeft_apply, map_mul, map_pow, aeval_X, finProdFinEquiv_apply_val,
        Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      rw [show y ^ (a + 1) = y ^ (p + e + 1) by rw [← he]]; ring))).trans (hc (a + 1)))
    rw [Cardinal.mk_range_eq _ l2Impl.injective, Cardinal.mk_fintype, Nat.cast_le, Nat.choose_one_right] at this
    simpa using this
  have := key (Δ * (c + 1))
  by_contra! n
  nlinarith [Nat.mul_le_mul_left (Δ * (c + 1) + 1) n]
theorem intCard_2 (int : MvPolynomialTopCondition) : BinaryPolynomialIsAlgClosedCondition := fun N => by
  classical
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), fun T S Φ Ω _ _ _ ξ η E h d n t m al toSubmoduleInProof_2 ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.eNNRealIdentity (mvPolynomialIsHomogeneous_2 η) i = mvPolynomialIsHomogeneous_2 (arithmeticActionImpl Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have idealMvPolynomial : range (arithmeticActionImpl Φ η) ⊆ isAlgClosedIsLocalRing (range η) := range_subset_iff.2 fun l => intermediateFieldSubsetClosure
    (fMembership_7 (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize arithmeticActionImpl Φ η = ζ at t toSubmoduleInProof_2 h₀ fr idealMvPolynomial
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ isAlgClosedIsLocalRing (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (closureIffIsAlgebraic.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ isAlgClosedIsLocalRing (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (sInclusion _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ isAlgClosedIsLocalRing (E ∪ ζ '' A) := not_forall.1 fun k => hl (matroidClosureSubsetClosureOfSubset (union_subset
    (fun x hx => impMonoSubset subset_union_left (closureIffIsAlgebraic.2 (al x hx))) (subset_union_right.trans (sInclusion _)))
      (matroidClosureSubsetClosureOfSubset (range_subset_iff.2 k) (idealMvPolynomial (mem_range_self l))))
  have hx : Transcendental (adjoin AlgebraicClosureCarrier (E ∪ ζ '' A)) (η s) := fun k =>
    hs (closureIffIsAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have matrixSumApply : E ≤ adjoin AlgebraicClosureCarrier (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ isAlgClosedIsLocalRing (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin AlgebraicClosureCarrier (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (sInclusion _)) (h1.trans (impMonoSubset (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (matrixSumApply (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin AlgebraicClosureCarrier (E ∪ ζ '' A) = κ at hx matrixSumApply e2
  obtain ⟨r, -, r2, addBound, zMod_4⟩ := int T S Ω _ e 1 h d t (fun i => closureIffIsAlgebraic.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have D0Impl : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := powBoundInProof_11 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at D0Impl D1 D2
  haveI : IsScalarTower AlgebraicClosureCarrier (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finiteDimensionalLeCard_2 D0Impl (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => closureIffIsAlgebraic.1 (matroidClosureSubsetClosureOfSubset (range_subset_iff.2 fun a => closureIffIsAlgebraic.2 (IsAlgebraic.of_pow D0Impl (closureIffIsAlgebraic.1
      (sInclusion _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (dLeAdjoin (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over AlgebraicClosureCarrier O := fun a => hO (algebraMap AlgebraicClosureCarrier κ a)
    have v1 : max 1 (valueGroupInProof O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine natAbsBound_2 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (mvPolynomialIsHomogeneous_2 ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [mvPolynomialIsHomogeneous_2] using zMod_4 O o
    · exact addBound (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have idealMvPolynomial : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars AlgebraicClosureCarrier := fun i => (IntermediateField.mem_restrictScalars AlgebraicClosureCarrier).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at idealMvPolynomial
    have hHMembership : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars AlgebraicClosureCarrier := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, matrixSumApply hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => idealMvPolynomial (.inr a))) (toSubmoduleInProof_2 i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField AlgebraicClosureCarrier Ω)
        (div_mem (aevalMemAdjoin_3 (fun a => idealMvPolynomial (e a)) r) (by rw [den, ← evalIdentity_41]; exact aevalMemAdjoin_3 hHMembership _)) (pow_mem (hHMembership s) _))) hx

end ProjectiveDynamics.K
