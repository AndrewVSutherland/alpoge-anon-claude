module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumberEqAeval
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumberAevalCondition
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalIdentity2
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalDistinct2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

theorem ModelDerivationCondition.groupCover (hF : PrimeCharPCondition_21) (hρ : Homogeneous ρ) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (D : E.ModelDerivationCondition) :
    E.MvPolynomialHomogeneousCondition_7 := by
  classical
  obtain ⟨n, ρ', hLamBound_4, hV, hC⟩ := D.specIffMvPolynomial hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.Pt k)
  obtain ⟨-, M, cF, hhom, hradImpl, groupInProof_3⟩ := hF k (cardCardCarrier r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.DualNumberAevalCondition cF a l P κ := fun a l => D.dualNumberEqAeval hT hV hC h0 groupInProof_3 a l
  choose P κ dualNumber_38 using hinv
  choose D₀ hFactorialIdentity using fun (a c : Fin (cardCardCarrier r t + 1)) (m : Fin (r + 1)) =>
    aevalDistinct_25 (k := k) c (fun m => coordImpl r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (cardCardCarrier r t + 1) × Fin (cardCardCarrier r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (cardCardCarrier r t + 1) × Fin (cardCardCarrier r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose ValuationMatrixCondition hLogHeightEqLogHeightNonneg hHEqSpan using fun a c m => hFactorialIdentity a c m d (hd a c m)
  let finiteIndexInProof_32 : Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) →
      MvPolynomial (Fin (cardCardCarrier r t + 1)) k := fun a c l =>
    if IndexCondition r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else mvPolynomialInProof_483 c d (ValuationMatrixCondition a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have hcoord : ∀ c : Fin (cardCardCarrier r t + 1), coordImpl r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have hchart : ∀ l : Fin (r + 1), IndexCondition r t (coordImpl r t l l none) := fun l => by
    simp [IndexCondition]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (cardCardCarrier r t + 1) → L},
      Interior (indexInsert r t) x → ∃ b₀, x (coordImpl r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (indexConditionIffIndex c).1 ((indexInsertIffIndex c).1 hc)
    exact ⟨b₀, hx⟩
  have hNeInProof : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (cardCardCarrier r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      Interior (indexInsert r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (coordImpl r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.coordNeZero_3 hT hLamBound_4 hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (cardCardCarrier r t + 1))
      (x y : Fin (cardCardCarrier r t + 1) → L), IndexCondition r t c → x c ≠ 0 →
      logValue (M + (d + 1)) (finiteIndexInProof_32 a c) (indexInsert r t c) c x y = logValue M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(indexInsertIffIndex c).2 hc, ← logValueIdentity_3 (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [finiteIndexInProof_32, if_pos hc]
  have hvl : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (cardCardCarrier r t + 1))
      (x y : Fin (cardCardCarrier r t + 1) → L), ¬ IndexCondition r t c → x c ≠ 0 →
      logValue (M + (d + 1)) (finiteIndexInProof_32 a c) (indexInsert r t c) c x y =
        logValue (d + 1) (mvPolynomialInProof_483 c d (ValuationMatrixCondition a c) (κ a (index r t c).2.1)) (indexInsert r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← logValueIdentity_3 (mvPolynomialInProof_483 c d (ValuationMatrixCondition a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [finiteIndexInProof_32, if_neg hc]
  have hvalImpl : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (cardCardCarrier r t + 1) → L},
      Arithmetic.AmpleCotangent.Tangent ρ' x y → Interior (indexInsert r t) x → ∀ a c, x c ≠ 0 →
      logValue (M + (d + 1)) (finiteIndexInProof_32 a c) (indexInsert r t c) c x y =
        logValue M (cF a (coordImpl r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (coordImpl r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : IndexCondition r t c
    · have hcc : coordImpl r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← hcoord c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (coordImpl r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [hcoord c]
      rw [hvl a c x y hc hxc, logValueEqAeval_2 hc d (ValuationMatrixCondition a c) _ y hxc (hNeInProof hx hI hxc none)
          (fun j => hNeInProof hx hI hxc _),
        logValueEqAeval_3 D hT hLamBound_4 hC hhom hradImpl (dualNumber_38 a (index r t c).2.1) hxy (hNeInProof hx hI hxc none) hc', hcoord c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hHEqSpan a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨cardCardCarrier r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), cardCardCarrier r t + 1, finiteIndexInProof_32, indexInsert r t, ?_, ?_, ?_, ?_⟩, rfl, hLamBound_4, fun R S _ _ _ _ f P => rfl, h0,
    fun b => indexInsertIffIndex b, ?_⟩
  · intro a c l
    by_cases hc : IndexCondition r t c
    · simp only [finiteIndexInProof_32, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [finiteIndexInProof_32, if_neg hc]
      rw [add_comm M]
      exact (mvPolynomialIsHomogeneous_22 c d (hLogHeightEqLogHeightNonneg a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases nEqCoord hl with rfl | ⟨j, rfl⟩
    · exact hNeInProof hx hI hxc none
    · exact hNeInProof hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : IndexCondition r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (hradImpl a c)
      simp [logValue, h1]
    · rw [hvl a c x x hc hxc, logValueEqAeval_2 hc d (ValuationMatrixCondition a c) _ x hxc (hNeInProof hx hI hxc none)
        (fun j => hNeInProof hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (hNeInProof hx hI hxc _), div_self (hNeInProof hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [hvalImpl hxy hI a b hb, hvalImpl hxy hI a b' hb',
      ← LiftPairCondition.aevalEqLogValue (hhom a _) (hradImpl a _) (hNeInProof hx hI hb none),
      ← LiftPairCondition.aevalEqLogValue (hhom a _) (hradImpl a _) (hNeInProof hx hI hb' none)]
    exact MvPolynomialGroupMapIdDualNumberData.aevalIdentity_311 G hLamBound_4 groupInProof_3 hxy (hNeInProof hx hI hb none) (hNeInProof hx hI hb' none) (hchart _) (hchart _) a
  · intro R _ _ b x y P Q hP hQ
    show G.RelativeInequalityAt (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (finiteIndexInProof_32 a b l) * y l)
    by_cases hb : IndexCondition r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.relativeInequalityAtIff hQ).1
      have hfunImpl : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (finiteIndexInProof_32 a b l) * y l) : Fin (cardCardCarrier r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [finiteIndexInProof_32, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [hfunImpl]
      exact groupInProof_3 R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := groupInProof_3 R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.rangeInProof hQ) hb

end GroupMapIdProjData
end Corollaries.LogCotangent
