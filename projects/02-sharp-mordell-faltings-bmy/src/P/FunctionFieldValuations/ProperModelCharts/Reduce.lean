import P.FunctionFieldValuations.ProperModelCharts.EvalEvalEqZero
import P.FunctionFieldValuations.ProperModelCharts.BasicRat
import P.FunctionFieldValuations.ProperModelCharts.ValuationSubring

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateMapMapRingHomEvalEvalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def MvPolynomialSubmoduleSubgroupData (T : Set (LocLocValuationIdentitySourceData m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [submoduleInProof_4 k M]
  (P : Fin m → valuationSubringInProof k M) (x y : M), genusImpl k M = g → Function.Injective P → IdealMvPolynomialCutMoveData N P x y G a b →
    ∃ σ ∈ T, σ.SrcCompatAevalIffTgtData k (Set.range fun j => (P j).1.valuationSubring)

variable (h : ReduceProjectiveData)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem castSuccEqLast (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.smoothHypersurfaces_2 K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [submoduleInProof_4 K L] [Field M] [Algebra k M] [submoduleInProof_4 k M] {x y : L} {x' y' : M}
  {P : Fin m → valuationSubringInProof k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (finsuppAntidiagIffDegree : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : IdealMvPolynomialCutMoveData N P x' y' (G.map (mapRingHom ψ)) a b) : genusImpl k M ≤ genusImpl K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : OrderEmbOfFinCondition L W) (e : ResidueField W ≃+* k)
    (e' : V.AlgebraicClosureMvPolynomialCarrier ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ isReducedCompleteOrthogonal W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.polynomialIdentity (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.polynomialIdentity (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := castSuccEqLast h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := finsuppAntidiagIffDegree.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, eyImpl, he, heImpl, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (finsuppAntidiagIffDegree.map _) top
    (by rw [aevalAevalEqAlgebraMap_3, mapRingHomIdentity_14]; rw [aevalAevalEqAlgebraMap_3] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, finsuppAntidiagIffDegree.natDegree_map])
    (by rw [aevalAevalEqAlgebraMap_3, mapRingHomIdentity_14, RingHom.comp_assoc, c, ← aevalAevalEqAlgebraMap_3]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ isReducedCompleteOrthogonal W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, heImpl, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.polynomialIdentity (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← heImpl, ← V.polynomialIdentityEqAlgebraMap]
  rw [V.redIdentity hx m, V.redIdentity hy m, map_sub, map_sub, ex, eyImpl, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k M] in
theorem rangeIffComap {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : OrderEmbOfFinCondition L W}
    (hV : isReducedCompleteOrthogonal W f = {V}) (e : ResidueField W ≃+* k) (e' : V.AlgebraicClosureMvPolynomialCarrier ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → valuationSubringInProof K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ detLog W f (bijectiveKer W (Q j)) ∧ (Q j).1 (u j) < 1)
    (hvImpl : ∀ j, v j ∈ detLog W f (bijectiveKer W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : valuationSubringInProof k M), P'.1 (e' (V.polynomialIdentity (u j))) < 1 → P'.1 (e' (V.polynomialIdentity (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f = detLog W f (bijectiveKer W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f = detLog W f (bijectiveKer W (Q j)) → z ∈ detLog W f (bijectiveKer W (Q j)) ∧ (Q j).1 z < 1 →
      (valuationSubringInProof_61 e e' he p).1 (e' (V.polynomialIdentity z)) < 1 := fun j p z l hz => by
    rw [valuationSubringIdentity_20]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.contractInProof K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).valuationIff_7 hz.2.le).2 hz.2]; simp
  have key : ∀ j p, AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f = detLog W f (bijectiveKer W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (hvImpl j)), valuationSubringIdentity_20]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.contractInProof_2 K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem algebraMapLocalization (Δ : BaseRedAlgebraMapOnFunData K L m) (hΔ : ∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.IsSmoothInProof ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.IsSmoothInProof R := by
  have : ∀ c : EtaleCoordinates K L m, ∃ s : Finset K, c.IsSmoothInProof ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.IsSmoothInProof R := by
    intro c
    by_cases hc : c.IsSmoothInProof ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.cardBound K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.cardBound K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.valuationConditionIff b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem existsSurjectiveMapRingHom_2 (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (finsuppAntidiagIffDegree : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (LocLocValuationIdentitySourceData m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → MvPolynomialSubmoduleSubgroupData g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → MvPolynomialSubmoduleSubgroupData g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [MvPolynomialSubmoduleSubgroupData, not_forall] at z
  obtain ⟨matrixInProof_953, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := finiteDimensionalInProof μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := algebraMapEqZero_2 (G.map (mapRingHom A.subtype))
    (by rw [finsuppAntidiagIffDegree.natDegree_map, ← finsuppAntidiagIffDegree.natDegree_map (mapRingHom matrixInProof_953), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ finsuppAntidiagIffDegree tr top root μ₀
  choose Q hx hy using fun j => mvPolynomialIdentity_10 (a := (a j : K)) (b := (b j : K)) top tr (finsuppAntidiagIffDegree.map _)
    (by rw [finsuppAntidiagIffDegree.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (aEqB_14 (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (aEqB_14 (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := finiteDimensionalInProof tr
  obtain ⟨d, d1⟩ := existsDerivation_3 tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.pointRep K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := algebraMapLocalization h Δ (h.specialiseImpl K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.atlasLoc K L m Q d Δ s inj (by omega) d0 good
  have F := fullInProof_4 A
  obtain ⟨σ, hMem_34, hValueNonneg_29, H⟩ := (F.natDegreeLtDerivative B.ρ j).and <| (F.finiteDimensionalExistsDerivation h good.tr tr).and <|
    (eventually_all.2 fun i => F.detLog h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.detLog h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, hMem_34⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => hValueNonneg_29 (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ hContDiffAtIdentity_6 hZDistinct M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h hContDiffAtIdentity_6 finsuppAntidiagIffDegree tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ hZDistinct)
  have hf : isReducedCompleteOrthogonal W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.specialiseImpl K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine injectiveIdentity_2 e e' he Φ (rangeIffComap h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end Arithmetic.FunctionFieldValuations.BivariateMapMapRingHomEvalEvalTheory
