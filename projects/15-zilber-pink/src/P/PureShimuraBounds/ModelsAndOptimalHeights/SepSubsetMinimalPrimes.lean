import P.PureShimuraBounds.AlgebraicPointConditions.TransitionMap
import P.PureShimuraBounds.ComplexityPropagation.PairIdentityContainsSpecialLinear
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.ColLeSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q.H
open MvPolynomial PureShimuraBounds.K PureShimuraBounds.AlgebraicNumbersMatrixIntermediate PureShimuraBounds.B.toLexInProof Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def ZsImpl (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def addSubgroupLam (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev vanishingIdealMvPolynomial (W : Set B) := vanishingIdeal ℂ (addSubgroupLam φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem evalEqZero_116 : P ∈ vanishingIdealMvPolynomial φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem wInclusionLe (h : W ⊆ Z) : vanishingIdealMvPolynomial φ Z ≤ vanishingIdealMvPolynomial φ W := fun _ a => evalEqZero_116.2 fun y u => evalEqZero_116.1 a y (h u)
theorem wInclusionSubset (h : 𝒢 ⊆ 𝒢') : ZsImpl X φ 𝒢' ⊆ ZsImpl X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem wInclusion_5 (x : W ⊆ X) (h : p ≤ vanishingIdealMvPolynomial φ W) : W ⊆ ZsImpl X φ p := fun y u => ⟨x u, fun _ a => evalEqZero_116.1 (h a) y u⟩
theorem idealSpanSubset (h : vanishingIdealMvPolynomial φ (ZsImpl X φ 𝒢) ≤ p) : ZsImpl X φ p ⊆ ZsImpl X φ 𝒢 := wInclusionSubset fun P a => h (evalEqZero_116.2 fun _ u => u.2 P a)
theorem wInclusionSepSubsetSubset (h : p = Ideal.span 𝒢) : ZsImpl X φ 𝒢 ⊆ ZsImpl X φ p := wInclusion_5 (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  evalEqZero_116.2 fun _ u => u.2 P a))
theorem degreeOfEqMinpoly (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ ZsImpl X φ {f} ∪ ZsImpl X φ {g} → W ⊆ ZsImpl X φ {f} ∨ W ⊆ ZsImpl X φ {g}) : (vanishingIdealMvPolynomial φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using evalEqZero_116.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => evalEqZero_116.2 fun y u => (l u).2 f rfl) fun l => evalEqZero_116.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ ZsImpl X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((evalEqZero_33 (evalEqZero_116.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem detEqZero (l : 1 ≤ N) (e : Eqv intermediateFieldInProof_2 N () x () x') (h : matrixInProof_9 N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (matrixRename (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AckLeAckLtAckRightTheory.subringCard l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem homogeneousComponentIsHomogeneousMem_2 (l : 1 ≤ N) (d : ElimCardValuationSubringCondition N (· ∈ addSubgroupLam φ X)) (h : ∀ P ∈ 𝒢, matrixInProof_9 N P) : ElimCardValuationSubringCondition N (· ∈ addSubgroupLam φ (ZsImpl X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (aevalNeIdeal P (s' • φ y')).2 (fun n k => (detEqZero l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, AckLeAckLtAckRightTheory.subringCard l]⟩).1 ((aevalNeIdeal P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem cardIdentity_17 (σ : Type) [Fintype σ] : contDiffAtEqFderiv ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem rangeEqTop (b : ContainsSpecialLinearImpl N) (c : r ≤ N) (d : ElimCardValuationSubringCondition N (· ∈ addSubgroupLam φ W)) (h : p ∈ insert (vanishingIdealMvPolynomial φ W) (vanishingIdealMvPolynomial φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | matrixInProof_9 (A 11 N) f} := by
  have : mulIdentity (sAImpl b) (contDiffAtEqFderiv ℂ (Fin r → ℂ)) 0 := ⟨((cardIdentity_17 _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((ForAllDataInProof.colLeSpan Unit (Fin r) (A 2 N) (fun a => a.2 ∈ addSubgroupLam φ W) () (ValInvImpTheory.factorialBound b) (subgroupEquivEval (sAImpl b) _ 2) ((Fintype.card_fin r).le.trans (ValInvImpTheory.powIdentity_2 c))
    (logDet.up (j := 2) ((logDet.subringLinearMap (s := sAImpl b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [ValInvImpTheory.addIdentity_4] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (ZsImpl X φ 𝒢)) (zeroLocusGt : ∀ V, C V → ∃ 𝒢, V = ZsImpl X φ 𝒢)
include cl zeroLocusGt
theorem vanishingIdealEqIdeal (x : Z ⊆ X) (m : p ∈ (vanishingIdealMvPolynomial φ Z).minimalPrimes) (n : (ZsImpl X φ p).Nonempty) : CoeffConstantZeroCondition C (ZsImpl X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := zeroLocusGt U a
  obtain ⟨ℬ, rfl⟩ := zeroLocusGt V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (wInclusionSubset h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (wInclusionSubset h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (vanishingIdealMvPolynomial φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdealMvPolynomial φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => evalEqZero_116.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := degreeOfEqMinpoly (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, q1Impl, q2Impl⟩ := Ideal.exists_minimalPrimes_le (wInclusionLe (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (wInclusion_5 (o'.trans x) q2Impl rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact evalEqZero_116.1 (q2Impl (Finset.inf_le (f := id) ((t q).2 ⟨e, q1Impl⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, q1Impl, q2Impl⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 q1Impl).1 (q2Impl.antisymm (m.2 ((t q).1 q1Impl).2.1 q2Impl))
theorem aevalIdentitySepSubsetMem {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : intermediateFieldInProof_8 Λ T j C C' S S' K K') (b : ContainsSpecialLinearImpl N) (c : r ≤ N)
    (d : ElimCardValuationSubringCondition N (· ∈ addSubgroupLam φ X)) (h : ∀ P ∈ 𝒢, matrixInProof_9 N P) (i : rangeLeStar Λ (ZsImpl X φ 𝒢) ⊆ ZsImpl X φ 𝒢) (w : Maximal (fun Y => CoeffConstantZeroCondition C' Y ∧ Y ⊆ ZsImpl X φ 𝒢) W) :
    ElimCardValuationSubringCondition (A 11 N) (· ∈ addSubgroupLam φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.aevalIdentity_5 w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.smulSetSmulSetSubsetIffSubsetInv g a
  have l : γ • Y ⊆ ZsImpl X φ 𝒢 := wInclusion_2.trans ((mulMemMulSmulMem g).le.trans w.1.2)
  have := degreeOfEqMinpoly (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (wInclusionLe (φ := φ) l)
  have t := wInclusion_5 (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := homogeneousComponentIsHomogeneousMem_2 (𝒢 := {f ∈ p | matrixInProof_9 (A 11 N) f}) (ValInvImpTheory.coeffEqSupport b (by decide)) (PureShimuraBounds.F.wittVectorAddSubmonoid d (ValInvImpTheory.powIdentity_2 le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, wInclusionSubset (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (vanishingIdealEqIdeal cl zeroLocusGt (sep_subset _ _) m (o.2.1.mono t)), (subsetAntisymmSubset (idealSpanSubset m.1.2)).trans i⟩ ((mulMemMulSmulMem g).ge.trans (subsetAntisymmSubset t))
    (wInclusion_2 (wInclusionSepSubsetSubset (rangeEqTop b c (homogeneousComponentIsHomogeneousMem_2 (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end PureShimuraBounds.Q.H
