import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.PeriodLattices.EqZeroOrPosAbsurd
import P.EllipticTranscendence.PeriodLattices.AddGt
import P.EllipticTranscendence.PeriodLattices.PolynomialEvalAddGt
import P.EllipticTranscendence.PeriodLattices.MvPolynomial3
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.CoeEqGerm
import P.EllipticTranscendence.PeriodLattices.IsInvertible
import P.EllipticTranscendence.PeriodLattices.AnalyticAt
import P.EllipticTranscendence.PeriodLattices.CpowNatInvPowDistZeroRight
import P.EllipticTranscendence.PeriodLattices.MeromorphicAtHball
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections (DiscriminantCondition IsCMImpl mvPolynomialAeval_3 AlgebraicNumbersImpl)

noncomputable section

def polynomialAlgebraicNumbers_2 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial AlgebraicNumbersImpl)) : MvPolynomial (Fin n) AlgebraicNumbersImpl :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.mvPolynomialInProof_209 (r := 0) Ψ)

theorem mvPolynomialEqPolynomial_19 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial AlgebraicNumbersImpl)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (polynomialAlgebraicNumbers_2 i k Ψ) =
      Polynomial.evalEval (v i) (v k) (JInvariantUnlikelyIntersections.C.polynomialInProof_11 AlgebraicNumbersImpl Ψ) := by
  unfold polynomialAlgebraicNumbers_2
  rw [MvPolynomial.aeval_rename, JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6]
  rfl

theorem eqZeroOrPosAbsurd_5 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) AlgebraicNumbersImpl, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : DiscriminantCondition N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ mvPolynomialAeval_3 q) :
    DiscriminantCondition N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (JInvariantUnlikelyIntersections.notImPosUpperHalfPlane _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := JInvariantUnlikelyIntersections.C.addGt_8 N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (polynomialAlgebraicNumbers_2 i k (Ψ j)) (by rw [mvPolynomialEqPolynomial_19]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, mvPolynomialEqPolynomial_19] at h2
  exact h2

theorem fractionRing : UnlikelyIntersections.Z.IdealMvPolynomialCondition_6 := by
  intro n q _ x hx hgen
  have subringLeCard : ∀ (N : ℕ) (i k : Fin n), DiscriminantCondition N (x i) (x k) → ∀ y ∈ mvPolynomialAeval_3 q, DiscriminantCondition N (y i) (y k) :=
    fun N i k hN y hy => eqZeroOrPosAbsurd_5 q x hgen N i k hN y hy
  refine ⟨subringLeCard, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hcvImpl⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hcvImpl x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hcvImpl⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := hcvImpl x (Set.mem_singleton x)
      obtain ⟨N, hN2, hNBound_5⟩ := (JInvariantUnlikelyIntersections.J.hyNPos c).1 hc
      have hBoundedDegreeIdentity_3 : c ∈ algebraicClosure ℚ ℂ := JInvariantUnlikelyIntersections.C.polynomialEvalAddGt N hN2 c hNBound_5
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, hBoundedDegreeIdentity_3⟩ : AlgebraicNumbersImpl)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => subringLeCard N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections (DiscriminantCondition IsCMImpl mvPolynomialAeval_3 AlgebraicNumbersImpl)

noncomputable section

theorem mvPolynomialIdentity_135 {σ : Type} {K0 k1Impl : IntermediateField ℚ ℂ} (h : K0 ≤ k1Impl) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1Impl) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem mvPolynomialIdentity_238 {σ : Type} {K0 k1Impl : IntermediateField ℚ ℂ} (h : K0 ≤ k1Impl)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap k1Impl ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1Impl) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem algebraicIndependent_50 {ι : Type} {K0 k1Impl : IntermediateField ℚ ℂ} (h : K0 ≤ k1Impl) {y : ι → ℂ}
    (hy : AlgebraicIndependent k1Impl y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [mvPolynomialIdentity_135 h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem mvPolynomialEqIdeal {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem cardEqAlgebraicIndependent_2 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (MonotoneCharZeroCondition : Type) (_ : Finite MonotoneCharZeroCondition) (g : MonotoneCharZeroCondition → Fin n), Nat.card MonotoneCharZeroCondition = UnlikelyIntersections.trdegMvPolynomial q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← mvPolynomialEqIdeal, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨MonotoneCharZeroCondition, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite MonotoneCharZeroCondition := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : UnlikelyIntersections.trdegMvPolynomial q = Nat.card MonotoneCharZeroCondition := by
    unfold UnlikelyIntersections.trdegMvPolynomial
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : MonotoneCharZeroCondition → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : MonotoneCharZeroCondition → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨MonotoneCharZeroCondition, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem algebraicIndependentGtIdeal {n : ℕ} (k1Impl : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {MonotoneCharZeroCondition : Type} (g : MonotoneCharZeroCondition → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent k1Impl (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1Impl ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1Impl ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [mvPolynomialEqIdeal, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap k1Impl ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, mvPolynomialEqIdeal]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have h6Impl := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h6Impl, map_zero])

theorem isAlgebraicGtAlgebraMap_4 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (hvImpl : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, hvImpl c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem algebraicIndependentGt_19 (h3a : IntermediateFieldCountableCondition_2) (h3bImpl : IntermediateFieldAlgebraicCondition_3) (k1Impl : IntermediateField ℚ ℂ) (hk1Impl : Countable k1Impl)
    {L : Type} [Field L] [Algebra k1Impl L] {n : ℕ} (periodPairWeierstrassP_2 : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin k1Impl (Set.range periodPairWeierstrassP_2)) L] {MonotoneCharZeroCondition : Type} (g : MonotoneCharZeroCondition → Fin n)
    (hu : AlgebraicIndependent k1Impl (fun s => periodPairWeierstrassP_2 (g s))) :
    ∃ ι : L →ₐ[k1Impl] ℂ, AlgebraicIndependent k1Impl (fun s => ι (periodPairWeierstrassP_2 (g s))) := by
  classical
  obtain ⟨u, hsuImpl, hut, hubImpl⟩ := exists_isTranscendenceBasis_between (R := k1Impl)
    (Set.range (fun s => periodPairWeierstrassP_2 (g s))) (Set.range periodPairWeierstrassP_2) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range periodPairWeierstrassP_2).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent k1Impl b := hubImpl.1.comp e.symm e.symm.injective
  have depGt_2 : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have hIsAlgebraicEqBy_26 : Algebra.IsAlgebraic (IntermediateField.adjoin k1Impl (Set.range b)) L := by
    rw [depGt_2]
    exact hubImpl.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a k1Impl hk1Impl (Nat.card u)
  obtain ⟨ι, hι⟩ := h3bImpl k1Impl L (Nat.card u) b hb hIsAlgebraicEqBy_26 t ht
  have hmem : ∀ s, periodPairWeierstrassP_2 (g s) ∈ u := fun s => hsuImpl ⟨s, rfl⟩
  let φ : MonotoneCharZeroCondition → Fin (Nat.card u) := fun s => e ⟨periodPairWeierstrassP_2 (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : periodPairWeierstrassP_2 (g s) = periodPairWeierstrassP_2 (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (periodPairWeierstrassP_2 (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = periodPairWeierstrassP_2 (g s) := by
      show ((e.symm (e ⟨periodPairWeierstrassP_2 (g s), hmem s⟩) : u) : L) = periodPairWeierstrassP_2 (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (periodPairWeierstrassP_2 (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem algebraicIndependentGtAlgebraMap_4 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem mvPolynomialEqAlgebraMap_37 {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem fMemMvPolynomial (h3a : IntermediateFieldCountableCondition_2) (h3bImpl : IntermediateFieldAlgebraicCondition_3) {n : ℕ} (k1Impl : IntermediateField ℚ ℂ)
    (hk1Impl : Countable k1Impl) (p : Ideal (MvPolynomial (Fin n) k1Impl)) [p.IsPrime]
    {MonotoneCharZeroCondition : Type} (g : MonotoneCharZeroCondition → Fin n)
    (hind : AlgebraicIndependent k1Impl (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) k1Impl, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent k1Impl (fun s => x (g s)) := by
  classical
  haveI := isAlgebraicGtAlgebraMap_4 (K := k1Impl) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← mvPolynomialEqIdeal, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := algebraicIndependentGtAlgebraMap_4 (K := k1Impl) _ hind
  obtain ⟨ι, hι⟩ := algebraicIndependentGt_19 h3a h3bImpl k1Impl hk1Impl
    (fun i => algebraMap (MvPolynomial (Fin n) k1Impl ⧸ p) (FractionRing (MvPolynomial (Fin n) k1Impl ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) k1Impl,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) k1Impl ⧸ p)
        (FractionRing (MvPolynomial (Fin n) k1Impl ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) k1Impl ⧸ p) (FractionRing (MvPolynomial (Fin n) k1Impl ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [mvPolynomialEqAlgebraMap_37, mvPolynomialEqIdeal]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) k1Impl ⧸ p)
      (FractionRing (MvPolynomial (Fin n) k1Impl ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) k1Impl ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem mvPolynomialIdentity_10 (h3a : IntermediateFieldCountableCondition_2) (h3bImpl : IntermediateFieldAlgebraicCondition_3) {n : ℕ} (k1Impl : IntermediateField ℚ ℂ)
    (hk1Impl : Countable k1Impl) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (valuationLtIsAlgebraic : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (valuationLtIsAlgebraic : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ valuationLtIsAlgebraic, g ∈ Set.range (MvPolynomial.map (algebraMap k1Impl ℂ))) :
    ∃ x ∈ mvPolynomialAeval_3 q, (∃ (MonotoneCharZeroCondition : Type) (_ : Finite MonotoneCharZeroCondition) (y : MonotoneCharZeroCondition → Fin n), Nat.card MonotoneCharZeroCondition = UnlikelyIntersections.trdegMvPolynomial q ∧
        AlgebraicIndependent k1Impl (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) k1Impl, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap k1Impl ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap k1Impl ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨MonotoneCharZeroCondition, hfin, g, hcard, hC⟩ := cardEqAlgebraicIndependent_2 q
  obtain ⟨x, hrel, hvan, hind⟩ :=
    fMemMvPolynomial h3a h3bImpl k1Impl hk1Impl (q.comap (MvPolynomial.map (algebraMap k1Impl ℂ))) g (algebraicIndependentGtIdeal k1Impl q g hC)
  refine ⟨x, ?_, ⟨MonotoneCharZeroCondition, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (valuationLtIsAlgebraic : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap k1Impl ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact hvan G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem isNoetherianNoetherian_7 (h3a : IntermediateFieldCountableCondition_2) (h3bImpl : IntermediateFieldAlgebraicCondition_3) : IdealMvPolynomialCondition_55 := by
  intro n q hq K0 hK0
  classical
  obtain ⟨valuationLtIsAlgebraic, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let CsImpl : Finset ℂ := valuationLtIsAlgebraic.biUnion (fun g => g.coeffs)
  let subringMvPolynomial : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (CsImpl : Set ℂ)
  let k1Impl : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ subringMvPolynomial
  have hAddIdentity_10 : subringMvPolynomial.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union CsImpl.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 z hz).isAlgebraic)
  have hk1Impl : Countable k1Impl := by
    have e : (k1Impl : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ subringMvPolynomial) : Set ℂ) := by
      show ((k1Impl.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ subringMvPolynomial)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ subringMvPolynomial) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hAddIdentity_10)
    have h3 : ((k1Impl : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hIntermediateFieldIdentity_36 : K0 ≤ k1Impl := fun z hz => IntermediateField.subset_adjoin ℚ subringMvPolynomial (Or.inl (Or.inl hz))
  have realInProof_53 : algebraicClosure ℚ ℂ ≤ k1Impl :=
    fun z hz => IntermediateField.subset_adjoin ℚ subringMvPolynomial (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ valuationLtIsAlgebraic, g ∈ Set.range (MvPolynomial.map (algebraMap k1Impl ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ k1Impl :=
      IntermediateField.subset_adjoin ℚ subringMvPolynomial (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨MonotoneCharZeroCondition, _, y, hcard, hind⟩, hrel⟩ := mvPolynomialIdentity_10 h3a h3bImpl k1Impl hk1Impl q hq valuationLtIsAlgebraic hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have hAlgebraicIndependentGt_2 : AlgebraicIndependent K0 (fun s => x (y s)) := algebraicIndependent_50 hIntermediateFieldIdentity_36 hind
    unfold UnlikelyIntersections.setTrdeg
    rw [← hcard]
    calc ((Nat.card MonotoneCharZeroCondition : ℕ) : ℕ∞) = ENat.card MonotoneCharZeroCondition := (ENat.card_eq_coe_natCard MonotoneCharZeroCondition).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := hAlgebraicIndependentGt_2.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact hAlgebraicIndependentGt_2.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion realInProof_53 : _ →+* k1Impl) F)
      (by rw [mvPolynomialIdentity_135 realInProof_53]; exact hF)
    rwa [mvPolynomialIdentity_238] at h1

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections.P

noncomputable section

def toFunConst : ℂ →+* idealMvPowerSeries where
  toFun := idealMvPowerSeries.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem cIdentity_66 (c : ℂ) : ev (toFunConst c) = c := rfl

theorem ringHomIdentity_16 : ev.comp toFunConst = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem isUnitInProof_64 {f : idealMvPowerSeries} (hf : ev f ≠ 0) : IsUnit f := by
  have rEqZero : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := JInvariantUnlikelyIntersections.P.subgroupEquiv_15.2.1 f rEqZero
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, valueEqZero_429, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem mvPolynomialIdentity_328 {mvPolynomialInProof σ : Type} [Field mvPolynomialInProof] [Algebra mvPolynomialInProof ℂ] (Y : σ → idealMvPowerSeries) (F : MvPolynomial σ mvPolynomialInProof) :
    ev (MvPolynomial.eval₂ (toFunConst.comp (algebraMap mvPolynomialInProof ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem intermediateFieldEqAlgebraMap_2 (mvPolynomialInProof : Type) [Field mvPolynomialInProof] [Algebra mvPolynomialInProof ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent mvPolynomialInProof (fun i : I => x0 i))
    (Y : I → idealMvPowerSeries) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ toOverBaseChange : IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n))) →+* idealMvPowerSeries,
      (∀ a, ev (toOverBaseChange a) = a) ∧
      (∀ i : I, toOverBaseChange ⟨x0 i, IntermediateField.subset_adjoin mvPolynomialInProof _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : mvPolynomialInProof, toOverBaseChange (algebraMap mvPolynomialInProof _ c) = toFunConst (algebraMap mvPolynomialInProof ℂ c) := by
  classical
  have hK : IntermediateField.adjoin mvPolynomialInProof (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I mvPolynomialInProof) ≃ₐ[mvPolynomialInProof] IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I mvPolynomialInProof,
      ((E (algebraMap (MvPolynomial I mvPolynomialInProof) (FractionRing (MvPolynomial I mvPolynomialInProof)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I mvPolynomialInProof →+* idealMvPowerSeries := MvPolynomial.eval₂Hom (toFunConst.comp (algebraMap mvPolynomialInProof ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [mvPolynomialIdentity_328]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I mvPolynomialInProof), IsUnit (ψ y) := by
    intro y
    apply isUnitInProof_64
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I mvPolynomialInProof) →+* idealMvPowerSeries :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I mvPolynomialInProof)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have logHeightLeFinrank : ev.comp lift = (algebraMap (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I mvPolynomialInProof) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I mvPolynomialInProof))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I mvPolynomialInProof)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun logHeightLeFinrank (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin mvPolynomialInProof _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I mvPolynomialInProof) (FractionRing (MvPolynomial I mvPolynomialInProof)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply mvPolynomialInProof (MvPolynomial I mvPolynomialInProof) (FractionRing (MvPolynomial I mvPolynomialInProof)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections.P

noncomputable section

theorem algebraMapIdentity_162 {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (toOverBaseChange : K1 →+* idealMvPowerSeries) (hConstantCoeffEqZero : ∀ a, ev (toOverBaseChange a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* idealMvPowerSeries, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = toOverBaseChange a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 idealMvPowerSeries := toOverBaseChange.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have hMinpolyIdentity_31 : ((minpoly K1 pb.gen).map toOverBaseChange).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext hConstantCoeffEqZero
  have oneLeExpExp : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hNeInProof : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hmult : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos hNeInProof).2 oneLeExpExp
    omega
  obtain ⟨y, hy0, hyr⟩ := JInvariantUnlikelyIntersections.P.isInvertible ((minpoly K1 pb.gen).map toOverBaseChange) (pb.gen : ℂ)
    (by rw [hMinpolyIdentity_31]; exact hmult)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let mvPowerSeriesCoeff : idealMvPowerSeries →ₐ[K1] ℂ := { ev with commutes' := fun a => hConstantCoeffEqZero a }
  have fIdentity : mvPowerSeriesCoeff.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun fIdentity z

theorem mvPolynomialIdentity_66 (mvPolynomialInProof : Type) [Field mvPolynomialInProof] [Algebra mvPolynomialInProof ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent mvPolynomialInProof (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → idealMvPowerSeries) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → idealMvPowerSeries, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) mvPolynomialInProof, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (toFunConst.comp (algebraMap mvPolynomialInProof ℂ)) Z F = 0 := by
  classical
  obtain ⟨toOverBaseChange, hFinsuppLapplyIdentity_2, hAdjoinRootIdentity_2, hφc⟩ := intermediateFieldEqAlgebraMap_2 mvPolynomialInProof x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, hFractionRing_6, hPowerSeriesIdentity_3⟩ := algebraMapIdentity_162 L toOverBaseChange hFinsuppLapplyIdentity_2
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → idealMvPowerSeries := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => hFractionRing_6 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin mvPolynomialInProof _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, hPowerSeriesIdentity_3, hAdjoinRootIdentity_2]
  · let ρ : MvPolynomial (Fin n) mvPolynomialInProof →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap mvPolynomialInProof (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (toFunConst.comp (algebraMap mvPolynomialInProof ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show toFunConst (algebraMap mvPolynomialInProof ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap mvPolynomialInProof (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, hPowerSeriesIdentity_3, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections.P Filter Topology

noncomputable section

theorem discriminantIdentity_2 {z : ℂ} (hz : 0 < z.im) : UnlikelyIntersections.upperHalfPlaneOfComplex z = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex z := by
  unfold UnlikelyIntersections.upperHalfPlaneOfComplex JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem analyticAtGtAdd_3 {z0 : ℂ} (hz0Impl : 0 < z0.im) :
    AnalyticAt ℂ (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s)) 0 := by
  have h := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.analyticAtGtAdd_2 (z0 := z0) hz0Impl
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2).mem_nhds hz0Impl)] with s hs
  exact (discriminantIdentity_2 hs).symm

theorem mvPolynomialAeval_24 {mvPolynomialInProof σ : Type} [Field mvPolynomialInProof] [Algebra mvPolynomialInProof ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ mvPolynomialInProof) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : EvalEvalCondition) =
      MvPolynomial.eval₂ ((idealMvPowerSeries.subtype.comp toFunConst).comp (algebraMap mvPolynomialInProof ℂ))
        (fun k => ((H k : ℂ → ℂ) : EvalEvalCondition)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem analyticAtGtMvPolynomial_3 {mvPolynomialInProof σ : Type} [Field mvPolynomialInProof] [Algebra mvPolynomialInProof ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ mvPolynomialInProof) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem filterIff_9 {z0 : ℂ} (hz0Impl : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s) - x) 0) :
    ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq _ A
    rw [h0] at h2
    have h3 : instMulIdentityCard (0 : idealMvPowerSeries) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (fIdentity_10 (0 : idealMvPowerSeries))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2).mem_nhds hz0Impl] with w hw hUpperHalfPlaneDistinct
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← discriminantIdentity_2 hUpperHalfPlaneDistinct]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex JInvariantUnlikelyIntersections.HsInProof := by
    intro z hz
    have h4 := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.analyticAtGtAdd_2 hz
    have h5 : AnalyticAt ℂ (fun w => JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have hEqImpl := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isPreconnectedInProof hz0Impl h3
  obtain ⟨w, hw, hNeInProof⟩ := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.cDistinct_7 JInvariantUnlikelyIntersections.J.mulIdentityOfReal x
  exact hNeInProof (hEqImpl hw)

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections.P Filter Topology

noncomputable section

theorem analyticAtEqPow_3 {z0 : ℂ} (hz0Impl : 0 < z0.im) (x : ℂ) (hx : UnlikelyIntersections.upperHalfPlaneOfComplex z0 = x) (fractionRing_11 : idealMvPowerSeries)
    (hZImpl : ev fractionRing_11 = x) (H : ℂ → ℂ) (hH : instMulIdentityCard fractionRing_11 =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (complexInProof_35 : ℂ → ℂ), AnalyticAt ℂ complexInProof_35 0 ∧ complexInProof_35 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + complexInProof_35 u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s) - x) 0 :=
    (analyticAtGtAdd_3 hz0Impl).sub analyticAt_const
  let h := ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s) - x) hA
  let y := fractionRing_11 - toFunConst x
  have listHeightLog : h ≠ 0 := filterIff_9 hz0Impl x hA
  have hFractionRing : ev h = 0 := by
    show UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have hSubringZModIdentity : ev y = 0 := by
    show ev (fractionRing_11 - toFunConst x) = 0
    rw [map_sub, hZImpl, cIdentity_66, sub_self]
  obtain ⟨m, ψ, finsuppSingle_54, hcomp⟩ := JInvariantUnlikelyIntersections.P.hhIdealBound h y listHeightLog hFractionRing hSubringZModIdentity
  obtain ⟨complexInProof_35, hZModIdentity_11, hUnionIdentity_2, hIdealBound_3⟩ := ExistsEventuallyEqPowSmulNonzeroTheory.idealBound_2 ψ
  refine ⟨m, complexInProof_35, hZModIdentity_11, hIdealBound_3.trans finsuppSingle_54, ?_⟩
  have h1 : instMulIdentityCard h =ᶠ[𝓝 0] (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + s) - x) := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq _ _
  have hT : Tendsto complexInProof_35 (𝓝 0) (𝓝 0) := by
    have h2 := hZModIdentity_11.continuousAt.tendsto
    rwa [hIdealBound_3, finsuppSingle_54] at h2
  have supportInProof_11 : Tendsto (instMulIdentityCard ψ) (𝓝 0) (𝓝 0) := hT.congr' hUnionIdentity_2.symm
  have h2 : ∀ᶠ s in 𝓝 0, instMulIdentityCard h (instMulIdentityCard ψ s) = UnlikelyIntersections.upperHalfPlaneOfComplex (z0 + instMulIdentityCard ψ s) - x := supportInProof_11.eventually h1
  have h3 : instMulIdentityCard (hasDerivAtEqEta m y) =ᶠ[𝓝 0] fun s => instMulIdentityCard y (s ^ (m : ℕ)) := ExistsEventuallyEqPowSmulNonzeroTheory.powIdentity_143 m y
  have h4 : instMulIdentityCard y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [fIdentity_10]
    show ((fractionRing_11 : EvalEvalCondition) - ((toFunConst x : idealMvPowerSeries) : EvalEvalCondition)) = _
    rw [← fIdentity_10 fractionRing_11, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, instMulIdentityCard y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (tendstoGtPow_2 m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, hUnionIdentity_2] with s a b c d e'
  have h6Impl := b.symm.trans (a.trans (c.trans d))
  rw [e'] at h6Impl
  exact sub_left_injective h6Impl

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

open JInvariantUnlikelyIntersections.P Filter Topology

noncomputable section

theorem ofRealAmMapMatrix : UnlikelyIntersections.Z.T2Impl := by
  intro mvPolynomialInProof _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => JInvariantUnlikelyIntersections.J.symOfApply (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have hz0Impl : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have hPNat_2 : ∀ i, UnlikelyIntersections.upperHalfPlaneOfComplex (z0 i) = x0 i := by
    intro i
    show UnlikelyIntersections.upperHalfPlaneOfComplex (τ i : ℂ) = x0 i
    rw [discriminantIdentity_2 (τ i).coe_im_pos, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]
    exact hτ i
  let Y : I → idealMvPowerSeries := fun i => ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 i + s)) (analyticAtGtAdd_3 (hz0Impl i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show UnlikelyIntersections.upperHalfPlaneOfComplex (z0 i + 0) = x0 i
    rw [add_zero, hPNat_2]
  obtain ⟨Z, hZY, hMvPolynomial_44, hWittVector_19⟩ := mvPolynomialIdentity_66 mvPolynomialInProof x0 I hind halg Y hY
  choose H hHuv_2 idealBound_52 hH0 using fun k => ExistsEventuallyEqPowSmulNonzeroTheory.idealBound_2 (Z k)
  have hdata : ∀ k : Fin n, ∃ (m : ℕ+) (complexInProof_35 : ℂ → ℂ), AnalyticAt ℂ complexInProof_35 0 ∧ complexInProof_35 0 = 0 ∧
      (k ∈ I → m = 1 ∧ complexInProof_35 = id) ∧ ∀ᶠ u in 𝓝 0, UnlikelyIntersections.upperHalfPlaneOfComplex (z0 k + complexInProof_35 u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : instMulIdentityCard (Z k) =ᶠ[𝓝 0] fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from hZY ⟨k, hk⟩]
        exact ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq _ _
      filter_upwards [h1.symm.trans (idealBound_52 k)] with u hu
      simpa using hu
    · obtain ⟨m, complexInProof_35, hg, hg0, logHeightLeFinrank⟩ :=
        analyticAtEqPow_3 (hz0Impl k) (x0 k) (hPNat_2 k) (Z k) (hMvPolynomial_44 k) (H k) (idealBound_52 k)
      exact ⟨m, complexInProof_35, hg, hg0, fun h => absurd h hk, logHeightLeFinrank⟩
  choose m complexInProof_35 hZModIdentity_11 hIdealBound_3 hI logHeightLeFinrank using hdata
  let e : ℕ := ∏ k, (m k : ℕ)
  have hme : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let idealSpan_3 : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, idealSpan_3 k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (hme k)
  have hq0Impl : ∀ k, 0 < idealSpan_3 k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (hme k)) (m k).pos
  let colIdentity_3 : Fin n → ℂ → ℂ := fun k s => z0 k + complexInProof_35 k (s ^ idealSpan_3 k)
  have submoduleSize_26 : ∀ k ∈ I, ∀ s, colIdentity_3 k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : idealSpan_3 k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + complexInProof_35 k (s ^ idealSpan_3 k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ idealSpan_3 k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (idealSpan_3 k)).tendsto (0 : ℂ)
    rwa [zero_pow (hq0Impl k).ne'] at h1
  have hAnalyticAtIdentity_21 : ∀ k, AnalyticAt ℂ (colIdentity_3 k) 0 := fun k =>
    analyticAt_const.add ((hZModIdentity_11 k).comp_of_eq (analyticAt_id.pow _) (by simp [(hq0Impl k).ne']))
  have hZ0 : ∀ k, colIdentity_3 k 0 = z0 k := fun k => by simp [colIdentity_3, zero_pow (hq0Impl k).ne', hIdealBound_3 k]
  have hColIdentityEqPow : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), UnlikelyIntersections.upperHalfPlaneOfComplex (colIdentity_3 k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (logHeightLeFinrank k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (colIdentity_3 k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (colIdentity_3 k 0), 0 < w.im :=
      (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2).mem_nhds (by rw [hZ0]; exact hz0Impl k)
    exact (hAnalyticAtIdentity_21 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, hUniqueFactorizationMonoid⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (hHuv_2 k).eventually_analyticAt))
  have hMetricEqBy_3 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have hTe : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact hTe.eventually (Metric.ball_mem_nhds 0 hr)
  have hallImpl : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (UnlikelyIntersections.upperHalfPlaneOfComplex (colIdentity_3 k s) = H k (s ^ e) ∧ 0 < (colIdentity_3 k s).im ∧ AnalyticAt ℂ (colIdentity_3 k) s) :=
    hMetricEqBy_3.and (Filter.eventually_all.2 fun k =>
      (hColIdentityEqPow k).and ((hIm k).and (hAnalyticAtIdentity_21 k).eventually_analyticAt))
  obtain ⟨δ, hδ, hMetricEventuallyNhdsIffBall_2⟩ := Metric.eventually_nhds_iff_ball.1 hallImpl
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → IooCarrier → ℂ := fun k t => colIdentity_3 k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) mvPolynomialInProof) (t : IooCarrier),
      MvPolynomial.aeval (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := hMetricEventuallyNhdsIffBall_2 _ (hball t t.2)
    have h2 : (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((hMetricEventuallyNhdsIffBall_2 _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => colIdentity_3 k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (colIdentity_3 k) ((ρ * t : ℝ) : ℂ) := ((hMetricEventuallyNhdsIffBall_2 _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := colIdentity_3 k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (analyticAtGtMvPolynomial_3 H 0 (fun k => hHuv_2 k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have hinImpl : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have hLogEqAddNonneg : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have hCoeffMemSubring : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont hinImpl hLogEqAddNonneg
    have hG0Impl : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hCoeffMemSubring.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [hLogEqAddNonneg]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [hH0 k, hMvPolynomial_44 k]
      rw [h4]
    rw [← h3]
    exact hG0Impl
  · have hgerm : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : EvalEvalCondition) =
        ((0 : ℂ → ℂ) : EvalEvalCondition) := by
      rw [mvPolynomialAeval_24]
      have h1 : (fun k => ((H k : ℂ → ℂ) : EvalEvalCondition)) = fun k => ((Z k : idealMvPowerSeries) : EvalEvalCondition) := by
        funext k
        rw [← fIdentity_10 (Z k)]
        exact (Germ.coe_eq.2 (idealBound_52 k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left idealMvPowerSeries.subtype (toFunConst.comp (algebraMap mvPolynomialInProof ℂ)) Z F
      rw [hWittVector_19 F hF, map_zero] at h2
      exact h2.symm
    have hzeroImpl : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 hgerm
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => analyticAtGtMvPolynomial_3 H u (fun k => hUniqueFactorizationMonoid u hu k) F
    have hEqImpl := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hzeroImpl
    intro t
    rw [hQ F t]
    exact hEqImpl (hMetricEventuallyNhdsIffBall_2 _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show colIdentity_3 i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ colIdentity_3 i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [submoduleSize_26 i hi, submoduleSize_26 i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show colIdentity_3 i _ - colIdentity_3 i' _ = _
    rw [submoduleSize_26 i hi, submoduleSize_26 i' hi']
    ring

end

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory

namespace UnlikelyIntersections.Z.CoeImPosOneCoeTheory

theorem fractionRing_2 : UnlikelyIntersections.Z.IdealMvPolynomialCondition_55 := isNoetherianNoetherian_7 UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.faithfulSMulFaithfulSMulIffAlgebra UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.isAlgebraicAdjoin_13

end UnlikelyIntersections.Z.CoeImPosOneCoeTheory
