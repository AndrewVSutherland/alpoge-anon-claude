import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
import P.TranscendenceValuations.CurvePlaces.CountableNatEmbedding
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesCardSum
import P.TranscendenceValuations.CurvePlaces.Top

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace UniformPoints.AllUncountableTheory.Y
open MvPolynomial Set IntermediateField
open BoundedComplexity (matrixInProof_9 subringInProof_5 U xBound_3 matrixInProof_45)
open ValuationHeightToolkit (colLeSpan)
open DynamicalSetting (AlgebraicClosureCarrier)
open UniformPoints.S (totalDegreeGt_2)
open UniformPoints.W (Bd)
open Fintype (card)
open scoped Classical

theorem generalType_7 (uniformPoints_2 : UniformPoints.Y.MvPolynomialAdjoinCondition_3) (down : UniformBounds.SubringContainsSpecialLinear_2) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra AlgebraicClosureCarrier K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : colLeSpan AlgebraicClosureCarrier r' ≤ colLeSpan AlgebraicClosureCarrier r) (z : aeval w (natDegreeNeEval_2 r) = 0) (z' : aeval w' (natDegreeNeEval_2 r') = 0)
    (n : natDegreeNeEval_2 r ≠ 0) (d : ∀ m ∈ M, m none ≤ totalDegreeGt_2 K w) (gt : GT.GeneralType K W) : GT.GeneralType K W' := by
  obtain ⟨F, _, _, j, p, evalEqSuccAbove, rfl⟩ := gen (k := AlgebraicClosureCarrier) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := AlgebraicClosureCarrier) r'
  rw [comapIdentity_7, comapIdentity_7] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, fderivEqAdd, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', hGen_4, rfl⟩ := gen (k := F') w'
  let _ : Algebra AlgebraicClosureCarrier E' := ((algebraMap F' E').comp (algebraMap AlgebraicClosureCarrier F')).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier F' E' := .of_algebraMap_eq fun _ => rfl
  have e : natDegreeNeEval_2 (j ∘ p) = MvPolynomial.map (algebraMap F K) (natDegreeNeEval_2 p) := (mapMonomialEq (algebraMap F K) p).symm
  have e' : natDegreeNeEval_2 (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (natDegreeNeEval_2 p') := (mapMonomialEq (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := totalDegreeIffEval down fderivEqAdd t i z n gt
  refine up sub t' (uniformPoints_2 AlgebraicClosureCarrier F' E' F E M σ (natDegreeNeEval_2 X) p' p v' v tp' evalEqSuccAbove le hGen_4 fderivEqAdd (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((degreeOfLeD _ d).trans d1) g1)
  · rw [aevalIdentity_343]
    exact (low i' z').2
  · rw [aevalIdentity_343]
    exact (low i z).2
  · rwa [aevalIdentity_343]

def comapIdentity (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def bbImpl (s : ℕ) : ℕ := U 9 s + (s + 1) * (comapIdentity s + 2) ^ s + comapIdentity s + s
def valuationBound (s : ℕ) : ℕ := (bbImpl s + 1) ^ (s + 1)
def existsIsUnitFactorial_2 (s : ℕ) : ℕ := (bbImpl s + 9) * (valuationBound s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (existsIsUnitFactorial_2 s + 1)))))) ≤ UniformPoints.W.ackIterateSuccApply 7 (100 ^ 3) s := by
  have c : Bd 7 4 s (comapIdentity s) := .pow (.succImpl .subInProof_2) (.pow .ackBound (.add .subInProof_2 .ackBound))
  have u : Bd 7 203 s (U 9 s) := Bd.mono (UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 9 s)
  have c1 : Bd 7 200 s (comapIdentity s) := c.mono
  have c2 : Bd 7 204 s (comapIdentity s) := c.mono
  have b : Bd 7 206 s (bbImpl s) := .add (.add (.add u (.mul (.succImpl .subInProof_2) (.pow (.succImpl c1) .subInProof_2))) c2) .subInProof_2
  have m : Bd 7 208 s (valuationBound s) := .pow (.succImpl b) (.succImpl .subInProof_2)
  have b1Impl : Bd 7 208 s (bbImpl s) := b.mono
  have p : Bd 7 210 s (existsIsUnitFactorial_2 s) := .mul (.add b1Impl .ackBound) (.add m .subInProof_2)
  have g : Bd 7 212 s (99 * (existsIsUnitFactorial_2 s + 1)) := .mul .ackBound (.succImpl p)
  generalize 99 * (existsIsUnitFactorial_2 s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    matrixInProof_45 (b := 41) (matrixInProof_45 (b := 21) (matrixInProof_45 (b := 12) (matrixInProof_45 (b := 3) le_rfl)))
  exact Bd.mono (Bd.eNNRealIdentity (h.trans (UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 76 x)) g)

theorem topEqLam (s : ℕ) : s ≤ comapIdentity s ∧ bbImpl s < valuationBound s ∧ (U 9 s + 1) ^ s ≤ valuationBound s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ existsIsUnitFactorial_2 s ∧ valuationBound s + s ≤ existsIsUnitFactorial_2 s ∧
    (s + 2) * valuationBound s ≤ existsIsUnitFactorial_2 s ∧ U 9 s + (s + 1) * (comapIdentity s + 2) ^ s + comapIdentity s + s = bbImpl s := by
  have e : U 9 s + (s + 1) * (comapIdentity s + 2) ^ s + comapIdentity s + s = bbImpl s := rfl
  have a : (U 9 s + 1) ^ s ≤ valuationBound s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (va : UniformPoints.IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : UniformBounds.GeneralPosition.CutOutInWeight s X) (h : UniformBounds.GeneralPosition.Dominates e X) (supportEqUpdate : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (n2Impl : c ≤ B) (toNNRealSubmodule : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (natDegreeNeEval_2 (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (natDegreeNeEval_2 (co (some (some o)))) / aeval ξ (natDegreeNeEval_2 (co none))) ∧
      aeval (fun o => aeval ξ (natDegreeNeEval_2 (co (some o))) / aeval ξ (natDegreeNeEval_2 (co none))) (natDegreeNeEval_2 r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (natDegreeNeEval_2 r) = 0 ∧ natDegreeNeEval_2 r ≠ 0 ∧ (∀ m ∈ M', m none ≤ totalDegreeGt_2 K w) ∧ GT.GeneralType K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, latticeInProof_19, -, -, hW, submoduleInProof_24, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, hMonomialEqMemHomogeneousSubmodule, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (comapIdentity_7 j₀ ξ) P).symm.trans (latticeInProof_19 P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, mapDomainEqDegree, vAddRingChar, hw⟩ := uniformPoints_25 va K L₀ N s _ ξ cut hξ hMonomialEqMemHomogeneousSubmodule W gt ⟨j⟩
  obtain ⟨a, b, uniformPointsSucc, dbImpl, b0Impl, hab⟩ := hw j
  have argInProof : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := mapDomainEqDegree.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => mvPolynomialEqZero mapDomainEqDegree (.of_comp j i)
  obtain ⟨R, hR, inrGt, spanInsert⟩ : ∃ R, colLeSpan K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = totalDegreeGt_2 K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [argInProof] at ind dp ⊢
    exact uniformPoints_22 K L₀ N s _ ξ cut hξ hMonomialEqMemHomogeneousSubmodule c n1 (Fin d) a b (fun o => (uniformPointsSucc o).trans supportEqUpdate) (dbImpl.trans supportEqUpdate) ind dp
  have intermediateFieldFrame : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have R1Impl : R ∈ colLeSpan K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, matrixInProof_35, mulBoundInProof_3⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (dbImpl.trans supportEqUpdate).trans n2Impl
    | some o => exact ((uniformPointsSucc o).trans supportEqUpdate).trans n2Impl
  obtain ⟨M', optionEquivLeftCoeff, hBoxSpanInsert_2, hBoxSpanInsert⟩ := box (B := B) (fun _ : Unit => R) fun _ => spanInsert.trans toNNRealSubmodule
  have weierstrassCurve_3 : ∀ m ∈ M', m none ≤ totalDegreeGt_2 K w := fun m hm =>
    ((hBoxSpanInsert_2 m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (inrGt.trans_le (adjoinRangeLe j mapDomainEqDegree))
  have R2Impl : aeval w R = 0 := (comapIdentity_7 j w).le R1Impl
  rw [argInProof] at ind R1Impl
  have e1 : natDegreeNeEval_2 (co none) = b := mulBoundInProof_3 none
  have e2 : ∀ o, natDegreeNeEval_2 (co (some o)) = a o := fun o => mulBoundInProof_3 (some o)
  have e3Impl : natDegreeNeEval_2 (optionEquivLeftCoeff ()) = R := hBoxSpanInsert ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, optionEquivLeftCoeff (), hd, subgroupEquivEval submoduleInProof_24 mapDomainEqDegree, hξ,
    fun m hm => (matrixInProof_35 m hm).1, fun m hm => (hBoxSpanInsert_2 m hm).1, ?_⟩
  simp only [e1, e2, e3Impl]
  exact ⟨b0Impl, ind, R1Impl, vAddRingChar, mapDomainEqDegree.1, R2Impl, intermediateFieldFrame, weierstrassCurve_3, gt⟩

theorem algebraMapMemEval {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.GeneralType K W) : ∃ e, UniformBounds.GeneralPosition.Dominates e X := by
  obtain ⟨f, hf⟩ := mvPolynomialIdentity_6 d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have algebraicIndependentNeZero : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, fderivEqAdd, hvImpl⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext hvImpl
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v fderivEqAdd (.of_comp (adjoin K (range u)).val ?_) ((comapIdentity_7 (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact algebraicIndependentNeZero.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact algebraicIndependentNeZero
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (uniformPoints_2 : UniformPoints.Y.MvPolynomialAdjoinCondition_3) (down : UniformBounds.SubringContainsSpecialLinear_2) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition)
    (minimalPrimesInProof : BoundedComplexity.UncountableLogDetCondition) (cmp : BoundedComplexity.IntermediateFieldGeneralType) (idsInProof : BoundedComplexity.SubringIdealCondition) (va : UniformPoints.IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition) {K ι : Type} [Field K] [Algebra AlgebraicClosureCarrier K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) AlgebraicClosureCarrier)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, matrixInProof_9 s A) (hη : BoundedComplexity.MatrixSymCondition s η) (hκ : BoundedComplexity.subgroupInProof_4 (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (colLeSpan AlgebraicClosureCarrier η) κ)
    (h : UniformBounds.GeneralPosition.Dominates e (UniformPoints.Y.starIdentity_3 T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (powBoundInProof_3 : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, UniformBounds.GeneralPosition.Dominates e (UniformPoints.Y.starIdentity_3 T η) := by
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  have : Countable AlgebraicClosureCarrier := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  have cut : UniformBounds.GeneralPosition.CutOutInWeight s (UniformPoints.Y.starIdentity_3 T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (totalDegreeBound_4 κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [UniformPoints.Y.starIdentity_3, mem_setOf_eq, forall_mem_image, evalEqAeval_20]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, matrixInProof_35, hBoxSpanInsert_2, b0Impl, ind, R1Impl, vAddRingChar, submoduleInProof_59, R2Impl, intermediateFieldFrame, weierstrassCurve_3, gt⟩ :=
    first uniformPoints_25 uniformPoints_22 va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := vanishingIdealEqIdeal mNePolynomial coeffEqSign minimalPrimesInProof (g := g) (X := UniformPoints.Y.starIdentity_3 T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.smImpl (BoundedComplexity.subgroupInProof_4.self η)).normLeSingle ((xBound_3 20 _).trans (xBound_3 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (xBound_3 3 g).trans ((xBound_3 9 _).trans (xBound_3 9 _))
  have countableMvPolynomial : card M ≤ m := (finrankLeNcard matrixInProof_35).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (finrankLeNcard hBoxSpanInsert_2).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have twoInProof_3 : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) countableMvPolynomial) cM'
  generalize (s + 2) * m = q at powBoundInProof_3 twoInProof_3
  obtain ⟨c', smImpl, le'⟩ := elimBound_3 cmp idsInProof (fun k E _ _ _ _ _ _ => UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y.supIdentity k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, finiteIndexInProof, hFiniteIndexVanishingIdeal, -⟩ := mvPolynomialIdentity_8 (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have hAevalIffEval : ∀ P, aeval finiteIndexInProof P = 0 ↔ ∀ x ∈ UniformPoints.Y.starIdentity_3 T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 hFiniteIndexVanishingIdeal P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, UniformPoints.Y.starIdentity_3])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨algebraicIndependentNeZero, hR'⟩ := algebraicIndependentEqZero mNePolynomial coeffEqSign (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := UniformPoints.Y.starIdentity_3 T κ) (X' := UniformPoints.Y.starIdentity_3 T η) (ξ := ξ) (finiteIndexInProof := finiteIndexInProof)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (matrixInProof_35 m hm).trans_lt (by omega))
    (fun m hm => (hBoxSpanInsert_2 m hm).trans_lt (by omega)) (by omega) smImpl (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) hAevalIffEval b0Impl ind R1Impl
  refine algebraMapMemEval hAevalIffEval (fun o => natDegreeNeEval_2 (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o algebraicIndependentNeZero hR' fun W' _ _ v fderivEqAdd lieLeNorm toSubmoduleInProof =>
    generalType_7 uniformPoints_2 down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) vAddRingChar fderivEqAdd submoduleInProof_59 lieLeNorm (fun P hP => ?_) R2Impl toSubmoduleInProof intermediateFieldFrame weierstrassCurve_3 gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem uniformPoints_59 (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (uniformPoints_2 : UniformPoints.Y.MvPolynomialAdjoinCondition_3) (down : UniformBounds.SubringContainsSpecialLinear_2) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition)
    (minimalPrimesInProof : BoundedComplexity.UncountableLogDetCondition) (cmp : BoundedComplexity.IntermediateFieldGeneralType) (idsInProof : BoundedComplexity.SubringIdealCondition) : UniformPoints.Y.SubmoduleSubgroupCondition := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (existsIsUnitFactorial_2 s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow, mulLePow_4, coreInProof_4⟩ := topEqLam s
  have evalEqOne : N ≤ s := (Nat.le_add_left N _).trans hs
  have hMulEqLeTrans : (N + 1) * (comapIdentity s + 2) ^ N ≤ (s + 1) * (comapIdentity s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ evalEqOne) (Nat.pow_le_pow_right (Nat.succ_pos _) evalEqOne)
  have hDepthEqBy : (s + 2) ^ 2 ^ (N + 16) ≤ comapIdentity s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right evalEqOne 16))
  refine mid uniformPoints_25 uniformPoints_22 uniformPoints_2 down sub mNePolynomial coeffEqSign minimalPrimesInProof cmp idsInProof va (c := comapIdentity s) (B := bbImpl s) (m := valuationBound s) (g := 99 * (existsIsUnitFactorial_2 s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨hDepthEqBy, n1, ?_, hMulEqLeTrans.trans ?_, ?_⟩
  all_goals
    clear hMulEqLeTrans hDepthEqBy hκ
    omega

end UniformPoints.AllUncountableTheory.Y
