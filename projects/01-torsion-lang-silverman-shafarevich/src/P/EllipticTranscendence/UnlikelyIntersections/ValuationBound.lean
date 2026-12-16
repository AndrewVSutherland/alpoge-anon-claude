import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.CoeMcastModularForm
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.PolynomialEvalAddGt
import P.EllipticTranscendence.UnlikelyIntersections.Std

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.EffectiveCaseTorsionCondition

open JInvariantUnlikelyIntersections (DiscriminantCondition IsCMImpl mvPolynomialAeval_3)
open Classical

theorem subgroupEquivSubgroup {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B) (hPW : SubgroupMvPolynomialCondition_13)
    (matroidInProof_4 : UnlikelyIntersections.RamanujanTrdegSum) (hK2 : ModelClosedConditionCondition_2) (subgroupInProof_124 : subgroupInProof_7) (extInProof_14 : IntermediateFieldSubgroupEquiv) (n : ℕ) (ih : ∀ n' < n, DepConstantFamilyCondition n') :
    IntermediateFieldRangeCondition_3 n := by
  intro K0 hK0 x r polynomialPadicAlgCl_2 halg
  by_cases hrn : r < n
  · obtain ⟨x', T, subgroupEquiv_3, a, subgroupInProof_8, -, hDistBound_13, hrk, hT, hMvPolynomialEqZero, logHeightLeFinrank⟩ :=
      hK2 A B hA hU hPW n K0 hK0 x r hrn polynomialPadicAlgCl_2 halg
    rw [← hrk]
    refine extInProof_14 matroidInProof_4 n ih K0 hK0 x' r hDistBound_13 T subgroupEquiv_3 a subgroupInProof_8 hT hMvPolynomialEqZero ?_
    filter_upwards [logHeightLeFinrank] with m hm
    obtain ⟨hsh, g, z, lmulCharpoly_4, hz0Impl⟩ := hm
    exact ⟨hsh, g, z, lmulCharpoly_4, hz0Impl, subgroupInProof_124 matroidInProof_4 n K0 hK0 T subgroupEquiv_3 a (mvPolynomialInProof_169 subgroupInProof_8) g z (x' m) hsh lmulCharpoly_4 hz0Impl⟩
  · have h1 : (n : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast (not_lt.mp hrn)
    exact le_trans h1 le_self_add

theorem strongInductionOnInProof_2 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B) (hPW : SubgroupMvPolynomialCondition_13)
    (matroidInProof_4 : UnlikelyIntersections.RamanujanTrdegSum) (hK1 : submoduleMatrix_9) (hK2 : ModelClosedConditionCondition_2) (subgroupInProof_124 : subgroupInProof_7) (extInProof_14 : IntermediateFieldSubgroupEquiv) : ∀ n, DepConstantFamilyCondition n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact hK1 n (subgroupEquivSubgroup hA hU hPW matroidInProof_4 hK2 subgroupInProof_124 extInProof_14 n ih)

theorem ofFunInProof_4 : SubmoduleMatrixSubgroupCondition_4 := by
  intro matroidInProof_4 hK1 hK2 subgroupInProof_124 extInProof_14 A B hA hU hPW n
  exact strongInductionOnInProof_2 hA hU hPW matroidInProof_4 hK1 hK2 subgroupInProof_124 extInProof_14 n

theorem ofFunInProof_2 (z : ℂ) : DiscriminantCondition 1 z z := by
  obtain ⟨τ, hτ⟩ := JInvariantUnlikelyIntersections.J.symOfApply z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem univInr_2 {n : ℕ} (Y : Set (Fin n → ℂ)) : UnlikelyIntersections.CardIsCMCondition Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => ofFunInProof_2 (x i)⟩⟩

theorem nBound_46 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : UnlikelyIntersections.trdegMvPolynomial q ≤ n := by
  unfold UnlikelyIntersections.trdegMvPolynomial
  have h1 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
  have h2 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2] at h1
  have h3 := Cardinal.toNat_le_toNat h1 Cardinal.natCast_lt_aleph0
  simpa using h3

theorem infinitePlaceLeFinrank_2 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) :
    -(n : ℤ) ≤ UnlikelyIntersections.polynomialMvPolynomial_2 q ∧ UnlikelyIntersections.polynomialMvPolynomial_2 q ≤ n := by
  unfold UnlikelyIntersections.polynomialMvPolynomial_2
  have h1 : sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 q) r} ≤ n := Nat.sInf_le (univInr_2 _)
  have h2 := nBound_46 q
  generalize sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 q) r} = s at h1 ⊢
  generalize UnlikelyIntersections.trdegMvPolynomial q = d at h2 ⊢
  constructor <;> omega

theorem subsetIcc : UnlikelyIntersections.Z.OfFunCondition_2 := by
  intro hZImpl n p hp
  choose Qs hQs hcov using fun e : ℤ => hZImpl n p hp e
  refine Set.Finite.subset ((Finset.Icc (-(n : ℤ) + 1) (n + 1)).finite_toSet.biUnion
    fun e _ => (Qs e).finite_toSet) ?_
  rintro q ⟨hq, hpq, hopt⟩
  have hb := infinitePlaceLeFinrank_2 q
  obtain ⟨q', realInProof_98, realInProof_54⟩ := hcov (UnlikelyIntersections.polynomialMvPolynomial_2 q + 1) q hq hpq (by omega)
  have hOfFun_2 : q' = q := by
    by_contra hNeInProof
    have hlt : q' < q := lt_of_le_of_ne realInProof_54 hNeInProof
    have h1 := hopt q' (hQs _ q' realInProof_98).1 (hQs _ q' realInProof_98).2.1 hlt
    have h2 := (hQs _ q' realInProof_98).2.2
    omega
  rw [hOfFun_2] at realInProof_98
  exact Set.mem_biUnion (x := UnlikelyIntersections.polynomialMvPolynomial_2 q + 1)
    (by rw [Finset.coe_Icc, Set.mem_Icc]; constructor <;> omega) (Finset.mem_coe.mpr realInProof_98)


theorem existsHyNPos {N M : ℕ} {x y w : ℂ} (h1 : DiscriminantCondition N x y) (h2 : DiscriminantCondition M y w) :
    ∃ K : ℕ, DiscriminantCondition K x w :=
  JInvariantUnlikelyIntersections.J.hyNPos_7 N M x y w h1 h2

theorem isCM_3 {N : ℕ} {x y : ℂ} (h : DiscriminantCondition N x y) (hx : IsCMImpl x) : IsCMImpl y :=
  (JInvariantUnlikelyIntersections.J.hyNPos_4 N x y h).1 hx

theorem isCM_4 {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : DiscriminantCondition N x x) : IsCMImpl x :=
  (JInvariantUnlikelyIntersections.J.hyNPos x).2 ⟨N, hN, h⟩

theorem xMemAlgebraicClosure {x : ℂ} (hx : IsCMImpl x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (JInvariantUnlikelyIntersections.J.hyNPos x).1 hx
  exact JInvariantUnlikelyIntersections.C.polynomialEvalAddGt N hN x h

theorem countableIntermediateField_2 (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem intermediateFieldAdjoin_52 (s : Finset ℂ) : (IntermediateField.adjoin ℚ (s : Set ℂ)).FG := ⟨s, rfl⟩

theorem cardIff_6 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    OfFunCondition_3 x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, IsCMImpl (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, DiscriminantCondition N (x a) (x i) := by
  unfold OfFunCondition_3 UnlikelyIntersections.CardIsCMCondition
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem cardCardIffMem {n : ℕ} (ofFunInProof_13 : IdealMvPolynomialCondition_55) (ofFunInProof_10 : IdealMvPolynomialCondition_6) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : IsCMConditionCardCondition p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ mvPolynomialAeval_3 p, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N y i k := by
  intro i hi k hk N hallImpl
  obtain ⟨x, hxV, -, hxg⟩ := ofFunInProof_13 n p hp _ (countableIntermediateField_2 ∅)
  have hspImpl := (ofFunInProof_10 n p hp x hxV hxg).2
  have hrel := hallImpl x hxV
  have hle : OfFunCondition_3 x (T'.card - 1) := by
    rw [cardIff_6]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have hcmImpl : IsCMImpl (x i) := isCM_4 (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (isCM_3 (haM x hxV) hcmImpl)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := existsHyNPos hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 p) (T'.card - 1) := (hspImpl _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def mulIdentity_44 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem mulIdentityIdentity_6 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    mulIdentity_44 T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [mulIdentity_44]

noncomputable def cardInProof_70 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, DiscriminantCondition M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem cardLeOne_3 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (cardInProof_70 T' u t).card ≤ 1 := by
  unfold cardInProof_70
  split_ifs <;> simp

theorem mulIdentity_612 {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : IsCMCondition_6 (mvPolynomialAeval_3 p) T') {u : Fin n → ℂ} (hu : u ∈ mvPolynomialAeval_3 p) {r : ℕ} (hr : OfFunCondition_3 u r) :
    OfFunCondition_3 (mulIdentity_44 T' u) r := by
  rw [cardIff_6] at hr ⊢
  obtain ⟨matrixInProof_24, hTm, hspImpl⟩ := hr
  refine ⟨matrixInProof_24.biUnion (cardInProof_70 T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ matrixInProof_24, (cardInProof_70 T' u t).card ≤ ∑ _t ∈ matrixInProof_24, 1 :=
          Finset.sum_le_sum fun t _ => cardLeOne_3 T' u t
      _ = matrixInProof_24.card := by simp
  · rcases hspImpl (T'.equivFin.symm j) with hcmImpl | ⟨t, ht, N, hN⟩
    · exact Or.inl hcmImpl
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold cardInProof_70
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [mulIdentityIdentity_6]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, DiscriminantCondition M (u b) (u t)
        · obtain ⟨K, hK⟩ := existsHyNPos h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold cardInProof_70
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [mulIdentityIdentity_6]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (isCM_3 hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem isAlgebraicInProof_26 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (S2Impl : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ S2Impl) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic S2Impl y := by
  let i : S1 →+* S2Impl :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, hAlgebraicNumbersDivisibility⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hAlgebraicNumbersDivisibility
  have hc : (algebraMap S2Impl ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact hAlgebraicNumbersDivisibility

theorem rangeIsAlgebraic_2 {n : ℕ} (subgroupInProof_18 : PrimesSubCondition) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : IsCMCondition_6 (mvPolynomialAeval_3 p) T') {u : Fin n → ℂ} (hu : u ∈ mvPolynomialAeval_3 p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (mulIdentity_44 T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (mulIdentity_44 T' u)) with hE
  let MatrixMulApplyCondition : IntermediateField E ℂ := algebraicClosure E ℂ
  have hmemE : ∀ z ∈ E, z ∈ MatrixMulApplyCondition := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ MatrixMulApplyCondition := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have hEb : ∀ y : ℂ, IsAlgebraic MatrixMulApplyCondition y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let intermediateFieldAlgebraicNumbers_3 : IntermediateField JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ :=
    { carrier := (MatrixMulApplyCondition : Set ℂ)
      mul_mem' := fun ha hb => MatrixMulApplyCondition.mul_mem ha hb
      one_mem' := MatrixMulApplyCondition.one_mem
      add_mem' := fun ha hb => MatrixMulApplyCondition.add_mem ha hb
      zero_mem' := MatrixMulApplyCondition.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => MatrixMulApplyCondition.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, mulIdentityIdentity_6 T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hmemE _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (xMemAlgebraicClosure hc))
    · have h1 := subgroupInProof_18 M (u a) (u j) (haM u hu)
      have hua : u a ∈ MatrixMulApplyCondition := hmemE _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, mulIdentityIdentity_6 T' u a ha⟩)
      have hle : IntermediateField.adjoin JInvariantUnlikelyIntersections.AlgebraicNumbersImpl {u a} ≤ intermediateFieldAlgebraicNumbers_3 :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact hEb _ (isAlgebraicInProof_26 _ MatrixMulApplyCondition (fun z hz => hle hz) h1)

theorem rangeBound_32 {n : ℕ} (ofFunInProof_11 : UnlikelyIntersections.S.valuationEqExp_2) (subgroupInProof_18 : PrimesSubCondition) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : IsCMCondition_6 (mvPolynomialAeval_3 p) T') {u : Fin n → ℂ} (hu : u ∈ mvPolynomialAeval_3 p)
    (K0 : IntermediateField ℚ ℂ) :
    UnlikelyIntersections.setTrdeg K0 (Set.range u) ≤ UnlikelyIntersections.setTrdeg K0 (Set.range (mulIdentity_44 T' u)) := by
  have h := ofFunInProof_11 K0 ℂ (Set.range u) (Set.range (mulIdentity_44 T' u)) (rangeIsAlgebraic_2 subgroupInProof_18 hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem mvPolynomialEqFilter {K0 : Type} [Field K0] [Algebra K0 ℂ] [Algebra K0 (DualNumberInProof ℂ)]
    (h0 : ∀ a : K0, algebraMap K0 (DualNumberInProof ℂ) a =
      (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ a) : DualNumberInProof ℂ))
    {σ : Type} (v : σ → ℕ → ℂ) (F : MvPolynomial σ K0) :
    MvPolynomial.aeval (fun a => (Filter.Germ.ofFun (v a) : DualNumberInProof ℂ)) F =
      (Filter.Germ.ofFun (fun m => MvPolynomial.aeval (fun a => v a m) F) : DualNumberInProof ℂ) := by
  induction F using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.aeval_C, h0]
  next f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  next f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf]
    rfl

theorem algebraicIndependentLeD {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (v : ι → L)
    (d : ℕ) (hDepPos_3 : ∀ S : Finset ι, S.card = d + 1 → ¬ AlgebraicIndependent K (fun a : S => v a)) :
    (AlgebraicIndependent.matroid K L).eRk (Set.range v) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis' (Set.range v)
  have hIc := hI.encard_eq_eRk
  have hk : ((d + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    rw [hIc]
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨J, hJI, hJcImpl⟩ := Set.exists_subset_encard_eq hk
  have hAlgebraicIndependentIdentity : AlgebraicIndependent K (fun z : J => (z : L)) := hI.indep.subset hJI
  have hJvImpl : J ⊆ Set.range v := hJI.trans hI.subset
  have hFiniteRangeIdentity_2 : J.Finite := Set.finite_of_encard_eq_coe hJcImpl
  have hJne : J.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [hJcImpl]; simp)
  obtain ⟨z0, hz0Impl⟩ := hJne
  obtain ⟨i0, -⟩ := hJvImpl hz0Impl
  have : Nonempty ι := ⟨i0⟩
  have hg : ∀ z ∈ J, v (Function.invFun v z) = z := fun z hz => Function.invFun_eq (hJvImpl hz)
  let S : Finset ι := hFiniteRangeIdentity_2.toFinset.image (Function.invFun v)
  have hinj : Set.InjOn (Function.invFun v) J := fun z hz z' hz' h => by
    rw [← hg z hz, ← hg z' hz', h]
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj)]
    have h1 := hFiniteRangeIdentity_2.encard_eq_coe_toFinset_card
    rw [hJcImpl] at h1
    exact_mod_cast h1.symm
  apply hDepPos_3 S hS
  have hS' : ∀ a ∈ S, v a ∈ J ∧ Function.invFun v (v a) = a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hzJ : z ∈ J := (Set.Finite.mem_toFinset hFiniteRangeIdentity_2).mp hz
    rw [hg z hzJ]
    exact ⟨hzJ, rfl⟩
  let φ : S → J := fun a => ⟨v a, (hS' a.1 a.2).1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : v a = v b := congrArg Subtype.val h
    apply Subtype.ext
    change a = b
    rw [← (hS' a ha).2, ← (hS' b hb).2, h1]
  exact hAlgebraicIndependentIdentity.comp φ hφ

theorem rangeLeD {K0 : IntermediateField ℚ ℂ} {m : ℕ} (x : ℕ → Fin m → ℂ) (d : ℕ)
    (hDepPos_3 : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ F : MvPolynomial S K0, F ≠ 0 ∧
      ∀ k, MvPolynomial.aeval (fun a : S => x k a) F = 0) :
    letIDualNumber K0 (Set.range (dualNumber_8 x)) ≤ d := by
  letI : Algebra K0 (DualNumberInProof ℂ) := (dualNumber_6.comp (algebraMap K0 ℂ)).toAlgebra
  refine algebraicIndependentLeD (K := K0) (dualNumber_8 x) d ?_
  intro S hS hind
  obtain ⟨F, hF, hFMemDep⟩ := hDepPos_3 S hS
  apply hF
  refine (algebraicIndependent_iff.mp hind) F ?_
  have h1 := mvPolynomialEqFilter (K0 := K0) (fun _ => rfl) (fun (a : S) (k : ℕ) => x k a) F
  have h2 : (fun a : S => dualNumber_8 x a) =
      (fun a : S => (Filter.Germ.ofFun (fun k => x k a) : DualNumberInProof ℂ)) := rfl
  rw [h2, h1]
  simp only [hFMemDep]
  rfl

theorem existsIsAlgebraicSubfield {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = UnlikelyIntersections.trdegMvPolynomial p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have hcon' : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra hNeInProof
    apply hcon' G hNeInProof
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have htrImpl : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt htrImpl Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold UnlikelyIntersections.trdegMvPolynomial at hS
  omega

theorem degreeBoundInProof_2 {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ mvPolynomialAeval_3 q) : y ∈ mvPolynomialAeval_3 p := fun F hF => hy F (h hF)

theorem cardMvPolynomial_4 {n : ℕ} (ofFunInProof_13 : IdealMvPolynomialCondition_55) (ofFunInProof_10 : IdealMvPolynomialCondition_6) (subgroupInProof_18 : PrimesSubCondition) (ofFunInProof_11 : UnlikelyIntersections.S.valuationEqExp_2) (ofFunInProof_12 : OfFunCondition_4)
    (hC : ∀ n : ℕ, DepConstantFamilyCondition n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (T' : Finset (Fin n)) (hT' : IsCMConditionCardCondition p T') (q : ℕ → Ideal (MvPolynomial (Fin n) ℂ))
    (hq : ∀ m, (q m).IsPrime) (hpq : ∀ m, p ≤ q m)
    (hDLtQ : ∀ m, UnlikelyIntersections.polynomialMvPolynomial_2 (q m) < UnlikelyIntersections.polynomialMvPolynomial_2 p)
    (hno : ∀ m : ℕ, ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ m, ¬ ∀ y ∈ mvPolynomialAeval_3 (q m), JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N y i k) : False := by
  have hG : ∀ S : Finset (Fin T'.card), ∃ G : MvPolynomial S ℂ, S.card = UnlikelyIntersections.trdegMvPolynomial p + 1 →
      G ≠ 0 ∧ MvPolynomial.rename (fun a : S => (T'.equivFin.symm a : Fin n)) G ∈ p := by
    intro S
    by_cases hS : S.card = UnlikelyIntersections.trdegMvPolynomial p + 1
    · obtain ⟨G, h1, h2⟩ := existsIsAlgebraicSubfield p (fun a => (T'.equivFin.symm a : Fin n)) S hS
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose G hG using hG
  let CsImpl : Finset ℂ := Finset.univ.biUnion (fun S => (G S).coeffs)
  let K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (CsImpl : Set ℂ)
  have hIsCompactEqBy : Countable K0 := countableIntermediateField_2 CsImpl
  have hOfFun_5 : K0.FG := intermediateFieldAdjoin_52 CsImpl
  have hx := fun m => ofFunInProof_13 n (q m) (hq m) K0 hIsCompactEqBy
  choose x hxV hAlgebraMapIdentity_157 hxg using hx
  have hxp : ∀ m, x m ∈ mvPolynomialAeval_3 p := fun m => degreeBoundInProof_2 (hpq m) (hxV m)
  have hrrImpl : ∀ m, sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 (q m)) r} < n + 1 := fun m =>
    Nat.lt_succ_of_le (Nat.sInf_le (univInr_2 _))
  have hww : ∀ m, UnlikelyIntersections.trdegMvPolynomial (q m) < n + 1 := fun m => Nat.lt_succ_of_le (nBound_46 (q m))
  obtain ⟨⟨normLeC, wbImpl⟩, hrw⟩ := ofFunInProof_12 (Fin (n + 1) × Fin (n + 1))
    (fun m => (⟨sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 (q m)) r}, hrrImpl m⟩, ⟨UnlikelyIntersections.trdegMvPolynomial (q m), hww m⟩))
  have hSInfIdentity : ∀ᶠ m in hyp, sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 (q m)) r} = normLeC.val ∧
      UnlikelyIntersections.trdegMvPolynomial (q m) = wbImpl.val := by
    filter_upwards [hrw] with m hm
    rw [Prod.mk.injEq] at hm
    exact ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
  let x' : ℕ → Fin T'.card → ℂ := fun m => mulIdentity_44 T' (x m)
  have polynomialPadicAlgCl_2 : RangeCondition_4 K0 x' normLeC.val wbImpl.val := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hSInfIdentity] with m hm
      refine ⟨?_, ?_⟩
      · have hNeInProof : {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 (q m)) r}.Nonempty := ⟨n, univInr_2 _⟩
        have h1 := Nat.sInf_mem hNeInProof
        rw [hm.1] at h1
        have h2 := ((ofFunInProof_10 n (q m) (hq m) (x m) (hxV m) (hxg m)).2 normLeC.val).mp h1
        exact mulIdentity_612 hT'.1 (hxp m) h2
      · rw [← hm.2]
        exact (hAlgebraMapIdentity_157 m).trans (rangeBound_32 ofFunInProof_11 subgroupInProof_18 hT'.1 (hxp m) K0)
    · intro N a b hab
      have logHeightLeFinrank : ∀ᶠ m in hyp, N ≤ m :=
        Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N)
      filter_upwards [logHeightLeFinrank] with m hm hmodImpl
      refine hno m _ (T'.equivFin.symm a).2 _ (T'.equivFin.symm b).2 N hm fun y hy => ⟨?_, ?_⟩
      · exact (ofFunInProof_10 n (q m) (hq m) (x m) (hxV m) (hxg m)).1 N _ _ hmodImpl y hy
      · intro hab'
        have hAEqEquivFin : a = b := T'.equivFin.symm.injective (Subtype.ext hab')
        rcases hab with h | h
        · exact absurd hAEqEquivFin h
        · exact h
  have hC' := hC T'.card K0 hOfFun_5 x' normLeC.val wbImpl.val polynomialPadicAlgCl_2
  have hrk : letIDualNumber K0 (Set.range (dualNumber_8 x')) ≤ UnlikelyIntersections.trdegMvPolynomial p := by
    refine rangeLeD x' (UnlikelyIntersections.trdegMvPolynomial p) fun S hS => ?_
    obtain ⟨h1, h2⟩ := hG S hS
    have hsub : ((G S).coeffs : Set ℂ) ⊆ Set.range (algebraMap K0 ℂ) := fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, hc⟩))⟩, rfl⟩
    obtain ⟨F, hF⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    refine ⟨F, fun hF0 => ?_, fun k => ?_⟩
    · rw [hF0, map_zero] at hF
      exact h1 hF.symm
    · rw [← MvPolynomial.aeval_map_algebraMap (A := ℂ), hF]
      have h3 : (fun a : S => x' k a) = (x k ∘ fun a : S => (T'.equivFin.symm a : Fin n)) := rfl
      rw [h3, ← MvPolynomial.aeval_rename]
      exact hxV k _ (hpq k h2)
  obtain ⟨m, hm⟩ := hSInfIdentity.exists
  have h1 := hDLtQ m
  unfold UnlikelyIntersections.polynomialMvPolynomial_2 at h1
  rw [hm.1, hm.2, ← hT'.2] at h1
  have h2 : ((T'.card + wbImpl.val : ℕ) : ℕ∞) ≤ ((normLeC.val + UnlikelyIntersections.trdegMvPolynomial p : ℕ) : ℕ∞) := by
    push_cast
    exact hC'.trans (add_le_add le_rfl hrk)
  have h3 : T'.card + wbImpl.val ≤ normLeC.val + UnlikelyIntersections.trdegMvPolynomial p := by exact_mod_cast h2
  omega

theorem hTIdeal (ofFunInProof_13 : IdealMvPolynomialCondition_55) (ofFunInProof_10 : IdealMvPolynomialCondition_6) (subgroupInProof_18 : PrimesSubCondition) (ofFunInProof_11 : UnlikelyIntersections.S.valuationEqExp_2) (ofFunInProof_12 : OfFunCondition_4) : IdealMvPolynomialCondition_5 := by
  intro hC n p hp T' hT'
  refine ⟨cardCardIffMem ofFunInProof_13 ofFunInProof_10 p hp T' hT', ?_⟩
  by_contra hcon
  have hq : ∀ X : ℕ, ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ p ≤ q ∧
      UnlikelyIntersections.polynomialMvPolynomial_2 q < UnlikelyIntersections.polynomialMvPolynomial_2 p ∧
        ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ X, ¬ ∀ y ∈ mvPolynomialAeval_3 q, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N y i k := by
    intro X
    by_contra h'
    apply hcon
    refine ⟨X, fun q hq hpq hDLtQ => ?_⟩
    by_contra h''
    exact h' ⟨q, hq, hpq, hDLtQ, fun i hi k hk N hN hallImpl => h'' ⟨i, hi, k, hk, N, hN, hallImpl⟩⟩
  choose q hqp hpq hDLtQ hno using hq
  exact cardMvPolynomial_4 ofFunInProof_13 ofFunInProof_10 subgroupInProof_18 ofFunInProof_11 ofFunInProof_12 hC p T' hT' q hqp hpq hDLtQ hno

noncomputable def mvPolynomialInProof_833 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (MvPolynomial.X k) Φ

theorem mvPolynomialEqPolynomial_35 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) (y : Fin n → ℂ) :
    MvPolynomial.eval y (mvPolynomialInProof_833 Φ i k) = Polynomial.evalEval (y i) (y k) Φ := by
  unfold mvPolynomialInProof_833
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval y).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
        Polynomial.evalRingHom (y i) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [hc]
  induction Φ using Polynomial.induction_on with
  | C a => simp [Polynomial.evalEval]
  | add f g hf hg => simp only [Polynomial.eval₂_add, hf, hg, Polynomial.evalEval_add]
  | monomial k a _ => simp [Polynomial.evalEval]

theorem gMemP {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime)
    (F : MvPolynomial (Fin n) ℂ) (hF : ∀ y ∈ mvPolynomialAeval_3 q, MvPolynomial.eval y F = 0) : F ∈ q := by
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q
  rw [hq.radical] at h
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simpa [MvPolynomial.coe_aeval_eq_eval] using hF y hy

theorem notNonemptyIffEqEmptyMvPolynomial {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) :
    (mvPolynomialAeval_3 q).Nonempty := by
  by_contra hNeInProof
  rw [Set.not_nonempty_iff_eq_empty] at hNeInProof
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ q :=
    gMemP hq 1 (fun y hy => by rw [hNeInProof] at hy; exact absurd hy (Set.notMem_empty y))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem existsUnivInrSInfMem {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', IsCMConditionCardCondition p T' := by
  have hNeInProof : {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 p) r}.Nonempty := ⟨n, univInr_2 _⟩
  obtain ⟨T, hT, hspImpl⟩ := Nat.sInf_mem hNeInProof
  exact ⟨T, hspImpl, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, hspImpl⟩)⟩

theorem isPrimeIdeal {n : ℕ} (hO1 : IdealMvPolynomialCondition_78) (e : ℤ) (p : Ideal (MvPolynomial (Fin n) ℂ)) :
    p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ UnlikelyIntersections.polynomialMvPolynomial_2 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → UnlikelyIntersections.polynomialMvPolynomial_2 q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  intro hp
  by_cases hd : UnlikelyIntersections.polynomialMvPolynomial_2 p < e
  · refine ⟨{p}, ?_, fun q _ hpq _ => ⟨p, Finset.mem_singleton_self p, hpq⟩⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hp, le_rfl, hd⟩
  rw [not_lt] at hd
  obtain ⟨T', hT'⟩ := existsUnivInrSInfMem p
  obtain ⟨hno, X, hX⟩ := hO1 n p hp T' hT'
  let S : Finset (Fin n × Fin n × ℕ) :=
    (T' ×ˢ T' ×ˢ Finset.Icc 1 X).filter (fun a => a.1 = a.2.1 → 2 ≤ a.2.2)
  have key : ∀ a ∈ S, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ UnlikelyIntersections.polynomialMvPolynomial_2 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → UnlikelyIntersections.polynomialMvPolynomial_2 q < e →
          (∀ y ∈ mvPolynomialAeval_3 q, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition a.2.2 y a.1 a.2.1) → ∃ q' ∈ Qs, q' ≤ q := by
    rintro ⟨i, k, N⟩ ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨hi, hk, hN1, -⟩, hcondImpl⟩ := ha
    obtain ⟨Φ, -, hΦ⟩ := JInvariantUnlikelyIntersections.J.coeMcast N hN1
    let I : Ideal (MvPolynomial (Fin n) ℂ) := p ⊔ Ideal.span {mvPolynomialInProof_833 Φ i k}
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have hnot : mvPolynomialInProof_833 Φ i k ∉ p := by
      intro hmem
      refine hno i hi k hk N fun y hy => ⟨?_, hcondImpl⟩
      have h0 := hy _ hmem
      rw [← hΦ, ← mvPolynomialEqPolynomial_35]
      simpa [MvPolynomial.coe_aeval_eq_eval] using h0
    have key2Impl : ∀ P ∈ hfin.toFinset, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ UnlikelyIntersections.polynomialMvPolynomial_2 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → P ≤ q → UnlikelyIntersections.polynomialMvPolynomial_2 q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      have hPprime : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hpP : p ≤ P := le_trans le_sup_left hIP
      have hPowBound_123 : mvPolynomialInProof_833 Φ i k ∈ P :=
        hIP (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hnot (h ▸ hPowBound_123))
      obtain ⟨Qs, h1, h2⟩ := ih P hlt hPprime
      exact ⟨Qs, fun q hq => ⟨(h1 q hq).1, hlt.le.trans (h1 q hq).2.1, (h1 q hq).2.2⟩, h2⟩
    choose f hf1 hf2 using key2Impl
    refine ⟨hfin.toFinset.attach.biUnion (fun P => f P.1 P.2), ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨P, -, hqPImpl⟩ := hq
      exact hf1 P.1 P.2 q hqPImpl
    · intro q hq hpq hDLtQ hrel
      have hQExpansionIdentity_3 : mvPolynomialInProof_833 Φ i k ∈ q := by
        refine gMemP hq _ fun y hy => ?_
        rw [mvPolynomialEqPolynomial_35, hΦ]
        exact (hrel y hy).1
      have hIq : I ≤ q := sup_le hpq (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hQExpansionIdentity_3)
      obtain ⟨P, hPmin, realInProof_31⟩ := Ideal.exists_minimalPrimes_le hIq
      have hMvPolynomialIdentity_4 : P ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hPmin
      obtain ⟨q', hSubmoduleIdentity_39, realInProof_54⟩ := hf2 P hMvPolynomialIdentity_4 q hq realInProof_31 hDLtQ
      exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨P, hMvPolynomialIdentity_4⟩, Finset.mem_attach _ _, hSubmoduleIdentity_39⟩, realInProof_54⟩
  choose g hg1 hg2 using key
  refine ⟨S.attach.biUnion (fun a => g a.1 a.2), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨a, -, hqa⟩ := hq
    exact hg1 a.1 a.2 q hqa
  · intro q hq hpq hDLtQ
    obtain ⟨i, hi, k, hk, N, hNX, hrel⟩ := hX q hq hpq (lt_of_lt_of_le hDLtQ hd)
    obtain ⟨y0Impl, hy0⟩ := notNonemptyIffEqEmptyMvPolynomial hq
    have hN1 : 1 ≤ N := (hrel y0Impl hy0).logBound_2
    have hmem : ((i, k, N) : Fin n × Fin n × ℕ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi, hk, hN1, hNX⟩, (hrel y0Impl hy0).2⟩
    obtain ⟨q', hOfFun_9, realInProof_54⟩ := hg2 _ hmem q hq hpq hDLtQ hrel
    exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, hOfFun_9⟩, realInProof_54⟩

theorem ofFunInProof_6 : UnlikelyIntersections.Z.OfFunCondition := fun hO1 _ p hp e => isPrimeIdeal hO1 e p hp

noncomputable def valuationBound {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem valuationBoundIsPrime {n : ℕ} (x : Fin n → ℂ) : (valuationBound x).IsPrime := RingHom.ker_isPrime _

theorem yEqX_3 {n : ℕ} {x y : Fin n → ℂ} (hy : y ∈ mvPolynomialAeval_3 (valuationBound x)) : y = x := by
  funext i
  have h := hy (MvPolynomial.X i - MvPolynomial.C (x i)) (by simp [valuationBound, RingHom.mem_ker])
  simpa [sub_eq_zero] using h

theorem valuationBoundBound_9 {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ} (hx : x ∈ mvPolynomialAeval_3 p) :
    p ≤ valuationBound x := by
  intro F hF
  have h := hx F hF
  simpa [valuationBound, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h

theorem xMembership_52 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (h : q ≤ valuationBound x) : x ∈ mvPolynomialAeval_3 q := by
  intro F hF
  have h' := h hF
  simpa [valuationBound, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h'

theorem valuationBoundNonpos {n : ℕ} {x : Fin n → ℂ} (hcmImpl : ∀ i, IsCMImpl (x i)) :
    UnlikelyIntersections.polynomialMvPolynomial_2 (valuationBound x) ≤ 0 := by
  have h0 : UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 (valuationBound x)) 0 :=
    ⟨∅, by simp, fun i => Or.inl ⟨x i, hcmImpl i, fun y hy => by rw [yEqX_3 hy]⟩⟩
  have hs : sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 (valuationBound x)) r} = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
  unfold UnlikelyIntersections.polynomialMvPolynomial_2
  rw [hs]
  simp

theorem hqValuationBound : UnlikelyIntersections.Z.OfFunCondition_5 := by
  intro hZImpl A B hA hU n p hp
  obtain ⟨Qs, hQs, hcov⟩ := hZImpl A B hA hU n p hp 1
  refine ⟨Qs, fun q hq => ⟨(hQs q hq).1, (hQs q hq).2.1, ?_⟩, ?_⟩
  · have := (hQs q hq).2.2
    omega
  · intro x hx hcmImpl
    obtain ⟨q', hq', hle⟩ := hcov (valuationBound x) (valuationBoundIsPrime x) (valuationBoundBound_9 hx)
      (lt_of_le_of_lt (valuationBoundNonpos hcmImpl) one_pos)
    exact ⟨q', hq', xMembership_52 hle⟩

theorem ofFunInProof_9 : UnlikelyIntersections.Z.SubmoduleMatrixSubgroupCondition_2 := by
  intro realInProof_153 matroidInProof_4 logHeightInProof_11 hK1 hK2 subgroupInProof_124 extInProof_14 hO1 hO2 A B hA hU
  exact hO2 (hO1 (strongInductionOnInProof_2 hA hU (logHeightInProof_11 realInProof_153) matroidInProof_4 hK1 hK2 subgroupInProof_124 extInProof_14))

theorem ofFunInProof_7 : UnlikelyIntersections.Z.SubmoduleMatrixSubgroupCondition := by
  intro realInProof_153 matroidInProof_4 logHeightInProof_11 hK1 hK2 subgroupInProof_124 extInProof_14 hO1 hO2 ofFunInProof_14 A B hA hU
  exact ofFunInProof_14 (hO2 (hO1 (strongInductionOnInProof_2 hA hU (logHeightInProof_11 realInProof_153) matroidInProof_4 hK1 hK2 subgroupInProof_124 extInProof_14)))

theorem ofFunInProof_5 : UnlikelyIntersections.Z.SubmoduleMatrixSubgroupCondition_5 := by
  intro realInProof_153 matroidInProof_4 logHeightInProof_11 hK1 hK2 subgroupInProof_124 extInProof_14 hO1 hO2 hAO
  exact hAO (ofFunInProof_9 realInProof_153 matroidInProof_4 logHeightInProof_11 hK1 hK2 subgroupInProof_124 extInProof_14 hO1 hO2)

end UnlikelyIntersections.Z.EffectiveCaseTorsionCondition
