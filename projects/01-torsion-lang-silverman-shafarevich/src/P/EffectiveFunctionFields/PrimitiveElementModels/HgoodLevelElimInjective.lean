module

public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionArithmetic
public import P.EffectiveFunctionFields.PrimitiveElementModels.ElimInjective
public import P.EffectiveFunctionFields.PrimitiveElementModels.AevalPolynomial
public import P.EffectiveFunctionFields.PrimitiveElementModels.IsIntegralAdjoin
public import P.EffectiveFunctionFields.PrimitiveElementModels.IterateSuccApply
public import P.EffectiveFunctionFields.PrimitiveElementModels.HpqPrim
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype

namespace ArithmeticAbelianHeightsCondition_55

theorem algOfSizeGtElim {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : AlgOfSize g y x) :
    AlgOfSize g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, hvImpl⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (boundedDegree_2 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [hvImpl, map_zero]

theorem isIntegralAdjoin_57 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem algOfSizeAeval {G : ℕ → ℕ} (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {ι : Type} (v : ι → E.K) {g : ℕ}
    (hvImpl : ∀ o, AlgOfSize g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : Bounded g p) :
    AlgOfSize (G g) E.y (aeval v p) := by
  refine (toSInProof E g ι).1 v _ hvImpl ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using boundedDegreeMvPolynomial_22 (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem existsCone_2 (hA : CharZeroTranscendentalCondition_15) (hB : CharZeroTranscendentalCondition_13) (hC : TranscendentalPolynomialCondition)
    (hD : ValuationConditionArithmetic_5) {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : Arithmetic.AbelianHeights.ThetaNullHeight.BallEtaleSizedIteratesData G) (E : FieldCharZeroCharZeroQuotData) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.FamImpl s w) (hcard : card α + card β + ρ ≤ s) (expInProof_156 : w ∘ θ ∘ T = E.y)
    (honeImpl : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (hZImpl : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := honeImpl
  obtain ⟨⟨⟨-, toSInProof, -, hMem_2, quotInProof_4, -, -, -, -, -, hInt, -⟩, -⟩, -, -, hNS, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z hZImpl
  let E' : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := encodeBound Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have hMulEqAlgebraMap : ∀ o, AlgOfSize s E'.y (lt o) := by
    rintro (_ | l)
    · exact algOfSize hs1 (algOfSize_3 E'.y none)
    · exact algOfSizeGtElim Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, Bounded 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (boundedDegree_2 (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have hBoundedDegreeIdentity_16 : ∀ g : ℕ, Bounded g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using boundedDegreeMvPolynomial_22 (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := isHomogeneousEqEval_2 ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := isHomogeneousEqEval_2 ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with toSInProof_2
  have hspImpl : ∀ q, Bounded (s + 3) (sp q) := fun q =>
    boundedDegree_15 (by omega) (boundedDegree_25 (boundedDegree_25 (boundedDegree_25 (hX1 _) (hX1 _))
      (boundedDegree_28 (hX1 _) ρ)) (hX1 _))
  have hAevalIdentity_111 : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [toSInProof_2, hpr, isHomogeneousEqEval_2]
  set normEqCastGt : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with toSInProof_3
  have hBoundedDegreeEqBy_7 : ∀ o, Bounded (s + 3) (normEqCastGt o) := by
    rintro (_ | l)
    · exact boundedDegree_15 (by omega) (hX1 none)
    · exact boundedDegree_15 (by omega) (boundedDegree_25 (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with submoduleInProof_696
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with algebraMapInProof_213
  have hAevalIdentity_208 : ∀ o, aeval lt (normEqCastGt o) = xs o := by
    rintro (_ | l) <;> simp [toSInProof_3, algebraMapInProof_213, submoduleInProof_696, hlt, encodeBound]
  have hAlgOfSizeIdentity_53 : ∀ o, AlgOfSize (s + 3) E'.y (lt o) := fun o => algOfSize (by omega) (hMulEqAlgebraMap o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), Bounded (s + 3) p → AlgOfSize (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => algOfSizeAeval toSInProof E' lt hAlgOfSizeIdentity_53 p hp
  set g1 := G^[4] s with hg1
  have hAddEqValuationCondition : G (s + 3) ≤ g1 := ValuationCondition.powBoundInProof_4 hG (i := 3) (ValuationCondition.addLeMax hG 3 s)
  have hOneLeSqrtIdentity : s ≤ g1 := ValuationCondition.bLePow hG 4 s
  have hCardinalEqCard : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((ValuationCondition.addLeMax hG 1 s).trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl))
  have hCardEqBy_21 : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      ValuationCondition.mulLeMax hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      ValuationCondition.mulLeMax hG h1 (by have := ValuationCondition.bLePow hG 1 s; omega)
    exact h2.trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl)
  have cardInProof_137 : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((ValuationCondition.addLeMax hG 1 s).trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl))
  have hPrimeIdentity_5 : E'.FamImpl g1 pr := ⟨hCardinalEqCard, hCardEqBy_21, fun q => algOfSize hAddEqValuationCondition (by rw [← hAevalIdentity_111]; exact hquot _ (hspImpl q))⟩
  have hFamIdentity_23 : ∀ k, g1 ≤ k → E'.FamImpl k xs := fun k hk => ⟨hCardinalEqCard.trans hk, cardInProof_137.trans hk, fun o =>
    algOfSize (hAddEqValuationCondition.trans hk) (by rw [← hAevalIdentity_208]; exact hquot _ (hBoundedDegreeEqBy_7 o))⟩
  obtain ⟨r, ℓ, hℓ, hFtImpl, hEmptyElim, hEmptyElim_2⟩ := hNS E' g1 Empty (β × α × α) Empty.elim pr
    ⟨hCardinalEqCard, by simp, fun e => e.elim⟩ hPrimeIdentity_5
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have hAlgebraicIndependentIdentity_4 : AlgebraicIndependent ℚ t := algebraicIndependent_10 hEmptyElim
  have hAlgebraMapIdentity_39 : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, isHomogeneousEqEval_2, hlt, encodeBound, ha₀]
  have hpr2 : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun expInProof_156 i
    simp [hpr, isHomogeneousEqEval_2, hlt, encodeBound, ha₀, h]
  obtain ⟨hr2Impl, hHbasis_21, hEvalEval_6⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ hAlgebraicIndependentIdentity_4
    (by rw [← hAlgebraMapIdentity_39]; exact hEmptyElim_2 _) (fun i => by rw [← hpr2]; exact hEmptyElim_2 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with mvPowerSeriesSlice
  have addBoundCls : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, mvPowerSeriesSlice, hpr, isHomogeneousEqEval_2, hlt, encodeBound, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have hAlgebraicIndependentIdentity_27 : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := addBoundCls ▸ hAlgebraicIndependentIdentity_4
  have hIsAlgebraicEqIsIntegral : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [algebraMapInProof_213, submoduleInProof_696] using hHbasis_21
    · exact hEvalEval_6 l
  have hmult : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ Bounded (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        NatDegreeBoundedDegreeCondition ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (hIsAlgebraicEqIsIntegral o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := hMem_2 E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) hFtImpl
      ⟨hFtImpl.1, by rw [Fintype.card_unit]; have := ValuationCondition.valuationStrictBound_2 hG g1; omega, fun _ => ((hFamIdentity_23 (G g1) (ValuationCondition.valuationStrictBound_2 hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [addBoundCls] at hP0 hPi ⊢
    exact hB E.K L Z hZImpl (n + 2) (G (G g1)) a (c o) P hAlgebraicIndependentIdentity_27 hPb hP0 hPi
  choose e h W he hhom coneInProof_47 listHeightLog maximalIdealValuation_2 hsizeInProof_2 hWr using hmult
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with hSubEqD
  set mvPolynomialInProof_20 : ℕ := ∑ o, e o with mvPolynomialInProof_1073
  have hIsHomogeneousIdentity_8 : d.IsHomogeneous mvPolynomialInProof_20 := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have hd0Impl : aeval t d ≠ 0 := by
    rw [hSubEqD, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => listHeightLog o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with hValuedStrictBound
  have hDEqCof : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (maximalIdealValuation_2 o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hDEqCof o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs hFtImpl
    (hFamIdentity_23 (G g1) (ValuationCondition.valuationStrictBound_2 hG g1).le) hIsAlgebraicEqIsIntegral
  obtain ⟨F, monicInProof_34, hScaleRootsCof⟩ := degreeEqZero hAlgebraicIndependentIdentity_4 x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have hYEqAeval : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (mvPolynomialInProof_20 + 1) * algebraMap E.K L b := by
    rw [hYEqAeval, addBoundCls, CharZeroTranscendentalCondition_13.aevalEqAlgebraMap_3 hIsHomogeneousIdentity_8 Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [algebraMapInProof_213, map_mul, map_intCast]
    ring
  have hIsHomogeneousEqBy := hC E.K L Z hZImpl (n + 2) (mvPolynomialInProof_20 + 1) a b F monicInProof_34 (by intro P; rw [← hyb, ← addBoundCls]; exact hScaleRootsCof P)
  obtain ⟨N, submoduleInProof_12, inlInr, hNle, hMvPolynomialEqZero_2⟩ := polynomialEqZero_4 hG hInt quotInProof_4 E' (G g1) (n + 2) t hFtImpl pr
    (hCardEqBy_21.trans (ValuationCondition.valuationStrictBound_2 hG g1).le) (fun q => algOfSize (ValuationCondition.valuationStrictBound_2 hG g1).le (hPrimeIdentity_5.2.2 q)) hEmptyElim_2
  set fpImpl : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have hAevalEqMapSum : ∀ j, aeval lt (fpImpl j) = t j := fun j => by simp [hfp, ht, hAevalIdentity_111, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval fpImpl d * ∑ o, C (nn o : ℤ) * normEqCastGt o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval fpImpl p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (fpImpl i)) = t from funext hAevalEqMapSum]
  have topInProof_64 : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, hYEqAeval, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, hAevalIdentity_208]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have hIntermediateFieldEqBy_14 : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have hValuePos_4 : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [hYEqAeval]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 hValuePos_4
    have hIntermediateFieldEqHprim : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [algebraMapInProof_213, submoduleInProof_696, hlt, encodeBound] using hIntermediateFieldEqHprim none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [algebraMapInProof_213, submoduleInProof_696, hlt, encodeBound, Option.elim, map_one, mul_one]
        field_simp [hZImpl.ne_zero]
      rw [this]
      exact div_mem (hIntermediateFieldEqHprim _) (hIntermediateFieldEqHprim _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => ValuationCondition.up hG hx hij
  have sumBound_34 : ∀ k, s ≤ G^[k] s := fun k => ValuationCondition.bLePow hG k s
  have s3Impl : s + 3 ≤ G^[3] s := ValuationCondition.addLeMax hG 3 s
  have hG1Impl : G g1 = G^[5] s := it 4
  have hG2Impl : G (G g1) = G^[6] s := by rw [hG1Impl, it]
  have hfpb : ∀ j, Bounded (G^[7] s) (fpImpl j) := fun j => by
    have htermImpl : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => boundedDegree_25 (boundedDegreeMvPolynomial_22 _ ((hℓ j q).trans (by rw [hG1Impl]; exact Nat.lt_two_pow_self.le))) (hspImpl q)
    refine boundedDegree_15 ?_ (boundedDegreeMembership_9 Finset.univ _ htermImpl).1
    rw [Finset.card_univ]
    exact ValuationCondition.add_memInProof hG (ValuationCondition.add_memInProof hG (i := 5) le_rfl (up s3Impl (by norm_num))) (up hCardEqBy_21 (by norm_num))
  have hdb : Bounded (G^[7] s) d := by
    refine boundedDegree_15 ?_ (boundedDegreeMembership_9 Finset.univ h fun o _ => coneInProof_47 o).2
    rw [Finset.card_univ, hG2Impl]
    exact ValuationCondition.mulLeMax hG (up cardInProof_137 (by norm_num)) le_rfl
  have hBoundedDegreeEqBy_3 : Bounded (G^[9] s) (aeval fpImpl d) := by
    refine boundedDegree_15 ?_ ((boundedDegree_2 (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb fpImpl hfpb)
    exact ValuationCondition.add_memInProof hG (i := 8) (up le_rfl (by norm_num)) (ValuationCondition.mulLeMax hG le_rfl le_rfl)
  have hsbImpl : Bounded (G^[8] s) (∑ o, C (nn o : ℤ) * normEqCastGt o) := by
    have htermImpl : ∀ o ∈ (Finset.univ : Finset (Option ι)), Bounded (G^[6] s + (s + 3)) (C (nn o : ℤ) * normEqCastGt o) :=
      fun o _ => boundedDegree_25 (boundedDegreeMvPolynomial_22 _ ((hnn o).trans (by rw [hG2Impl]; exact Nat.lt_two_pow_self.le))) (hBoundedDegreeEqBy_7 o)
    refine boundedDegree_15 ?_ (boundedDegreeMembership_9 Finset.univ _ htermImpl).1
    rw [Finset.card_univ]
    exact ValuationCondition.add_memInProof hG (ValuationCondition.add_memInProof hG (i := 6) le_rfl (up s3Impl (by norm_num))) (up cardInProof_137 (by norm_num))
  have hYbEqLam : Bounded (G^[10] s) Y :=
    boundedDegree_15 (ValuationCondition.add_memInProof hG (i := 9) le_rfl (up le_rfl (by norm_num))) (boundedDegree_25 hBoundedDegreeEqBy_3 hsbImpl)
  have hLeMaxRightIdentity_20 : AlgOfSize (G^[11] s) E'.y y := by
    rw [← topInProof_64, ← it]
    exact algOfSizeAeval toSInProof E' lt (fun o => algOfSize (sumBound_34 10) (hMulEqAlgebraMap o)) Y hYbEqLam
  have hFamIdentity_11 : E'.FamImpl (G^[11] s) t := FieldCharZeroCharZeroQuotData.FamImpl.mono' hFtImpl (by rw [hG1Impl]; exact up le_rfl (by norm_num))
  have hIsIntegralIdentity_2 := isIntegralAdjoin_57 t F monicInProof_34 y ((hScaleRootsCof F).2 dvd_rfl)
  have modelInProof_49 : NatDegreeBoundedDegreeCondition (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y hFamIdentity_11 hAlgebraicIndependentIdentity_4 hLeMaxRightIdentity_20 hIsIntegralIdentity_2 F monicInProof_34 hScaleRootsCof
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := hFtImpl.2.1; simp only [Fintype.card_fin] at this; rwa [hG1Impl] at this
  have hed : mvPolynomialInProof_20 + 1 ≤ G^[8] s := by
    have h1 : mvPolynomialInProof_20 ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [mvPolynomialInProof_1073, ← hG2Impl]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact ValuationCondition.add_memInProof hG (h1.trans (ValuationCondition.mulLeMax hG (up cardInProof_137 (by norm_num)) le_rfl))
      (up (hs1.trans (sumBound_34 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := hNle; rwa [hG1Impl, ← Function.iterate_add_apply] at this
  have hSubmoduleIdentity_128 : ∀ q, NatDegreeBoundedDegreeCondition (G^[14] s) (submoduleInProof_12 q) := fun q => by
    have := (hMvPolynomialEqZero_2 q).2.1; rwa [hG1Impl, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (mvPolynomialInProof_20 + 1) + N ≤ G^[99 ^ 2] s :=
    toS (ValuationCondition.add_memInProof hG (i := 14) (ValuationCondition.add_memInProof hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨mvPolynomialInProof_20 + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, boundedDegree_35 (toS le_rfl (by norm_num)) modelInProof_49,
      fun j q => (hℓ j q).trans (toS (le_of_eq hG1Impl) (by norm_num)),
      boundedDegree_15 (toS le_rfl (by norm_num)) hYbEqLam, boundedDegreeMvPolynomial_22 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, inlInr, by rw [map_one]; exact one_ne_zero⟩, monicInProof_34, hIsHomogeneousEqBy, hAlgebraicIndependentIdentity_4, hScaleRootsCof,
    fun q => ⟨submoduleInProof_12 q, (hMvPolynomialEqZero_2 q).1, boundedDegree_35 (toS le_rfl (by norm_num)) (hSubmoduleIdentity_128 q), (hMvPolynomialEqZero_2 q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact topInProof_64.symm, hIntermediateFieldEqBy_14⟩⟩⟩⟩

public theorem hgoodLevel (hA : CharZeroTranscendentalCondition_15) (hB : CharZeroTranscendentalCondition_13) (hC : TranscendentalPolynomialCondition)
    (hD : ValuationConditionArithmetic_5) : ArithmeticAbelianHeightsCondition_55 := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard expInProof_156 honeImpl hu
  obtain ⟨n, hn⟩ := existsCone_2 hA hB hC hD hG hT E s ρ w θ u T hw hcard expInProof_156 honeImpl hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end ArithmeticAbelianHeightsCondition_55

open ArithmeticAbelianHeightsCondition_55 in
public theorem hgoodLevelElimInjective : ArithmeticAbelianHeightsCondition_55 :=
  hgoodLevel isIntegralAdjoin_18 elimInjective_2 aevalPolynomial_5 iterateSuccApply

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3
