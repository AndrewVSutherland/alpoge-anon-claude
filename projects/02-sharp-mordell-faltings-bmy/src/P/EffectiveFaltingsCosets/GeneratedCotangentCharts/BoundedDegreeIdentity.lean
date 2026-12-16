module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.NumberFieldMvPolynomialRelationsData
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.BoundedDegreeEqUnivErase
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialIdentity2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : Arithmetic.V.PointImpl K F)

private theorem cIdentity [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.padicValIntIdentity (q.den : ℤ), ← φ.algebraMapInProof_2 hd hq, hnum, φ.padicValIntIdentity]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem polynomialIdentity_132 [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.addNePadicValRat hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.algebraMapInProof_2 (hq c) (pow_mem ha n), cIdentity φ c (hq c), φ.valuationEqUnder ha]⟩

end Values

section Field

private theorem isAlgebraicInProof_93 {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have hZImpl : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact hZImpl.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem polynomialEqZero_21 {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : Specialises w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, hbMImpl, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set hPointExistsPoint := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) hPointExistsPoint = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) hPointExistsPoint) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) hPointExistsPoint = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (hPointExistsPoint.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have hb0Impl : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hbMImpl)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left hb0Impl
  have hValuePos_26 : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hValuePos_26 (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem subsetAdjoinIdentity {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem matrixNeZero_19 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : AevalPderivCondition T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun hZInProof ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply hvImpl
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem boundedDegreeIdentity {G : ℕ → ℕ} (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G)
    (hlift : Field.CharZeroMvPolynomialCondition_5) (hgen : Field.MvPolynomialSpecialisesCondition) (htan : Field.ArithmeticRelativeFormCondition_2)
    (hnInProof : Field.FamGenCondition G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (hBoundedDegreeIdentity_4 : ∀ i, ∃ q, Bounded g q ∧ specialise θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (NumberFieldMvPolynomialRelationsData G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : SizeCalculus.MvPolynomialAlgOfSizeCondition G := hframesInProof.norm
  have hetale : SizeCalculus.CharZeroMvPolynomialCondition_2 G := hframesInProof.t2SpaceEqSource
  have hDivNeZeroDistinct_7 : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', hBoundedDegreeEqArithmetic, hHdata, hEt, hbdImpl, hcard⟩ := boundedDegreeEqUnivErase (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) hDivNeZeroDistinct_7
  refine ⟨μ', hBoundedDegreeEqArithmetic, hHdata, ?_⟩
  obtain ⟨S⟩ := hspecHlift (effectiveForm_9 G) hlift hgen htan hetale hEt hbdImpl hcard
  set x : EffectiveFormCarrier r B → F := algebraMapAeval θ qs e z o with hx
  have hrel : ∀ i ∉ univErase_3 (B := B) o, aeval S.w (mvPolynomialEmpty μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have hIocEqBy : (EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B) ∉ univErase_3 (B := B) o := by
    simp [univErase_3, EffectiveFormCarrier.aevalIdentity_4, EffectiveFormCarrier.coordImpl]
  have hRenameInjectiveDistinct : μ' ≠ 0 := by
    rintro rfl
    exact matrixNeZero_19 hEt
      (Matrix.det_eq_zero_of_row_eq_zero ⟨EffectiveFormCarrier.aevalIdentity_4, hIocEqBy⟩ fun j => by
        simp [mvPolynomialEmpty, EffectiveFormCarrier.aevalIdentity_4])
  have hIsAlgebraicIdentity_9 : IsAlgebraic ℚ (S.w EffectiveFormCarrier.aevalIdentity_4) := isAlgebraicInProof_93 hRenameInjectiveDistinct (by
    simpa [mvPolynomialEmpty, EffectiveFormCarrier.aevalIdentity_4, aeval_rename, Function.comp_def] using hrel _ hIocEqBy)
  obtain ⟨ψ, hψ⟩ := subsetAdjoinIdentity (K := S.K) hθ
    (polynomialEqZero_21 θ S.w x S.spec EffectiveFormCarrier.aevalIdentity_4 rfl hIsAlgebraicIdentity_9)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have hValueNeZero_46 : algebraMap k S.K θ = S.w EffectiveFormCarrier.aevalIdentity_4 := hψ
  have hwB : ∀ b : B, S.w (EffectiveFormCarrier.coordImpl b) ≠ 0 := fun b h0 => by
    have := S.spec (X (EffectiveFormCarrier.coordImpl b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact hDivNeZeroDistinct_7 b b.2 this
  have hquot : ∀ l (b : B),
      S.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) = S.w (EffectiveFormCarrier.coordImpl l) / S.w (EffectiveFormCarrier.coordImpl b) := fun l b => by
    have h := hrel (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) (by simp [univErase_3, EffectiveFormCarrier.adjoinRootMaximalIdeal, EffectiveFormCarrier.coordImpl])
    simp only [mvPolynomialEmpty, EffectiveFormCarrier.adjoinRootMaximalIdeal, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (EffectiveFormCarrier.shift l b) = 1 + S.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) := fun l b => by
    have h := hrel (EffectiveFormCarrier.shift l b) (by simp [univErase_3, EffectiveFormCarrier.shift, EffectiveFormCarrier.coordImpl])
    simp only [mvPolynomialEmpty, EffectiveFormCarrier.shift, EffectiveFormCarrier.adjoinRootMaximalIdeal, map_sub, map_one, aeval_X] at h
    simp only [EffectiveFormCarrier.shift, EffectiveFormCarrier.adjoinRootMaximalIdeal]
    linear_combination h
  have hdivImpl : ∀ b : B,
      S.w (EffectiveFormCarrier.isClosedImmersionEqRange b) = aeval S.w (mvPolynomialInProof_35 qs) / S.w (EffectiveFormCarrier.coordImpl b) ^ e := fun b => by
    have h := hrel (EffectiveFormCarrier.isClosedImmersionEqRange b) (by simp [univErase_3, EffectiveFormCarrier.isClosedImmersionEqRange, EffectiveFormCarrier.coordImpl])
    simp only [mvPolynomialEmpty, EffectiveFormCarrier.isClosedImmersionEqRange, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have honeImpl : S.w (EffectiveFormCarrier.coordImpl o) = 1 := by
    have h := hrel (EffectiveFormCarrier.coordImpl o) (by simp [univErase_3, EffectiveFormCarrier.coordImpl])
    simpa [mvPolynomialEmpty, EffectiveFormCarrier.coordImpl, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (EffectiveFormCarrier.coordImpl l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (EffectiveFormCarrier.coordImpl l))
    have hcoord : ∀ l, S.w (EffectiveFormCarrier.coordImpl l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have hIsIntegralIdentity_4 : S.w EffectiveFormCarrier.aevalIdentity_4 ∈ L := hValueNeZero_46 ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact hIsIntegralIdentity_4
      · exact hcoord l
      · exact (hquot l b).symm ▸ div_mem (hcoord l) (hcoord b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (hcoord l) (hcoord b))
      · refine (hdivImpl b).symm ▸ div_mem ?_ (pow_mem (hcoord b) e)
        rw [aevalIdentity_147]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [hIsIntegralIdentity_4, hcoord]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.hGenEqTop] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : IsAlgClosedCharZeroCondition_2 k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (EffectiveFormCarrier.coordImpl l), o := o,
      one := honeImpl, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B) EffectiveFormCarrier.coordImpl := by
    rintro (_ | a) (_ | a') h <;> simp_all [EffectiveFormCarrier.aevalIdentity_4, EffectiveFormCarrier.coordImpl]
  have hPowEqLeRfl_23 : G^[1 + 3] S.m ≤ effectiveForm_9 G S.m := hG.powLeSize (by norm_num) le_rfl
  have hPowEqLeRfl_27 : G^[12 + 3] S.m ≤ effectiveForm_9 G S.m := hG.powLeSize (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.bLePow 1 g).trans (S.powBoundInProof_64.trans (hG.bLePow 2 S.m))
  have hAevalIdentity_163 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, hNormIdentity_4⟩ := hBoundedDegreeIdentity_4 i
    have hζ : aeval x (mvPolynomialInProof_35 q) = 0 := by
      rw [aevalIdentity_147]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).mvPolynomialIdentity_19 (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← hNormIdentity_4, aevalIdentity_37 θ q (fun l => z l / z o)] at h1
      exact h1
    have hgen0 := S.aevalIffEval hG 1 hPowEqLeRfl_23 hnorm hetale hgen hcard (mvPolynomialInProof_35 q)
      ((hqb.rename _).mono hgm) hζ
    rw [aevalIdentity_147] at hgen0
    change aeval (fun l => S.w (EffectiveFormCarrier.coordImpl l)) (ρ i) = 0
    rw [← hNormIdentity_4, aevalIdentity_37 θ q (fun l => S.w (EffectiveFormCarrier.coordImpl l)), hValueNeZero_46]
    exact hgen0
  have hsmoothInProof_2 : ∀ 𝒢 : Finset Z.K, Field.FormsNcardCondition (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : Arithmetic.V.PointImpl Z.K F, Z.PrimeDepCondition_6 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, hMemUnionLeftIdentity, hwA, hOneLeMul_3⟩ :=
      S.mvPolynomialIdentity_10 hG 12 (by norm_num) hPowEqLeRfl_27 hnorm hetale hgen hnInProof hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, hMemUnionLeftIdentity, fun l => hwA (EffectiveFormCarrier.coordImpl l), fun c => ?_⟩, hwA⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have hAlgebraMapEqPolynomial :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w EffectiveFormCarrier.aevalIdentity_4) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [hAlgebraMapEqPolynomial, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨hLamMembership_3, algebraMapInProof_168⟩ := hwA EffectiveFormCarrier.aevalIdentity_4
    obtain ⟨absoluteValueInProof_13, hPv⟩ := polynomialIdentity_132 φ hOneLeMul_3 hLamMembership_3 P
    exact ⟨absoluteValueInProof_13, hPv.trans (by rw [algebraMapInProof_168]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.powBoundInProof_64, S.sub, S.keep, S.etale, S.bounded,
    S.hExceptionalGt, S.w, fun l => rfl, hValueNeZero_46.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, hAevalIdentity_163, hsmoothInProof_2⟩⟩

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
