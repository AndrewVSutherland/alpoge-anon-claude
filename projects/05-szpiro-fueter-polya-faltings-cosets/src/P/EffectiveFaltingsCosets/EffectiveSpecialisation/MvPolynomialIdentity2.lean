module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialMaxCardHspecData
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalNeZero
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (n := b + 2) (by omega) (b + 2))).trans (hG.2 b)

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (mulLePow_3 hG) k b

section Val
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

private theorem existsArithmeticPoint [CharZero K] [CharZero F] :
    ∃ z' : Arithmetic.V.PointImpl K F, (∀ a ∈ z.A, a ∈ z'.A ∧ z'.val a = z.val a) ∧
      ∀ q : ℚ, (q : K) ∈ z'.A := by
  let A' : Subring K :=
    { carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ (n : K) * y ∈ z.A}
      mul_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.mul_mem ha hb using 1
        push_cast
        ring
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.add_mem (z.A.mul_mem (natCast_mem z.A n') ha)
          (z.A.mul_mem (natCast_mem z.A n) hb) using 1
        push_cast
        ring
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, ha⟩
        exact ⟨n, hn, by simpa using z.A.neg_mem ha⟩ }
  have hcast : ∀ n : ℕ, n ≠ 0 → (n : F) ≠ 0 := fun n hn => Nat.cast_ne_zero.mpr hn
  have hWLeD : ∀ (y : K) (n n' : ℕ), n ≠ 0 → n' ≠ 0 → (n : K) * y ∈ z.A → (n' : K) * y ∈ z.A →
      z.val ((n : K) * y) / n = z.val ((n' : K) * y) / n' := by
    intro y n n' hn hn' h h'
    have e1 := z.algebraMapInProof_2 (natCast_mem z.A n') h
    have e2 := z.algebraMapInProof_2 (natCast_mem z.A n) h'
    rw [z.padicValNatIdentity] at e1 e2
    have hyyImpl : (n' : K) * ((n : K) * y) = (n : K) * ((n' : K) * y) := by ring
    rw [hyyImpl, e2] at e1
    rw [div_eq_div_iff (hcast n hn) (hcast n' hn')]
    linear_combination -e1
  let ψ : A' → F := fun y =>
    z.val ((Classical.choose y.2 : ℕ) * (y : K)) / (Classical.choose y.2 : ℕ)
  have hψ : ∀ (y : A') (n : ℕ), n ≠ 0 → (n : K) * y ∈ z.A → ψ y = z.val ((n : K) * y) / n :=
    fun y n hn h => hWLeD _ _ _ (Classical.choose_spec y.2).1 hn (Classical.choose_spec y.2).2 h
  let φ' : A' →+* F :=
    { toFun := ψ
      map_one' := by
        rw [hψ 1 1 one_ne_zero (by simp)]
        simpa using z.padicValNatIdentity 1
      map_mul' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hab : ((n * n' : ℕ) : K) * (a * b) = ((n : K) * a) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_mul, hab] using z.A.mul_mem ha hb), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_mul]
        rw [hab, z.algebraMapInProof_2 ha hb, Nat.cast_mul, mul_div_mul_comm]
      map_zero' := by
        rw [hψ 0 1 one_ne_zero (by simp)]
        simpa using z.padicValNatIdentity 0
      map_add' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hA : (n' : K) * ((n : K) * a) ∈ z.A := z.A.mul_mem (natCast_mem z.A n') ha
        have hB : (n : K) * ((n' : K) * b) ∈ z.A := z.A.mul_mem (natCast_mem z.A n) hb
        have hab : ((n * n' : ℕ) : K) * (a + b) =
            (n' : K) * ((n : K) * a) + (n : K) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_add, hab] using z.A.add_mem hA hB), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_add]
        rw [hab, z.addNePadicValRat hA hB, z.algebraMapInProof_2 (natCast_mem z.A n') ha,
          z.algebraMapInProof_2 (natCast_mem z.A n) hb, z.padicValNatIdentity, z.padicValNatIdentity, Nat.cast_mul]
        field_simp [hcast n hn, hcast n' hn'] }
  have hmem : ∀ a ∈ z.A, a ∈ A' := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  refine ⟨⟨A', φ'⟩, fun a ha => ⟨hmem a ha, ?_⟩, fun q => ⟨q.den, q.den_ne_zero, ?_⟩⟩
  · rw [Arithmetic.V.PointImpl.pointEq ⟨A', φ'⟩ (hmem a ha)]
    change ψ ⟨a, hmem a ha⟩ = _
    rw [hψ _ 1 one_ne_zero (by simpa using ha)]
    simp
  · have hq : (q.den : K) * (q : K) = q.num := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    rw [hq]
    exact intCast_mem z.A q.num

end Val

variable {G w' : ℕ → ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
  {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}

omit [CharZero F] in
theorem MvPolynomialMaxCardHspecData.aevalIffEval (S : MvPolynomialMaxCardHspecData G w' T₀ ρ₀ x m₀) (hG : ValuationCondition G) (j : ℕ)
    (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : SizeCalculus.MvPolynomialAlgOfSizeCondition G) (hetale : SizeCalculus.CharZeroMvPolynomialCondition_2 G) (hgen : Field.MvPolynomialSpecialisesCondition)
    (hcard : Fintype.card ι ≤ m₀)
    (h : MvPolynomial ι ℤ) (hh : Bounded (G^[j + 1] S.m) h) (hx : aeval x h = 0) :
    aeval S.w h = 0 := by
  by_contra hNeInProof
  have hm : S.m ≤ G^[j + 1] S.m := bLePow_3 hG _ _
  have hminImpl : ¬ Exceptional (G (max (G^[j + 1] S.m) (G (G^[j + 1] S.m)))) fun t : S.T => x t := by
    intro hE
    apply S.hExceptionalGt
    refine Exceptional.mono ?_ hE
    rw [max_eq_right (mulLePow_3 hG _)]
    simpa only [Function.iterate_succ_apply'] using hw'
  exact aevalNeZero_12 hnorm hetale hgen S.etale
    (fun i hi => Bounded.mono hm (S.bounded i hi)) (hcard.trans (S.powBoundInProof_64.trans hm)) S.w S.spec
    S.rel S.indep hminImpl h hh hNeInProof hx

theorem MvPolynomialMaxCardHspecData.mvPolynomialIdentity_10 (S : MvPolynomialMaxCardHspecData G w' T₀ ρ₀ x m₀) (hG : ValuationCondition G) (j : ℕ)
    (hj : 1 ≤ j) (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : SizeCalculus.MvPolynomialAlgOfSizeCondition G) (hetale : SizeCalculus.CharZeroMvPolynomialCondition_2 G) (hgen : Field.MvPolynomialSpecialisesCondition)
    (hnInProof : Field.FamGenCondition G) (hcard : Fintype.card ι ≤ m₀) (𝒢 : Finset S.K)
    (h𝒢 : Field.FormsNcardCondition (G^[j] S.m) (fun t : S.T => S.w t) 𝒢) :
    ∃ φ : Arithmetic.V.PointImpl S.K F, (∀ f ∈ 𝒢, f ∈ φ.A) ∧ (∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i) ∧
      ∀ q : ℚ, (q : S.K) ∈ φ.A := by
  let E : FieldCharZeroCharZeroQuotData := { K := S.K, τ := {t // t ∈ S.T}, y := fun t => S.w t, indep := S.indep }
  have hGj : G S.m ≤ G^[j] S.m := by
    simpa using Monotone.monotone_iterate_of_le_map hG.1 (mulLePow_3 hG S.m) hj
  have hι : Fintype.card ι ≤ G^[j] S.m := hcard.trans (S.powBoundInProof_64.trans (bLePow_3 hG _ _))
  have hfam : E.FamImpl (G^[j] S.m) S.w :=
    ⟨(Fintype.card_subtype_le _).trans hι, hι, fun l => AlgOfSize.mono hGj (S.size l)⟩
  obtain ⟨H, boundedDegree_138, hAevalEqAlgebraMap_4, hptImpl⟩ := hnInProof E (G^[j] S.m) ι S.w 𝒢 hfam S.hGenEqTop h𝒢
  have hBoundedDegreeEqIterateSuccApply : Bounded (G^[j + 1] S.m) H := by rwa [Function.iterate_succ_apply']
  have hAevalIdentity_5 : aeval x H ≠ 0 := fun hx =>
    hAevalEqAlgebraMap_4 (S.aevalIffEval hG j hw' hnorm hetale hgen hcard H hBoundedDegreeEqIterateSuccApply hx)
  obtain ⟨z, hHbmax, hzw⟩ := hptImpl F x S.spec hAevalIdentity_5
  obtain ⟨z', hz', hq⟩ := existsArithmeticPoint z
  exact ⟨z', fun f hf => (hz' f (hHbmax f hf)).1,
    fun i => ⟨(hz' _ (hzw i).1).1, (hz' _ (hzw i).1).2.trans (hzw i).2⟩, hq⟩

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
