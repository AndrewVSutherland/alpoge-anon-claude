import P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart

open MvPolynomial
open scoped ENNReal

noncomputable section
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace PrimeCharPCondition_141

variable {m : ℕ}

def coordImpl (l : Fin 2) (j : Fin (m + 1)) : elimInr (depInProof 2 (m + 1)) := ⟨(l, j), j.2⟩

def coordInProof_15 (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (coordImpl l j)

def finsuppEquivFunOnFinite_15 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : ProjectiveVarietiesCondition (depInProof 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem coordEqCons (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    coordInProof_15 (finsuppEquivFunOnFinite_15 c α c' α') 0 = Fin.cons c α := rfl

theorem coordEqCons_2 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    coordInProof_15 (finsuppEquivFunOnFinite_15 c α c' α') 1 = Fin.cons c' α' := rfl

theorem bIdentity_27 {b b' : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (h : ∀ l, coordInProof_15 b l = coordInProof_15 b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem bEqCoord (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    b = finsuppEquivFunOnFinite_15 (coordInProof_15 b 0 0) (Fin.tail (coordInProof_15 b 0)) (coordInProof_15 b 1 0) (Fin.tail (coordInProof_15 b 1)) := by
  refine bIdentity_27 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (coordInProof_15 b 0)).symm
  · exact (Fin.cons_self_tail (coordInProof_15 b 1)).symm

theorem expBoundEqIci {M : Type*} [AddCommMonoid M] (w : elimInr (depInProof 2 (m + 1)) → M) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), coordInProof_15 b l j • w (coordImpl l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem coordIdentity_12 (p : ℕ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) :
    mapDomainEqDegree p b l = ∑ j : Fin (m + 1), coordInProof_15 b l j * p ^ (j : ℕ) := by
  rw [mapDomainEqDegree, expBoundEqIci]
  fin_cases l <;> simp [coordImpl]

theorem tailIdentity (p : ℕ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (l : Fin 2) :
    mapDomainEqDegree p b l = coordInProof_15 b l 0 + logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b l)) := by
  rw [coordIdentity_12, Fin.sum_univ_succ, logHeightLeFinrank_3]
  simp [Fin.tail, mul_comm]

theorem addIdentity_590 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    mapDomainEqDegree p (finsuppEquivFunOnFinite_15 c α c' α') 0 = c + logHeightLeFinrank_3 p α ∧ mapDomainEqDegree p (finsuppEquivFunOnFinite_15 c α c' α') 1 = c' + logHeightLeFinrank_3 p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [tailIdentity, coordEqCons, coordEqCons_2, Fin.cons_zero, Fin.tail_cons]

theorem finsuppWeightEqValuationIdentity (p : ℕ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    finsuppWeight_5 p m b = valuationIdentity_5 p (Fin.tail (coordInProof_15 b 0)) + valuationIdentity_5 p (Fin.tail (coordInProof_15 b 1)) := by
  rw [finsuppWeight_5, expBoundEqIci, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [valuationIdentity_5, Fin.tail, coordImpl, mul_comm]

theorem finsuppWeightEqValuationIdentity_2 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    finsuppWeight_5 p m (finsuppEquivFunOnFinite_15 c α c' α') = valuationIdentity_5 p α + valuationIdentity_5 p α' := by
  rw [finsuppWeightEqValuationIdentity, coordEqCons, coordEqCons_2, Fin.tail_cons, Fin.tail_cons]

theorem finsuppIdentity_4 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    asIdealEqP p ω b = (ω 0 * mapDomainEqDegree p b 0 + ω 1 * mapDomainEqDegree p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [asIdealEqP, expBoundEqIci, coordIdentity_12, coordIdentity_12, Fin.sum_univ_two]
  simp only [natDegreeBound, depInProof, coordImpl, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem coordEqSuccPos (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) : coordInProof_15 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [coordInProof_15, coordImpl]

theorem tailEqB (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) {c c' : ℕ} (hc : c = coordInProof_15 b 0 0) (hc' : c' = coordInProof_15 b 1 0) :
    finsuppEquivFunOnFinite_15 c (Fin.tail (coordInProof_15 b 0)) c' (Fin.tail (coordInProof_15 b 1)) = b := by
  subst hc hc'
  exact (bEqCoord b).symm

theorem polynomialLtU {polynomialInProof_4 matrixInProof c s u e0 : ℕ} (hcs : c = polynomialInProof_4 + matrixInProof + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * polynomialInProof_4 + (c + u)) : polynomialInProof_4 + (e0 + 2) * (matrixInProof + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem sumIdentity_425 {A : Type*} (f : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep) (u : A →₀ K) (g : A → ProjectiveVarietiesCondition dep) (b : ProjectiveVarietiesCondition dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem bMemMonomial (f : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep) (Q : idealMvPowerSeries K dep) {b : ProjectiveVarietiesCondition dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at hNeInProof
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul hNeInProof)⟩

end Linear

end PrimeCharPCondition_141

open PrimeCharPCondition_141

theorem countFrame : LogConditionCondition_9 := by
  intro count frame chartMonomialMulBound p _ K _ _ m q D i N T B' hq hT hm hi logBound
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < matrixIdentity_3 p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : matrixIdentity_3 p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let placeCarrier_3 : PlaceCarrier p m N → ProjectiveVarietiesCondition (depInProof 2 (m + 1)) := fun a =>
    finsuppEquivFunOnFinite_15 a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - logHeightLeFinrank_3 p a.1.2.1 - logHeightLeFinrank_3 p a.1.2.2) a.1.2.2
  let M : Fin q × (SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i) → PlaceCarrier p m N → K := fun c a =>
    Sum.elim
      (fun x => (arithmeticActionAevalIdentity p K m (B' c.1) (monomial (placeCarrier_3 a) 1)).coeff
        (finsuppEquivFunOnFinite_15 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - logHeightLeFinrank_3 p x.1.2.1 - logHeightLeFinrank_3 p x.1.2.2) x.1.2.2))
      (fun x => (chartImpl p K m (x.1.1.1 + 2) (arithmeticActionAevalIdentity p K m (B' c.1) (monomial (placeCarrier_3 a) 1))).coeff
        (finsuppEquivFunOnFinite_15 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - logHeightLeFinrank_3 p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i) → ℕ := fun c =>
    Sum.elim (fun x => valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) (fun x => valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) c.2
  have hcountImpl : ∑' c, matrixIdentity_3 p m T ^ level c <
      ∑' a : PlaceCarrier p m N, matrixIdentity_3 p m T ^ (valuationIdentity_5 p a.1.2.1 + valuationIdentity_5 p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi logBound)
    have hs : ∀ v : Fin q, ∑' s : SubmoduleCondition p m D i ⊕ ArithmeticCardConditionCarrier p m D i, matrixIdentity_3 p m T ^ level (v, s) =
        ∑' x : SubmoduleCondition p m D i, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) +
          ∑' x : ArithmeticCardConditionCarrier p m D i, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ valuationIdentity_5 p a.1.2.1 + valuationIdentity_5 p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (placeCarrier_3 a) _ hb).2
      show valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2 ≤ _
      simpa only [placeCarrier_3, finsuppWeightEqValuationIdentity_2] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := bMemMonomial (chartImpl p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((chartMonomialMulBound p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (placeCarrier_3 a) b' hb').2
      show valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2 ≤ _
      simpa only [placeCarrier_3, finsuppWeightEqValuationIdentity_2] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := WittVectorDegrees.actionEqY (k := K) (fun a : PlaceCarrier p m N => valuationIdentity_5 p a.1.2.1 + valuationIdentity_5 p a.1.2.2)
    level hy0 hy1 hcountImpl M hM
  set P : idealMvPowerSeries K (depInProof 2 (m + 1)) := u.sum fun a t => monomial (placeCarrier_3 a) t with hP
  have hcoeff : ∀ (f : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₗ[K] idealMvPowerSeries K (depInProof 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (placeCarrier_3 a) 1)).coeff b :=
    fun f b => sumIdentity_425 f u placeCarrier_3 b
  have hlowImpl : ∀ v (x : SubmoduleCondition p m D i),
      (arithmeticActionAevalIdentity p K m (B' v) P).coeff
        (finsuppEquivFunOnFinite_15 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - logHeightLeFinrank_3 p x.1.2.1 - logHeightLeFinrank_3 p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (arithmeticActionAevalIdentity p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have valuationWithZero_4 : ∀ v (x : ArithmeticCardConditionCarrier p m D i),
      (chartImpl p K m (x.1.1.1 + 2) (arithmeticActionAevalIdentity p K m (B' v) P)).coeff
        (finsuppEquivFunOnFinite_15 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - logHeightLeFinrank_3 p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((chartImpl p K m (x.1.1.1 + 2)).comp (arithmeticActionAevalIdentity p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have hInjectiveEqBy_31 : Function.Injective placeCarrier_3 := by
    intro a a' h
    have h0 := congrArg (fun b => coordInProof_15 b 0) h
    have h1 := congrArg (fun b => coordInProof_15 b 1) h
    simp only [placeCarrier_3, coordEqCons, coordEqCons_2, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have hSupport : ∀ b ∈ P.support, ∃ a, b = placeCarrier_3 a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra hNeInProof
    simp [coeff_monomial, Ne.symm hNeInProof] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (placeCarrier_3 a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ hNeInProof
      simp [coeff_monomial, hInjectiveEqBy_31.ne hNeInProof]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := hSupport b hb
    obtain ⟨h0, h1⟩ := addIdentity_590 p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - logHeightLeFinrank_3 p a.1.2.1 - logHeightLeFinrank_3 p a.1.2.2) a.1.2.2
    simp only [placeCarrier_3]
    rw [h0, h1]
    have := a.2
    omega
  have hSupportEqPow : ∀ v, ∀ b ∈ (arithmeticActionAevalIdentity p K m (B' v) P).support, mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := bMemMonomial (arithmeticActionAevalIdentity p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have hSupportEqBy_27 : ∀ v, ∀ b ∈ (arithmeticActionAevalIdentity p K m (B' v) P).support, (D + i) * p ^ m ≤ mapDomainEqDegree p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := hSupportEqPow v b hb
    rw [tailIdentity] at hlt
    have h0 := hlowImpl v ⟨(coordInProof_15 b 0 0, Fin.tail (coordInProof_15 b 0), Fin.tail (coordInProof_15 b 1)), hlt⟩
    have hc' : N * p ^ m - coordInProof_15 b 0 0 - logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b 0)) - logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b 1)) = coordInProof_15 b 1 0 := by
      rw [tailIdentity, tailIdentity] at hbt
      omega
    rw [tailEqB b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [submoduleDep_2, mem_restrictSupport_iff]
    intro b hb
    have h' : (mapDomainEqDegree p b 0 : ℝ) + mapDomainEqDegree p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show asIdealEqP p 1 b = N
    rw [finsuppIdentity_4 p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [submoduleDep_3, mem_restrictSupport_iff]
    intro b hb
    have h := hSupportEqBy_27 v b (Finset.mem_coe.1 hb)
    show _ ≤ asIdealEqP p (valuationLtOne_2 {0}) b
    rw [finsuppIdentity_4 p hp0, le_div_iff₀ (by positivity)]
    simp [valuationLtOne_2]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := bMemMonomial (chartImpl p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (chartMonomialMulBound p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with he2Impl | he2Impl
    · obtain rfl : e = 1 := by omega
      simpa using (chartMonomialMulBound p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ mapDomainEqDegree p a 0 := by
        rw [← add_mul]
        exact hSupportEqBy_27 v a ha
      have hia := hSupportEqPow v a ha
      rw [← coordEqSuccPos] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, coordInProof_15 b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨mapDomainEqDegree p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [tailIdentity p b 0] at hlt
      have hplImpl := polynomialLtU hs hlt
      have h0 := valuationWithZero_4 v ⟨((e0, s), Fin.tail (coordInProof_15 b 0), Fin.tail (coordInProof_15 b 1)), hplImpl⟩
      dsimp only at h0
      have hb1 := tailIdentity p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - logHeightLeFinrank_3 p (Fin.tail (coordInProof_15 b 1)) = coordInProof_15 b 1 0 := by
        omega
      rw [tailEqB b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end Arithmetic.ChartVanishingPolynomial
