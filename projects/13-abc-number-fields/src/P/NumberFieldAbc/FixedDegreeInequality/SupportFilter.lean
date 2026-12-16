import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.FixedDegreeInequality.HomOfLE
import P.NumberFieldAbc.FixedDegreeInequality.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

namespace ArithmeticFixedDegreeCondition

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def elimInr_7 {ι : Type} (l : ι) (v : elimInr fun _ : Fin 1 => m + 1) : elimInr fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma injectiveInProof_43 {ι : Type} (l : ι) : Function.Injective (elimInr_7 (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def mulIdentity_44 {ι : Type} (l : ι) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (elimInr_7 l) b (injectiveInProof_43 l).injOn

def filterInProof_20 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ProjectiveVarietiesCondition fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def mapDomainInProof_2 {ι : Type} [DecidableEq ι] (l : ι) (v : elimInr fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def supportFilter_3 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (Q : MatrixCoeffCarrier K (m + 1) ι) : MatrixCoeffCarrier K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => filterInProof_20 l b = α), monomial (mulIdentity_44 l b) (Q.coeff b)

lemma finsuppEqB {ι : Type} [DecidableEq ι] (l : ι)
    (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) : Finsupp.mapDomain (elimInr_7 l) (mulIdentity_44 l b) + filterInProof_20 l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases hvImpl : v.1.1 = l
  · rw [filterInProof_20, Finsupp.filter_apply]
    simp only [ne_eq, hvImpl, not_true_eq_false, ↓reduceIte, add_zero]
    let w : elimInr fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : elimInr_7 l w = v := Subtype.ext (Prod.ext hvImpl.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (injectiveInProof_43 l), mulIdentity_44,
        Finsupp.comapDomain_apply]
  · rw [filterInProof_20, Finsupp.filter_apply]
    simp only [ne_eq, hvImpl, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact hvImpl rfl

omit [Fact p.Prime] in
lemma addIdentity_15 {ι : Type} [DecidableEq ι] (a b : ProjectiveVarietiesCondition fun _ : ι => m + 1) (i : ι) :
    mapDomainEqDegree p (a + b) i = mapDomainEqDegree p a i + mapDomainEqDegree p b i := by
  unfold mapDomainEqDegree
  exact map_add _ a b

omit [Fact p.Prime] in
lemma finsuppIdentity_71 {ι : Type} [DecidableEq ι] (l : ι)
    (I : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) (i : ι) :
    mapDomainEqDegree p (Finsupp.mapDomain (elimInr_7 l) I) i = if i = l then mapDomainEqDegree p I 0 else 0 := by
  unfold mapDomainEqDegree
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [elimInr_7, Subsingleton.elim v.1.1 0]
      · simp [elimInr_7, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma filterEqZero_4 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    mapDomainEqDegree p (filterInProof_20 l b) l = 0 := by
  unfold mapDomainEqDegree
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hvImpl => ?_
  rw [filterInProof_20, Finsupp.support_filter, Finset.mem_filter] at hvImpl
  simp [hvImpl.2]

omit [Fact p.Prime] in
lemma filterIdentity_21 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : mapDomainEqDegree p (filterInProof_20 l b) i = mapDomainEqDegree p b i := by
  have h := congrArg (fun a => mapDomainEqDegree p a i) (finsuppEqB l b)
  simp only [addIdentity_15, finsuppIdentity_71, hi, ↓reduceIte, zero_add] at h
  exact h

lemma finsuppEqZero_5 {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvImpl => by rw [h v hvImpl, smul_zero]

omit [Fact p.Prime] in
lemma valueEqZero_268 {ι : Type} [DecidableEq ι] (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : mapDomainEqDegree p a i = 0 := by
  unfold mapDomainEqDegree
  exact finsuppEqZero_5 _ _ fun v hvImpl => if_neg (h v hvImpl)

lemma aEqZero_19 {ι : Type} [DecidableEq ι] (a : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (h : ∀ i, mapDomainEqDegree p a i = 0) : a = 0 := by
  ext v
  have h1 := PrimeCharPCondition_7.xBound (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma addIdentity_463 {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : ProjectiveVarietiesCondition fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    mapDomainEqDegree p r = mapDomainEqDegree p a + mapDomainEqDegree p q := by
  obtain ⟨b, hb, h⟩ := addIdentity_12 ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma valueEqZero_457 {K ι : Type} [Field K] [DecidableEq ι]
    {q r : ProjectiveVarietiesCondition fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : mapDomainEqDegree p r i = 0) (v : elimInr fun _ : ι => m + 1) (hvImpl : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (addIdentity_463 ha) i
  simp only [Pi.add_apply] at h
  have hq : mapDomainEqDegree p q v.1.1 = 0 := by rw [hvImpl]; omega
  have h1 := PrimeCharPCondition_7.xBound (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma finsuppEqZero_6 {ι : Type} [DecidableEq ι] (l : ι)
    (r : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    mapDomainEqDegree p (Finsupp.mapDomain (elimInr_7 l) r) i = 0 := by
  refine valueEqZero_268 _ _ fun v hvImpl => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hvImpl)
  exact fun h => hi (h ▸ rfl)

lemma filterEqZero_6 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    mapDomainEqDegree p (filterInProof_20 l b) l = 0 := by
  refine valueEqZero_268 _ _ fun v hvImpl => ?_
  unfold filterInProof_20 at hvImpl
  rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
  exact hvImpl.2

lemma filterIdentity_37 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : mapDomainEqDegree p (filterInProof_20 l b) i = mapDomainEqDegree p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : elimInr (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : mapDomainEqDegree p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine valueEqZero_268 _ _ fun v hvImpl => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
    intro h
    exact hvImpl.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold mapDomainEqDegree at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma finsuppWeight_24 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    Finsupp.weight (mapDomainInProof_2 (p := p) l) f = ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p f i := by
  rw [PrimeCharPCondition_7.sumEqFinsupp_2]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [mapDomainInProof_2, h]

lemma finsuppWeight_21 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (hα : Finsupp.weight (mapDomainInProof_2 (p := p) l) b ≤ Finsupp.weight (mapDomainInProof_2 (p := p) l) α)
    (hElimInrGtAdd : ∀ v : elimInr (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (filterInProof_20 l b) (1 : K)) = C (if filterInProof_20 l b = α then 1 else 0) := by
  have hFinsuppIdentity_6 : mapDomainEqDegree p α l = 0 := valueEqZero_268 _ _ fun v hvImpl h => (Finsupp.mem_support_iff.mp hvImpl) (hElimInrGtAdd v h)
  have hzeroImpl : ∀ a ∈ (D p K α (monomial (filterInProof_20 l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := addIdentity_463 ha
    have hl : mapDomainEqDegree p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, filterEqZero_6] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p (filterInProof_20 l b) i =
        ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p a i + ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p (filterInProof_20 l b) i = ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p b i :=
      Finset.sum_congr rfl fun i hi => filterIdentity_37 l b (Finset.ne_of_mem_erase hi)
    rw [finsuppWeight_24, finsuppWeight_24] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p a i = 0 := by omega
    refine aEqZero_19 (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, constantCoeffEqCoeff, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra hNeInProof
    exact hn (hzeroImpl n (mem_support_iff.mpr hNeInProof))

lemma shiftEqRename {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : Pt p ι S) (g : MatrixCoeffCarrier K (m + 1) (Fin 1)) :
    shift p m x (rename (elimInr_7 l) g) = rename (elimInr_7 l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : elimInr (fun _ : Fin 1 => m + 1) =>
      (((Pt.map (C : S →+* idealMvPowerSeries S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        aevalIdentity p (fun _ : Fin 1 => m + 1) S : Pt p (Fin 1) (idealMvPowerSeries S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (elimInr_7 (m := m) l) : idealMvPowerSeries S (fun _ : Fin 1 => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) (x l) +
      aevalIdentity p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (elimInr_7 l) ((WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Fin 1 => m + 1) (x l) +
      aevalIdentity p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (elimInr_7 (m := m) l) : idealMvPowerSeries S (fun _ : Fin 1 => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : ι => m + 1) :
      idealMvPowerSeries S (fun _ : Fin 1 => m + 1) →+* idealMvPowerSeries S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Fin 1 => m + 1) (x l) +
      aevalIdentity p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma finsuppIdentity_76 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : Pt p ι S) (g : MatrixCoeffCarrier K (m + 1) (Fin 1)) (I : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (elimInr_7 l) I) (rename (elimInr_7 l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← PrimeCharPCondition_7.mvPolynomialEqCoeff_2, ← PrimeCharPCondition_7.mvPolynomialEqCoeff_2, shiftEqRename,
    coeff_rename_mapDomain _ (injectiveInProof_43 l)]

lemma finsuppWeight_22 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : Pt p ι S) (α b : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (hα : Finsupp.weight (mapDomainInProof_2 (p := p) l) b ≤ Finsupp.weight (mapDomainInProof_2 (p := p) l) α)
    (hElimInrGtAdd : ∀ v : elimInr (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (elimInr_7 l) I + α) (monomial b c)) =
      if filterInProof_20 l b = α then ev K _ (fun _ => x l) (D p K I (monomial (mulIdentity_44 l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (elimInr_7 l) (mulIdentity_44 l b)) c * monomial (filterInProof_20 l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, finsuppEqB]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (elimInr_7 l) I + α),
      q ≠ (Finsupp.mapDomain (elimInr_7 l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (elimInr_7 l) (mulIdentity_44 l b)) c) *
          D p K q.2 (monomial (filterInProof_20 l b) (1 : K)) = 0 := by
    intro q hq hNeInProof
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply hNeInProof
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases hvImpl : v.1.1 = l
      · have h3 := valueEqZero_457 h2 (filterEqZero_6 l b) v hvImpl
        have h4 := hElimInrGtAdd v hvImpl
        simp only
        omega
      · have h3 := valueEqZero_457 h1 (finsuppEqZero_6 l (mulIdentity_44 l b) (Ne.symm
          (Ne.symm hvImpl))) v rfl
        have h4 : Finsupp.mapDomain (elimInr_7 l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => hvImpl ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (elimInr_7 l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (elimInr_7 l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (elimInr_7 l) (mulIdentity_44 l b)) c =
      rename (elimInr_7 l) (monomial (mulIdentity_44 l b) c) := (rename_monomial _ _ _).symm
  rw [hb, mulEqHasAntidiagonal, Finset.sum_eq_single (Finsupp.mapDomain (elimInr_7 l) I, α) hq
      (fun h => absurd hmem h)]
  rw [finsuppWeight_21 l α b hα hElimInrGtAdd, map_mul, hr, finsuppIdentity_76]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma finsuppWeight_7 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : Pt p ι S) (Q : MatrixCoeffCarrier K (m + 1) ι) (α : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (mapDomainInProof_2 (p := p) l) b ≤
      Finsupp.weight (mapDomainInProof_2 (p := p) l) α)
          (hElimInrGtAdd : ∀ v : elimInr (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (supportFilter_3 l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (elimInr_7 l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [supportFilter_3, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (finsuppWeight_22 l x α b (hα b hb) hElimInrGtAdd I _).symm

lemma supportFilterNeZero {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : MatrixCoeffCarrier K (m + 1) ι) {b : ProjectiveVarietiesCondition fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    supportFilter_3 l (filterInProof_20 l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : MatrixCoeffCarrier K (m + 1) (Fin 1) => P.coeff (mulIdentity_44 l b)) h
  simp only [supportFilter_3, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' hNeInProof
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ hNeInProof
    rw [Finset.mem_filter] at hb'
    rw [← finsuppEqB l b', ← finsuppEqB l b, hr, hb'.2]
  · intro hbnImpl
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => filterInProof_20 l b' = filterInProof_20 l b)) hbnImpl

omit [Fact p.Prime] in
lemma powBoundInProof_340 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (Q : MatrixCoeffCarrier K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, mapDomainEqDegree p a i ≤ d * p ^ m) :
    ∀ a ∈ (supportFilter_3 l α Q).support, mapDomainEqDegree p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [supportFilter_3] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have hBMemRoots := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => mapDomainEqDegree p a l) (finsuppEqB l b)
  simp only [addIdentity_15, finsuppIdentity_71, ↓reduceIte] at h
  have := hd b hBMemRoots l
  omega

lemma finsuppMapDomain_3 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : ProjectiveVarietiesCondition fun _ : Fin 1 => m + 1) (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, mapDomainEqDegree p b i ≤ d * p ^ m) :
    asIdealEqP p (1 : ι → ℝ) (Finsupp.mapDomain (elimInr_7 l) I + filterInProof_20 l b) ≤
      asIdealEqP p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [Arithmetic.V.GrowthSteps.PrimeCharPCondition_7.depIdentity, Arithmetic.V.GrowthSteps.PrimeCharPCondition_7.depIdentity, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, mapDomainEqDegree p (Finsupp.mapDomain (elimInr_7 l) I + filterInProof_20 l b) i =
      mapDomainEqDegree p I 0 + ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p b i := by
    rw [← Finset.add_sum_erase _ _ hl, addIdentity_15, finsuppIdentity_71, filterEqZero_4]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [addIdentity_15, finsuppIdentity_71, filterIdentity_21 l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, mapDomainEqDegree p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end ArithmeticFixedDegreeCondition

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace PrimeSupportCondition_2

theorem sumEqSupport {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjectiveVarietiesCondition dep) :
    ∑ l, mapDomainEqDegree p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem finsuppIdentity_4 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) : asIdealEqP p 1 b = ((∑ l, mapDomainEqDegree p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sumEqSupport]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end PrimeSupportCondition_2

theorem memRestrictSupportIffPowPos : PrimeSupportCondition_2 := by
  intro p _ m K ι _ _ _ P d h
  rw [submoduleDep, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show asIdealEqP p 1 b ≤ d
  rw [PrimeSupportCondition_2.finsuppIdentity_4, div_le_iff₀ hp]
  exact_mod_cast h b hb

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace PrimeCondition_14

private theorem sumEqFinsupp_2 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : ProjectiveVarietiesCondition dep) :
    ∑ l, mapDomainEqDegree p b l = Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) b := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end PrimeCondition_14

open PrimeCondition_14 in
theorem primeCondition_6 : PrimeCondition_14 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sumEqFinsupp_2]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps

theorem primeCondition_3 : PrimeCondition_17 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, hform⟩ := hQ
  refine ⟨R, depIffSupport.2 fun a ha => (depIffSupport.1 hR a ha).trans (by exact_mod_cast hk), hform⟩

end Arithmetic.FixedDegree

end
