import P.NumberFieldAbc.DenominatorBounds.EtaleCoordinates
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff
import P.NumberFieldAbc.UniformEffectiveAlgebra.CharZeroDerivationCondition
import P.NumberFieldAbc.DenominatorBounds.IterateIterateSuccApply
import P.NumberFieldAbc.UniformEffectiveAlgebra.MvPolynomial3

section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace LiftCondition_12

def extendSingle {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem extendSingleIdentity {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (extendSingle e l₀ v d l) = extendSingle e l₀ (φ ∘ v) (φ d) l := by
  unfold extendSingle
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem extendSingleEqSum {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * extendSingle e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold extendSingle
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem extendSingleEqZero {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (hspanImpl : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := extendSingle e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have mulLeAdd : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [extendSingleEqSum he]
    have hvImpl : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [hvImpl]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ mulLeAdd i
  exact hle (hspanImpl m)

theorem injectiveInProof_16 {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' hkkImpl
  by_contra hNeInProof
  exact h (Matrix.det_zero_of_column_eq hNeInProof fun i => by simp [hkkImpl])

theorem rangeNotMem {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (aevalElim_16 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := aevalElim_16
  by_contra hallImpl
  push Not at hallImpl
  have he := injectiveInProof_16 M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (hallImpl l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := hallImpl l
    exact congrFun hz k)

end LiftCondition_12

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

end

end

section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace LiftCondition_6

def mvPolynomialInProof_202 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem aevalIdentity_76 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (mvPolynomialInProof_202 Q) := by
  unfold subst mvPolynomialInProof_202
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeffEqAeval_2 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((mvPolynomialInProof_202 Q).coeff m) := by
  rw [aevalIdentity_76, coeff_map]
  rfl

theorem mvPolynomialEqZero_11 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (mvPolynomialInProof_202 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [mvPolynomialInProof_202, MvPolynomialBoundedDegreeCondition.sumAlgEquivEqCoeff] using key

theorem boundedDegreeMvPolynomial_12 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded g Q)
    (m : ι →₀ ℕ) : Bounded g ((mvPolynomialInProof_202 Q).coeff m) :=
  MvPolynomialBoundedDegreeCondition.boundedDegreeSumAlgEquiv (MvPolynomialBoundedDegreeCondition.boundedDegreeRename hQ _) m

theorem sumIdentity_39 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

def kindInProof {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem injectiveInProof_65 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (kindInProof : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [kindInProof] using DFunLike.congr_fun h j)

def mvPolynomialInProof_203 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (kindInProof β) (a β)

theorem mvPolynomialIdentity_121 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvPolynomialInProof_203 a).coeff (kindInProof β) = a β := by
  classical
  rw [mvPolynomialInProof_203, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (injectiveInProof_65 h) hβ'
  · simp

theorem aevalEqSum_2 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (mvPolynomialInProof_203 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [mvPolynomialInProof_203, aeval_monomial, Finsupp.prod_fintype, kindInProof, Algebra.smul_def]

theorem mvPolynomialNeZero_9 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : mvPolynomialInProof_203 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := mvPolynomialIdentity_121 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def fieldEqRange {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

theorem actionEqY {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (kindInProof m)
  have hkerImpl : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerImpl
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hme : m = kindInProof fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [kindInProof]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hme]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

end LiftCondition_6

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

end

end

section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

def mvPolynomialInProof_159 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)

def MvPolynomialAevalCondition_20 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), AevalPderivCondition T ρ x → aeval x (mvPolynomialInProof_159 T ρ) ≠ 0

def IsDomainMvPolynomialCondition_2 : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A]
    (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) →
      mvPolynomialInProof_159 T ρ ∉ P →
    ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0

def CharZeroPointCondition_2 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι]
    (z : PointImpl K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : PointImpl K' F), SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def ArithmeticVariantsCondition_16 : Prop := MvPolynomialAevalCondition_20 → IsDomainMvPolynomialCondition_2 → CharZeroPointCondition_2 →
    TopologicalSpaceENNRealCondition.CharZeroPointCondition

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

end

end

section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem matrixAeval_3 : MvPolynomialAevalCondition_20 := by
  intro ι R F _ _ _ _ _ T ρ x hx hdetImpl
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} =>
        pderiv (j : ι) (ρ i))).symm.trans hdetImpl
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have hvImpl : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have mulLeAdd := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at mulLeAdd
    rw [← mulLeAdd]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun hvImpl j
  simpa [v, j.2] using hj

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

end

end

section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

namespace ArithmeticVariantsCondition_16

theorem evalEqAeval_8 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem aevalIdentity_166 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) =
        aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem unfoldRingHomGt {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvPolynomialInProof_159 T (fun i => map ψ (ρ i)) = map ψ (mvPolynomialInProof_159 T ρ) := by
  unfold mvPolynomialInProof_159
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end ArithmeticVariantsCondition_16

open ArithmeticVariantsCondition_16 in
theorem hdownHlift : ArithmeticVariantsCondition_16 := by
  intro hdetImpl hdownImpl hlift K F π ι _ _ _ _ _ z p T ρ x hp hclos het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let mvPolynomialAeval_75 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hvalImpl : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, PointImpl.val, hp k]
  have hmapImpl : (fun i => map z.φ (mvPolynomialAeval_75 i)) = fun i => TopologicalSpaceENNRealCondition.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [mvPolynomialAeval_75, aevalIdentity_166, hvalImpl, TopologicalSpaceENNRealCondition.subst]
  have hComapAlgebraMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (mvPolynomialAeval_75 i) = aeval x (TopologicalSpaceENNRealCondition.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hmapImpl i, hComapAlgebraMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, mvPolynomialAeval_75 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hjacImpl : mvPolynomialInProof_159 T mvPolynomialAeval_75 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hComapAlgebraMap, ← unfoldRingHomGt, hmapImpl] at h
    exact hdetImpl ι F F T _ x het h
  obtain ⟨q, hq, hqPImpl, hNormIdentity_4, hLogLePow_13⟩ := hdownImpl ι z.A T mvPolynomialAeval_75 P hPprime hmem hjacImpl
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzeroImpl, hind, hadj⟩ := hlift K F ι z T x q hq hclos hqPImpl hLogLePow_13
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzeroImpl (mvPolynomialAeval_75 i) (hNormIdentity_4 i hi)
  rwa [evalEqAeval_8] at h

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

end

end
