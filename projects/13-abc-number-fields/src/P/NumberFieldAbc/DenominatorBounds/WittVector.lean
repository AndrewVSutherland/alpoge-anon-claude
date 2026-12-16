import P.NumberFieldAbc.DenominatorBounds.Bottom
import P.NumberFieldAbc.DenominatorBounds.UnfoldSubmoduleLe
import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.AbcPolynomialMethod.AllDegreesAbcConstants.InfinitePlaceEqFinrank
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

namespace MemMulMemMulInductionOnTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixCoeffCarrier K n ι} (h : A ∈ submoduleDep p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ submoduleDep p _ K ω y := depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

theorem prodMemDep {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatrixCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ submoduleDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ submoduleDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prodMemSubmoduleDep {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatrixCoeffCarrier K n ι)
    (h : ∀ j, A j ∈ submoduleDep p _ K ω γ) : ∏ j, A j ∈ submoduleDep p _ K ω (a * γ) := by
  have := prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mulMemDep_2 {ι : Type} {M : Submodule K (MatrixCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatrixCoeffCarrier K n ι}
    (hx : x ∈ M * submoduleDep p _ K 1 c) (hy : y ∈ submoduleDep p _ K 1 c') : x * y ∈ M * submoduleDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulMemDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem submoduleBound_11 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    submoduleInProof_15 p K n b r * submoduleDep p _ K 1 c ≤ submoduleInProof_15 p K n k r * submoduleDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      qMemDep h (by exact_mod_cast hb)))
    fun _ h => qMemDep h hc

def isOfFinOrderEqValuationIdentity {ι : Type} (l : ι) (j : ℕ) (h : j < n) : elimInr fun _ : ι => n := ⟨(l, j), h⟩

def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixCoeffCarrier K n ι :=
  (aevalIdentity p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittVector_63 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_22 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_63 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem submoduleDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ submoduleDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValuationIdentity l 0 hn) : MatrixCoeffCarrier K n ι) := dif_pos hn
  rw [grpOverInr, hu, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natDegreeBound, isOfFinOrderEqValuationIdentity, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem aevalIdentityIdentity_53 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalIdentity p (fun _ : α => n) K a).coeff j) =
      (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValuationIdentity a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem evalConditionDen_2 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatrixCoeffCarrier K n (α ⊕ β)) (g : MatrixCoeffCarrier K n (α ⊕ β))
    (h : ∀ j, EvalCondition p K n den num (P j - g * R j)) :
    EvalCondition p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem evalConditionDen_3 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatrixCoeffCarrier K n (α ⊕ β)} (a : ℕ) (h : EvalCondition p K n den num (Y - Z)) :
    EvalCondition p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem pullInl {α β : Type} (u : α) :
    aevalIdentityInl_2 p K n (β := β) u = pull p K n Sum.inl (grpOverInr p K n u) := by
  rw [grpOverInr, map_pow, aevalIdentityIdentity_53]
  rfl

theorem denPull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aevalIdentityInl p K n (β := β) den =
      pull p K n Sum.inl ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, aevalIdentityInl]
  congr 1
  have hmapImpl : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K)) = mvPolynomialWittVector p K fun a =>
          aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [mvPolynomialWittVector, comp_eval₂Hom, mvPolynomialWittVector]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact aevalIdentityIdentity_53 a j
  rw [← hmapImpl, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denSubmoduleDep {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : aevalIdentityInl p K n (β := β) den ∈ submoduleDep p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalIdentityInl p K n (β := β) den =
      ((wittVector_63 p n (MatrixCoeffCarrier K n (α ⊕ β))).comp
          (mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolynomialWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_63 p n (MatrixCoeffCarrier K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (MatrixCoeffCarrier K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatrixCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_22, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powMemDep (submoduleDepMembership_3 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end MemMulMemMulInductionOnTheory

end Arithmetic.V.DegreeOneTransfer

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.IntegerPointTransfer

section grpOverPrimes_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def elimInr_16 (m : ℕ) (l : ι) : elimInr fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem aevalIdentityEqSuccPos (m : ℕ) (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInr_16 m l) := by
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos, Nat.add_sub_cancel]

theorem depInProof_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natDegreeBound p (elimInr_16 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, elimInr_16, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeffMemAdd (m : ℕ) {κ : Type} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ submoduleInProof_15 p K (m + 1) k r := by
  have hd : asIdealEqP p (1 : κ → ℝ)
      (Finsupp.single (elimInr_16 m i) (p ^ m)) = 1 := by
    rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact depInProof_48 m 1 i
  have hs : ∀ a ∈ (X (elimInr_16 m i) ^ p ^ m :
      idealMvPowerSeries K fun _ : κ => m + 1).support, a = Finsupp.single (elimInr_16 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (elimInr_16 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (elimInr_16 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem grpOverMemSubmoduleDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWeightTheory.bMemMonomial
    (f := fun l => elimInr_16 m l) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos m l) hb
  have hw : asIdealEqP p τ (FinsuppWeightTheory.up (fun l => elimInr_16 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWeightTheory.finsuppIdentity_9 (fun l => depInProof_48 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end grpOverPrimes_2

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittVector_25 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_3 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_25 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem wittVectorEqGrpOver {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittVector_25 (idealMvPowerSeries K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_25 K m) P)) := by
  have h : (wittVector_25 (idealMvPowerSeries K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (wittVector_25 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_3,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_3, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem denGrpOver {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    aevalIdentityInl p K (m + 1) (β := β) den = grpOver p _ K (rename Sum.inl (map (wittVector_25 K m) den)) := by
  rw [← wittVectorEqGrpOver m Sum.inl den, wittVectorEqCoeff_3, aevalIdentityInl, mvPolynomialWittVector, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem grpOverInl {α β : Type} (n : ℕ) (a : α) : aevalIdentityInl_2 p K n (β := β) a =
    grpOver p _ K (X (.inl a)) := by
  rw [aevalIdentityInl_2, grpOver, aeval_X]

theorem grpOverMemEval {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    grpOver p (fun _ : ι => m + 1) K (rename (y q) (map (wittVector_25 K m) (Rel q))) ∈
      submoduleInProof_15 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← wittVectorEqGrpOver, wittVectorEqCoeff_3]
  exact coeffMemAdd m _ k q hk

theorem mvPolynomialLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem depMembership_4 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p _ K τ (τ l) := by
  have h := grpOverMemSubmoduleDep_2 (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pullIdentity_23 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem wittVectorEqAevalIdentity_3 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalIdentity p (fun _ : σ => n) K l) =
        aevalIdentity p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (aevalIdentity p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aevalIdentity, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact depEqCoeff _ _
  · simp only [aevalIdentity, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem wittVectorEqEval {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pullIdentity_23]
  · funext l
    exact wittVectorEqAevalIdentity_3 n e (y l)
end pull

section submoduleInProof_82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem powMemDep_3 {M : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ submoduleDep p dep K 1 c)
    (hy : y ∈ submoduleDep p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * submoduleDep p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine depBound_5 ?_ (mulMemDep (powMemDep hx i) (powMemDep hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end submoduleInProof_82

end Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory

end

end

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module Arithmetic.modularFormCard Arithmetic.F AbcStatement

theorem oneNeZeroHspanLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ varLocalHeight x := by
  have h := finrankCastPos_2 F x 1 one_ne_zero
  have hspanImpl : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : normFinrank (1 : 𝓞 F) = 0 := by simp [normFinrank]
  rw [hspanImpl, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (houseBound_14 w _))
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_4] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * varLocalHeight x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem normEqNormFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    intLogHeight (Algebra.norm ℤ x) = normFinrank x := by
  unfold intLogHeight normFinrank
  rw [max_eq_right (NormEqProdEmbeddingsHxyTheory.absNormBound x hx)]

theorem finrankFinrankPos : NumberFieldMaxCondition := by
  intro F _ _
  refine ⟨oneLeLogDiscr_2, fun x y => ?_⟩
  obtain ⟨hmul, haddImpl, hneg, hnn, hdivImpl, hnorm, -, hint⟩ := finrankBoundFinrankNonneg F x y
  refine ⟨hmul, haddImpl, hneg, hnn, hdivImpl, oneNeZeroHspanLe x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * varLocalHeight (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [intLogHeight] using this
    · rw [normEqNormFinrank x hx]
      exact (hnorm hx).2
  · intro hx
    rw [normEqNormFinrank x hx, infinitePlaceEqNormFinrank x hx]
  · intro L hL
    refine ⟨fun h w => ?_, lBound_8 hL⟩
    have h1 : w (x : F) ≤ Real.exp (varLocalHeight x) := by
      unfold varLocalHeight
      rw [Real.exp_log (by positivity)]
      exact (houseBound_14 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end Arithmetic.V.DegreeOneTransfer

end
