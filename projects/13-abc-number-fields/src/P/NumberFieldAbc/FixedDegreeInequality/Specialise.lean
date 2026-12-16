import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.ErwWittVector

noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev ArithmeticFixedDegreeCarrier_3 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def wittVector_49 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (idealMvPowerSeries S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C
      ((pderivInProof p ρ x v A q).coeff j)

def specialiseImpl (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (idealMvPowerSeries S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (pderivInProof p ρ x v A q.1.1).coeff q.1.2

def wittVector_51 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (ArithmeticFixedDegreeCarrier_3 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * aevalIdentity p (fun _ : κ => m + 1) _ a

def elimWittVector_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    Pt p (σ ⊕ ν) (ArithmeticFixedDegreeCarrier_3 m S ν κ A) :=
  Sum.elim (fun s => wittVector_51 v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        wittVector_51 v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _))
          (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * wittVector_51 v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * aevalIdentity p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (wittVector_49 (m := m) ρ x v A (i, a)) *
      aevalIdentity p (fun _ : κ => m + 1) _ a

private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem algebraMapIdentity_257 :
    (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (idealMvPowerSeries S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem specialiseInProof (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (specialiseImpl (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialiseImpl, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]

private theorem mvPolynomialSpecialise (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) = algebraMap K (idealMvPowerSeries S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    specialiseInProof, MvPolynomial.algebraMap_apply]

private theorem wittVectorIdentity_17 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, specialiseInProof, WittVector.map_coeff]

private theorem wittVectorEqAevalIdentity_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom)
      (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) =
        aevalIdentity p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem wittVectorMvPolynomial_5 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (idealMvPowerSeries S fun _ : ν × A => m + 1) →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A)
        (wittVector_49 (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) (pderivInProof p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, wittVector_49, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialiseImpl]
    exact aeval_X _ _
  · rw [specialiseInProof]

private theorem wittVectorMvPolynomial_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom)
      (wittVector_51 (m := m) v A l) = wittVectorAevalIdentity_5 p m v l := by
  simp only [wittVector_51, wittVectorAevalIdentity_5, map_sum, map_mul, wittVectorIdentity_17, wittVectorEqAevalIdentity_2]

private theorem wittVectorEqEval_3 (x : Pt p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) (mvPolynomialWittVector p K x P) =
      eval₂ (WittVector.map (algebraMap K (idealMvPowerSeries S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [Arithmetic.WittVectorMethod.RationalPointInProof.mvPolynomialWittVector, coe_eval₂Hom, map_eval₂, algebraMapIdentity_257]

private theorem inlIdentity_70 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    evalWittVector_3 p m ρ x v (.inl s) = wittVectorAevalIdentity_5 p m v (.inl s) := by
  simp [evalWittVector_3, mvPolynomialWittVector_8]

private theorem inrEqEval (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    evalWittVector_3 p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (idealMvPowerSeries S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittVectorAevalIdentity_5 p m v l) (ρ i) -
      WittVector.map C (mvPolynomialWittVector p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1)) (wittVectorAevalIdentity_5 p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (idealMvPowerSeries S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + wittVectorAevalIdentity_5 p m v l)) ?_ ?_)
  · simp only [evalWittVector_3, mvPolynomialWittVector_8, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem finsuppIdentity_89 {ι : Type} (d : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    asIdealEqP p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : elimInr fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem wittVectorMvPolynomial_7 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom)
      (elimWittVector_2 ρ x v A l) = evalWittVector_3 p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [elimWittVector_2, Sum.elim_inl]
    rw [wittVectorMvPolynomial_8, inlIdentity_70]
  | inr i =>
    rw [inrEqEval]
    simp only [elimWittVector_2, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      mvPolynomialSpecialise, wittVectorIdentity_17, wittVectorMvPolynomial_8, wittVectorEqAevalIdentity_2, wittVectorMvPolynomial_5,
      ← wittVectorEqEval_3, pderivInProof]
    have hsum : ∑ l, WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1)
          (mvPolynomialWittVector p K x (pderiv l (ρ i))) * wittVectorAevalIdentity_5 p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1)
          (mvPolynomialWittVector p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aevalIdentity p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1)
          (mvPolynomialWittVector p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aevalIdentity p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1)
          (mvPolynomialWittVector p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            aevalIdentity p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [wittVectorAevalIdentity_5, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem monomialEqSpecialise (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (monomial I' 1)).coeff I =
      specialiseImpl ρ x v A ((ev (idealMvPowerSeries S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (elimWittVector_2 ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (wittVectorMvPolynomial_7 (m := m) ρ x v A)
  rw [← hN]
  have logHeightLeFinrank : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom)
        (elimWittVector_2 (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (specialiseImpl (m := m) ρ x v A).toRingHom
        (ev (idealMvPowerSeries S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [logHeightLeFinrank, coeff_map]
  rfl

theorem specialiseMemSubmodule (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : idealMvPowerSeries S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    specialiseImpl ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), submoduleInProof_201 p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, hJImpl⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have hmonImpl : specialiseImpl ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (pderivInProof p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [specialiseImpl, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [hmonImpl]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) hJImpl
  have hdegImpl := finsuppIdentity_89 (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [submoduleDep_3, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hdegImpl]
  · rw [submoduleDep, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hdegImpl]
end Frame

end Arithmetic.FixedDegree.MapCoeffCoeffXTheory

end

noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

private def submoduleInProof_277 (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section wittVector_128
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem submoduleUnfold (p m : ℕ) (μ : Type) :
    SubmoduleMonoMonotoneErwData (mvPolynomialInProof_29 (μ := μ) p m (submoduleInProof_277 K S)) := by
  apply mvPolynomialInProof_188
  · intro U a b hab
    unfold submoduleInProof_277
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [submoduleInProof_277]
  · intro a b U U'
    unfold submoduleInProof_277
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem fMemSubmodule_9 {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : idealMvPowerSeries S fun _ : μ => m + 1) : f ∈ mvPolynomialInProof_29 p m (submoduleInProof_277 K S) n := by
  refine fun d => ?_
  unfold submoduleInProof_277
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem finsuppNonneg_2 {p m : ℕ} {μ : Type} {n : ℤ} {f : idealMvPowerSeries S fun _ : μ => m + 1}
    (hf : f ∈ mvPolynomialInProof_29 p m (submoduleInProof_277 K S) n) {d : ProjectiveVarietiesCondition fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : elimInr fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold submoduleInProof_277 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem addMemSubmodule_5 {p m : ℕ} {μ : Type} (w : elimInr fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : idealMvPowerSeries S fun _ : μ => m + 1) ∈ mvPolynomialInProof_29 p m (submoduleInProof_277 K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold submoduleInProof_277
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end wittVector_128

private theorem finsuppEqIndex_3 {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (fun w : elimInr fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, mapDomainEqDegree p I a : ℕ) : ℤ) := by
  simp only [index, mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem mulEqIndex {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : elimInr fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, mapDomainEqDegree p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem indexBound [DecidableEq σ] [DecidableEq ν] (hSub : PhaseSurjectiveSurjectivePhaseData) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (d : ProjectiveVarietiesCondition fun _ : ν × A => m + 1)
    (h : ((ev (idealMvPowerSeries S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, mapDomainEqDegree p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, mapDomainEqDegree p I a +
      Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (idealMvPowerSeries S fun _ : ν × A => m + 1) := mvPolynomialInProof_29 p m (submoduleInProof_277 K S)
  have hΦ : SubmoduleMonoMonotoneErwData Φ := submoduleUnfold p m (ν × A)
  let ω : (elimInr fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (idealMvPowerSeries S fun _ : ν × A => m + 1),
      submoduleCompletion p m Φ ω 0 (WittVector.map (C : _ →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A) s) := fun s =>
    submoduleCompletion.algebraMapIdentity_31 s fun j _ => fMemSubmodule_9 (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, submoduleCompletion p m Φ ω 0
      (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (idealMvPowerSeries S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, submoduleCompletion p m Φ ω 0
      (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (idealMvPowerSeries S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hSubmoduleCompletionEqBy : ∀ a ∈ A, submoduleCompletion p m Φ ω Γ (aevalIdentity p (fun _ : κ => m + 1)
      (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine submoduleCompletion.aevalIdentity hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have hSubmoduleCompletionEqBy_2 : ∀ a ∉ A, submoduleCompletion p m Φ ω (Γ + 1)
      (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine submoduleCompletion.aevalIdentity hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have eReal_12 : ∀ a, submoduleCompletion p m Φ ω Γ (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact hSubmoduleCompletionEqBy a ha
    · exact submoduleCompletion.mono hΦ (by omega) (hSubmoduleCompletionEqBy_2 a ha)
  have hClosedBallCons : ∀ l, submoduleCompletion p m Φ ω Γ (wittVector_51 v A l) := by
    intro l
    refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => ?_
    exact submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ (hS (v l a)) (eReal_12 a))
  have hx : ∀ l, submoduleCompletion p m Φ ω 0 (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) :=
      fun l => hS _
  have hSubmoduleCompletionWitt : ∀ q, submoduleCompletion p m Φ ω 1 (WittVector.map (C : _ →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A)
      (wittVector_49 (m := m) ρ x v A q)) := by
    intro q
    refine submoduleCompletion.algebraMapIdentity_31 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [wittVector_49, WittVector.coeff_mk, dif_pos hj']
    refine addMemSubmodule_5 _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have hEvalGtElim : ∀ l, submoduleCompletion p m Φ ω (γ l) (elimWittVector_2 ρ x v A l) := by
    rintro (s | i)
    · exact hClosedBallCons (.inl s)
    · have hT := (submoduleCompletion.aevalIdentity_10 hSub hΦ (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) (wittVector_51 v A) hK hx
        (Int.natCast_nonneg Γ) hClosedBallCons (ρ i)).2
      show submoduleCompletion p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (submoduleCompletion.add hSub hΦ (submoduleCompletion.add hSub hΦ (submoduleCompletion.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a ha => ?_
        have h0 : submoduleCompletion p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (v l a)) :=
          submoduleCompletion.mprInProof hSub hΦ _ _ fun l _ =>
            submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ (submoduleCompletion.eval hSub hΦ _ _ hK hx _) (hS _))
        exact submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ h0 (hSubmoduleCompletionEqBy_2 a (Finset.mem_compl.1 ha)))
      · refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => ?_
        exact submoduleCompletion.mono hΦ (by omega) (submoduleCompletion.mul hSub hΦ (hSubmoduleCompletionWitt (i, a)) (hSubmoduleCompletionEqBy a a.2))
  have hM := submoduleCompletion.monomialMemFinsupp hSub hΦ γ (elimWittVector_2 ρ x v A) hEvalGtElim I' I
  have h0 := finsuppNonneg_2 hM h
  rw [finsuppEqIndex_3 hΓ A I, mulEqIndex hΓ I'] at h0
  omega

end Arithmetic.FixedDegree.MapCoeffCoeffXTheory

end
