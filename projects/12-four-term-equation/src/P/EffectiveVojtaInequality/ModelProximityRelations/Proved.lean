module
public import P.EffectiveVojtaInequality.ModelProximityRelations.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open MvPolynomial Arithmetic.V
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.WittVectorMethod.BlowupSubstitution (GenFrRootJacData)

namespace MvPolynomialSubfieldCarrier

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def mvPolynomialInProof_607 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem derivationEqEval_5 {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 (f ∘ c) x φ = eval₂ f x (mvPolynomialInProof_607 c φ) := by
  have h : derivationInProof_2 (f ∘ c) x = (eval₂Hom f x).comp (mvPolynomialInProof_607 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((derivationInProof_2 (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (mvPolynomialInProof_607 c)).comp C)) r
    · rintro (g | i) <;> simp [derivationInProof_2, mvPolynomialInProof_607]
  exact RingHom.congr_fun h φ

theorem mvPolynomialEqPderiv_5 {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    mvPolynomialInProof_607 c (pderiv (Sum.inr o) φ) = pderiv o (mvPolynomialInProof_607 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_607, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : mvPolynomialInProof_607 c (pderiv (Sum.inr o) (X n)) = pderiv o (mvPolynomialInProof_607 c (X n)) := by
      rcases n with g | j
      · simp [mvPolynomialInProof_607, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [mvPolynomialInProof_607, pderiv_X]
        · simp [mvPolynomialInProof_607, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem mvPolynomialLeTotalDegree_12 {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvPolynomialInProof_607 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (mvPolynomialInProof_607 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [mvPolynomialInProof_607, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (mvPolynomialInProof_607 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [mvPolynomialInProof_607]
    · simpa [mvPolynomialInProof_607, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem mvPolynomialAeval_2 {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : AevalCondition_2 I c) : AevalCondition_2 I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : ModelInProof γ s Φ B)

def den : MvPolynomial (Fin s) Λ := mvPolynomialInProof_607 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def polynomialMvPolynomial_34 : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (mvPolynomialInProof_607 c)

def existsMvPolynomialAeval_2 : Polynomial (Loc c 𝓜) := 𝓜.W.map (polynomialMvPolynomial_34 c 𝓜)

abbrev OverSpecOpensData : Type := AdjoinRoot (existsMvPolynomialAeval_2 c 𝓜)

def subInProof_8 : MvPolynomial (γ ⊕ Fin s) ℤ →+* OverSpecOpensData c 𝓜 := (AdjoinRoot.of _).comp (polynomialMvPolynomial_34 c 𝓜)

def linearMapToContinuousLinearMap (i : Fin s) : OverSpecOpensData c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def aevalIdentity_4 : OverSpecOpensData c 𝓜 := AdjoinRoot.root _

theorem isUnitInProof_83 : IsUnit (subInProof_8 c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def isUnitUnit : OverSpecOpensData c 𝓜 := ↑(isUnitInProof_83 c 𝓜).unit⁻¹

def gen (f : Φ) : OverSpecOpensData c 𝓜 := isUnitUnit c 𝓜 * (𝓜.el f).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜)

theorem algebraMapEqAdjoinRoot (a : Λ) :
    algebraMap Λ (OverSpecOpensData c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem derivationIdentity_78 : derivationInProof_2 (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (linearMapToContinuousLinearMap c 𝓜) = subInProof_8 c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((derivationInProof_2 (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (linearMapToContinuousLinearMap c 𝓜)).comp C)
      ((subInProof_8 c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [derivationInProof_2, subInProof_8, polynomialMvPolynomial_34, mvPolynomialInProof_607, algebraMapEqAdjoinRoot]
    · simp [derivationInProof_2, subInProof_8, polynomialMvPolynomial_34, mvPolynomialInProof_607, linearMapToContinuousLinearMap]

theorem aevalEqDerivation_9 {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (mvPolynomialInProof_607 c φ) = derivationInProof_2 (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, derivationEqEval_5]

theorem aevalIdentity_684 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (linearMapToContinuousLinearMap c 𝓜) (mvPolynomialInProof_607 c φ) = subInProof_8 c 𝓜 φ := by
  rw [aevalEqDerivation_9, derivationIdentity_78]

theorem evalEqZero_85 : 𝓜.W.eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) = 0 := by
  rw [subInProof_8, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem genEqEval (f : Φ) :
    subInProof_8 c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) := by
  rw [gen, isUnitUnit, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem adjoinRootModelRelations {I : Ideal (MvPolynomial γ ℤ)} (infinitePlaceInProof_45 : AevalConditionIsUnitCondition 𝓜 I) (hc : AevalCondition_2 I c) :
    IsUnit (evalDerivation (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (linearMapToContinuousLinearMap c 𝓜) (aevalIdentity_4 c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = linearMapToContinuousLinearMap c 𝓜 i) ∧
    gen c 𝓜 (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, linearMapToContinuousLinearMap c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, derivationInProof_2 (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        derivationInProof_2 (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * derivationInProof_2 (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.primrecGtUnpair_2 β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.primrecGtUnpair_2 (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  infinitePlaceInProof_45 (OverSpecOpensData c 𝓜) (algebraMap Λ (OverSpecOpensData c 𝓜) ∘ c) (linearMapToContinuousLinearMap c 𝓜) (aevalIdentity_4 c 𝓜) (gen c 𝓜)
    (mvPolynomialAeval_2 c _ hc) (by rw [derivationIdentity_78]; exact isUnitInProof_83 c 𝓜)
    (by rw [evalDerivation, derivationIdentity_78]; exact evalEqZero_85 c 𝓜)
    (fun f => by rw [evalDerivation, derivationIdentity_78]; exact genEqEval c 𝓜 f)

def polynomialMvPolynomial_17 (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def totalDegreeNatDegree [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((polynomialMvPolynomial_17 𝓜 f a).coeff b).totalDegree) + 1

theorem sumBound_208 {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem genEqNatDegree (f : Φ) (a : ℕ) :
    subInProof_8 c 𝓜 𝓜.dl * gen c 𝓜 f * aevalIdentity_4 c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      subInProof_8 c 𝓜 ((polynomialMvPolynomial_17 𝓜 f a).coeff b) * aevalIdentity_4 c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) =
      (polynomialMvPolynomial_17 𝓜 f a).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, evalEqZero_85, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) * aevalIdentity_4 c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have hdegImpl : (polynomialMvPolynomial_17 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [genEqEval, h1, key, Polynomial.eval₂_eq_sum_range' (subInProof_8 c 𝓜) hdegImpl, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (infinitePlaceInProof_45 : AevalConditionIsUnitCondition 𝓜 I) (hc : AevalCondition_2 I c)
include infinitePlaceInProof_45 hc

theorem genEqOne : gen c 𝓜 (𝓜.primrecGtUnpair_2 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, oneLeExpExp, hph, -⟩ := adjoinRootModelRelations c 𝓜 infinitePlaceInProof_45 hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← oneLeExpExp i, hinv]

theorem genIdentity_5 (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.primrecGtUnpair_2 β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.primrecGtUnpair_2 (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := adjoinRootModelRelations c 𝓜 infinitePlaceInProof_45 hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.primrecGtUnpair_2 β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.primrecGtUnpair_2 (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem aevalIdentity_369 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (mvPolynomialInProof_607 c φ) = subInProof_8 c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = linearMapToContinuousLinearMap c 𝓜 := funext (adjoinRootModelRelations c 𝓜 infinitePlaceInProof_45 hc).2.2.1
  rw [h, aevalIdentity_684]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (mvPolynomialInProof_607 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (mvPolynomialInProof_607 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (mvPolynomialInProof_607 c (𝓜.P β))) = 1 := by
  have hargImpl : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (adjoinRootModelRelations c 𝓜 infinitePlaceInProof_45 hc).2.2.2.2 β hβ
  rw [hargImpl, ← mvPolynomialEqPderiv_5, ← mvPolynomialEqPderiv_5, aevalEqDerivation_9, aevalEqDerivation_9, aevalEqDerivation_9]
  exact ⟨h0, h1, h2⟩

theorem mvPolynomialEqAeval_3 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ totalDegreeNatDegree 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * aevalIdentity_4 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * aevalIdentity_4 c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => mvPolynomialInProof_607 c ((polynomialMvPolynomial_17 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := mvPolynomialLeTotalDegree_12 c ((polynomialMvPolynomial_17 𝓜 x a).coeff b)
    have h2 : ((polynomialMvPolynomial_17 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((polynomialMvPolynomial_17 𝓜 f a).coeff b).totalDegree :=
      (sumBound_208 (fun b : Fin _ => ((polynomialMvPolynomial_17 𝓜 x a).coeff b).totalDegree) b).trans
        ((sumBound_208 (fun a : Fin _ => ∑ b : Fin _, ((polynomialMvPolynomial_17 𝓜 x a).coeff b).totalDegree) a).trans
          (sumBound_208 (fun f => ∑ a : Fin _, ∑ b : Fin _, ((polynomialMvPolynomial_17 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold totalDegreeNatDegree
    omega
  · simp only [den, aevalIdentity_369 c 𝓜 infinitePlaceInProof_45 hc]
    exact genEqNatDegree c 𝓜 x a

def natDegreeInProof_7 : GenFrRootJacData Λ (OverSpecOpensData c 𝓜) s (totalDegreeNatDegree 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (adjoinRootModelRelations c 𝓜 infinitePlaceInProof_45 hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  finrankBound_2 := 𝓜.finrankBound_2
  finiteDimensionalLePow := 𝓜.finiteDimensionalLePow
  step := 𝓜.step
  P β := mvPolynomialInProof_607 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := mvPolynomialLeTotalDegree_12 c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := sumBound_208 (fun β => (𝓜.P β).totalDegree) β
    unfold totalDegreeNatDegree
    omega
  rel := rel c 𝓜 infinitePlaceInProof_45 hc
  jac β := gen c 𝓜 (𝓜.primrecGtUnpair_2 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  genEqOne := genEqOne c 𝓜 infinitePlaceInProof_45 hc
  genIdentity_5 := genIdentity_5 c 𝓜 infinitePlaceInProof_45 hc
  δ := den c 𝓜
  ω a := aevalIdentity_4 c 𝓜 ^ (a : ℕ)
  hOneIdentity_2 := pow_zero _
  hIsUnitLeG := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (mvPolynomialInProof_607 c 𝓜.dl))
      rw [aevalIdentity_369 c 𝓜 infinitePlaceInProof_45 hc]
      exact isUnitInProof_83 c 𝓜
    · have := mvPolynomialLeTotalDegree_12 c 𝓜.dl
      show (mvPolynomialInProof_607 c 𝓜.dl).totalDegree ≤ totalDegreeNatDegree 𝓜
      unfold totalDegreeNatDegree
      omega
  table := mvPolynomialEqAeval_3 c 𝓜 infinitePlaceInProof_45 hc

theorem natDegreeInProof_5 : RootGenCondition 𝓜 c (natDegreeInProof_7 c 𝓜 infinitePlaceInProof_45 hc) := by
  obtain ⟨-, hinv, -⟩ := adjoinRootModelRelations c 𝓜 infinitePlaceInProof_45 hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.primrecGtUnpair_2 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.primrecGtUnpair_2 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW hvImpl
    have hValueEqZero_20 : ∀ φ, eval₂Hom τ T (mvPolynomialInProof_607 c φ) = derivationInProof_2 (τ ∘ c) T φ := fun φ => (derivationEqEval_5 c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, hValueEqZero_20]; exact hu
    obtain ⟨hLocDerivation, hL1Impl, hL2⟩ : ∃ hLocDerivation : Loc c 𝓜 →+* S, hLocDerivation.comp (polynomialMvPolynomial_34 c 𝓜) = derivationInProof_2 (τ ∘ c) T ∧
        ∀ a, hLocDerivation (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, polynomialMvPolynomial_34, RingHom.comp_apply, IsLocalization.Away.lift_eq, hValueEqZero_20],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (existsMvPolynomialAeval_2 c 𝓜).eval₂ hLocDerivation Θ = 0 := by
      rw [existsMvPolynomialAeval_2, Polynomial.eval₂_map, hL1Impl]
      exact hW
    obtain ⟨χ, flagInProof, hθ, halg⟩ : ∃ χ : OverSpecOpensData c 𝓜 →+* S, χ.comp (subInProof_8 c 𝓜) = derivationInProof_2 (τ ∘ c) T ∧
        χ (aevalIdentity_4 c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (OverSpecOpensData c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift hLocDerivation Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, subInProof_8, RingHom.comp_apply, AdjoinRoot.lift_of, ← hL1Impl]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [algebraMapEqAdjoinRoot, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (subInProof_8 c 𝓜 𝓜.dl) * χ (isUnitUnit c 𝓜) = 1 := by
      rw [← map_mul, isUnitUnit, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (subInProof_8 c 𝓜) (aevalIdentity_4 c 𝓜)) = derivationInProof_2 (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, flagInProof]
      exact (hvImpl f).symm
    have h3 : χ (subInProof_8 c 𝓜 𝓜.dl) = derivationInProof_2 (τ ∘ c) T 𝓜.dl := by rw [← flagInProof]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (isUnitUnit c 𝓜)), h1, one_mul]

end Fintype
end MvPolynomialSubfieldCarrier

theorem natDegreeInProof_13 : ModelIdealCondition_11 := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨MvPolynomialSubfieldCarrier.totalDegreeNatDegree 𝓜, 𝓜.W.natDegree, fun I infinitePlaceInProof_45 Λ _ c hc => ?_⟩
  exact ⟨MvPolynomialSubfieldCarrier.OverSpecOpensData c 𝓜, inferInstance, inferInstance, MvPolynomialSubfieldCarrier.natDegreeInProof_7 c 𝓜 infinitePlaceInProof_45 hc,
    MvPolynomialSubfieldCarrier.natDegreeInProof_5 c 𝓜 infinitePlaceInProof_45 hc⟩

end Arithmetic.V.FinitePlaceCoreTheory
