module

public import P.DiophantineApplications.PowerSeriesAtPoints.PowerSeriesCommutes

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace DerivMulNotMemTheory

open Polynomial MulEqLinearIndependentSmulTheory CommutesPowerSeriesTheory

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def rangeNatDegree_11 (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem coeffIdentity_185 (q : L[X]) (n : ℕ) : (rangeNatDegree_11 δ q).coeff n = δ (q.coeff n) := by
  rw [rangeNatDegree_11, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem natDegreeBound_22 (q : L[X]) : (rangeNatDegree_11 δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeffIdentity_185, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem aevalIdentity_42 {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (rangeNatDegree_11 δ q) := by
  rw [aeval_eq_sum_range, rangeNatDegree_11, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

theorem aevalIdentity_221 (j : 𝓑.CardCarrier ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (rangeNatDegree_11 (P.pd j) q) :=
  aevalIdentity_42 (P.pd j) (Y.pd j) (Y.hAlgebraMapIdentity_2 j) _ (Y.hValueEqZero_5 j _) q

theorem mapSumDerivationGt (j : 𝓑.CardCarrier ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (gramEqDet 𝓑 Y.y a) = gramEqDet 𝓑 Y.y (fun l => rangeNatDegree_11 (P.pd j) (a l)) := by
  simp only [gramEqDet, map_sum, Derivation.leibniz, Y.hValueEqZero_5, aevalIdentity_221, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem pderivMemSupported (j : 𝓑.CardCarrier ⊕ ι) {f : Y.E} (hf : f ∈ subalgebraInProof_17 Y) : Y.pd j f ∈ subalgebraInProof_17 Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (mapSumDerivationGt Y j a).symm⟩

def localRingImpl (𝔭 : Ideal (subalgebraInProof_17 Y)) (hWeightedHomogeneousComponent : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : subalgebraInProof_17 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ subalgebraInProof_17 Y}
  mul_mem' := by
    rintro f g ⟨s, hs, hsfImpl⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', hWeightedHomogeneousComponent.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : subalgebraInProof_17 Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem hsfImpl hsg
  add_mem' := by
    rintro f g ⟨s, hs, hsfImpl⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', hWeightedHomogeneousComponent.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : subalgebraInProof_17 Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 hsfImpl) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 hWeightedHomogeneousComponent.ne_top, by
    simp⟩

theorem localRingIffMvPolynomial {𝔭 : Ideal (subalgebraInProof_17 Y)} {hWeightedHomogeneousComponent : 𝔭.IsPrime} {f : Y.E} :
    f ∈ localRingImpl Y 𝔭 hWeightedHomogeneousComponent ↔ ∃ s : subalgebraInProof_17 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ subalgebraInProof_17 Y := Iff.rfl

theorem aMemLocalRing {𝔭 : Ideal (subalgebraInProof_17 Y)} (hWeightedHomogeneousComponent : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ subalgebraInProof_17 Y) :
    f ∈ localRingImpl Y 𝔭 hWeightedHomogeneousComponent :=
  ⟨1, (Ideal.ne_top_iff_one _).1 hWeightedHomogeneousComponent.ne_top, by simpa using hf⟩

theorem localRingMembership_4 (j : 𝓑.CardCarrier ⊕ ι) {𝔭 : Ideal (subalgebraInProof_17 Y)} (hWeightedHomogeneousComponent : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ localRingImpl Y 𝔭 hWeightedHomogeneousComponent) : Y.pd j f ∈ localRingImpl Y 𝔭 hWeightedHomogeneousComponent := by
  obtain ⟨s, hs, hsfImpl⟩ := hf
  refine ⟨s * s, hWeightedHomogeneousComponent.mul_notMem hs hs, ?_⟩
  have e : ((s * s : subalgebraInProof_17 Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (pderivMemSupported Y j hsfImpl)) (mul_mem (pderivMemSupported Y j s.2) hsfImpl)

theorem fMemSubalgebra_3 {f : Y.E}
    (h : ∀ (𝔪 : Ideal (subalgebraInProof_17 Y)) (hIdealDivisibility : 𝔪.IsMaximal), f ∈ localRingImpl Y 𝔪 hIdealDivisibility.isPrime) : f ∈ subalgebraInProof_17 Y := by
  let I : Ideal (subalgebraInProof_17 Y) :=
    { carrier := {s | (s : Y.E) * f ∈ subalgebraInProof_17 Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : subalgebraInProof_17 Y) : Y.E) * f ∈ subalgebraInProof_17 Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : subalgebraInProof_17 Y) : Y.E) * f ∈ subalgebraInProof_17 Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : subalgebraInProof_17 Y) : Y.E) * f ∈ subalgebraInProof_17 Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : subalgebraInProof_17 Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, hsfImpl⟩ := h M hM
    exact absurd (hIM hsfImpl) hs

theorem linearIndependentPairIffNe {p q : 𝓑.CardCarrier ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsuImpl
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hsuImpl
      exact ⟨hsuImpl, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hsuImpl
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, hsuImpl, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.intermediateFieldGt ({p}ᶜ : Set (𝓑.CardCarrier ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem aevalIffEqAeval (p : 𝓑.CardCarrier ⊕ ι) : Y.aevalIff_4 p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [EtaleCoordinatesCoordConstPrimesData.aevalIff_4]

theorem localRingMembership_2 (p : 𝓑.CardCarrier ⊕ ι) : Y.aevalIff_4 p ∈ subalgebraInProof_17 Y := aevalIffEqAeval Y p ▸ aevalMemAdjoin Y _

theorem valueEqSub (p q : 𝓑.CardCarrier ⊕ ι) : valueImpl Y q ⟨_, localRingMembership_2 Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.aevalIff_4 p, localRingMembership_2 Y p⟩ : subalgebraInProof_17 Y) = ⟨_, aevalMemAdjoin Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (aevalIffEqAeval Y p)
  rw [e, valueImpl, aevalIdentity_226]
  simp

def idealSubalgebra (p : 𝓑.CardCarrier ⊕ ι) : Ideal (subalgebraInProof_17 Y) := RingHom.ker (valueImpl Y p)

theorem idealSubalgebraIsMaximal (p : 𝓑.CardCarrier ⊕ ι) : (idealSubalgebra Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem idealSubalgebraIffValue {p : 𝓑.CardCarrier ⊕ ι} {b : subalgebraInProof_17 Y} : b ∈ idealSubalgebra Y p ↔ valueImpl Y p b = 0 :=
  RingHom.mem_ker

theorem injectiveIdealSubalgebra : Function.Injective (idealSubalgebra Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, localRingMembership_2 Y p⟩ : subalgebraInProof_17 Y) ∈ idealSubalgebra Y p := by
    rw [idealSubalgebraIffValue, valueEqSub, sub_self]
  rw [hpq, idealSubalgebraIffValue, valueEqSub, sub_eq_zero] at hp
  exact linearIndependentPairIffNe (Ne.symm h) hp

theorem mulEqAeval_2 {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    gramEqDet 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * gramEqDet 𝓑 φ a := by
  simp [gramEqDet, Finset.mul_sum, mul_assoc]

def elimOnePoint (p : 𝓑.CardCarrier ⊕ ι) : Y.E := gramEqDet 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem subalgebraMembership_19 (p : 𝓑.CardCarrier ⊕ ι) : elimOnePoint Y p ∈ subalgebraInProof_17 Y := ⟨_, rfl⟩

theorem kernelEqSub (p : 𝓑.CardCarrier ⊕ ι) : Y.kernel p = elimOnePoint Y p / Y.aevalIff_4 p := by
  simp [EtaleCoordinatesCoordConstPrimesData.kernel, elimOnePoint, gramEqDet, Algebra.smul_def]

theorem valueEqOne_3 (p : 𝓑.CardCarrier ⊕ ι) : valueImpl Y p ⟨_, subalgebraMembership_19 Y p⟩ = 1 := by
  refine (yIdentityEq_2 Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (subalgebraMembership_19 Y p)).trans ?_
  rw [gramEqDet]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← dualEqOne 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem algebraMapEqAevalIff (p : 𝓑.CardCarrier ⊕ ι) (b : subalgebraInProof_17 Y) : ∃ c ∈ subalgebraInProof_17 Y,
    (b : Y.E) * elimOnePoint Y p - algebraMap P.L Y.E (valueImpl Y p b) * elimOnePoint Y p = Y.aevalIff_4 p * c := by
  set a := imLmEqReLm Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := valueImpl Y p b
  have hvImpl : v = gramEqDet 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := mulEq 𝓑 a E - fun l => C v * E l
  have oneLeExpExp : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [mvPolynomialIdentity_18 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, mulEq, eval_finset_sum, E, hvImpl, gramEqDet,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, dualEqAeval, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨gramEqDet 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [aevalIffEqAeval, ← mulEqAeval_2]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (oneLeExpExp _)]
  rw [show δ = mulEq 𝓑 a E - fun l => C v * E l from rfl, flatMemGt_2, ← mulIdentity_139, mulEqAlgebraMap_3,
    show gramEqDet 𝓑 Y.y a = b from fIdentity_24 Y b]
  rfl

end DerivMulNotMemTheory
end Corollaries.Curves
