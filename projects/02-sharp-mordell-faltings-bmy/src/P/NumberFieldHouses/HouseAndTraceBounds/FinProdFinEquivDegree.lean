import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev blockSizeAddLeAdd (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def finProdFinEquivInProof (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockSizeAddLeAdd j) 1

def univFilter_14 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem filterIdentity_16 (J : Finset (Fin (r * k))) (i : Fin r) :
    finProdFinEquivInProof J i = (J.filter fun j => blockSizeAddLeAdd j = i).card := by
  simp [finProdFinEquivInProof, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem degreeEqCard (J : Finset (Fin (r * k))) : (finProdFinEquivInProof J).degree = J.card := by
  simp [finProdFinEquivInProof, map_sum]

theorem prodIdentity_38 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (finProdFinEquivInProof J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockSizeAddLeAdd j) := by
  rw [finProdFinEquivInProof, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem univFilter_13 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    finProdFinEquivInProof (univFilter_14 (k := k) μ) = μ := by
  ext i
  rw [filterIdentity_16]
  have : ((univFilter_14 (k := k) μ).filter fun j => blockSizeAddLeAdd j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [univFilter_14, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section ExpSymSubmoduleValuationSubringData
variable {F : Type} [Field F]

def mvPolynomialInProof_106 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def mvPolynomialInProof_114 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (finProdFinEquivInProof J) (c J)

theorem monomialEqPowerset (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvPolynomialInProof_25 s (monomial (finProdFinEquivInProof J) a) =
      ∑ I ∈ J.powerset, monomial (finProdFinEquivInProof I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (blockSizeAddLeAdd j)) := by
  rw [mvPolynomialInProof_25, aeval_monomial, prodIdentity_38]
  have haddImpl : ∀ j : Fin (r * k),
      (C (s (blockSizeAddLeAdd j)) + X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (blockSizeAddLeAdd j) + C (s (blockSizeAddLeAdd j)) := fun _ => add_comm _ _
  simp only [haddImpl]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (finProdFinEquivInProof I) 1 := by
    rw [finProdFinEquivInProof, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem mvPolynomialEqMonomial (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvPolynomialInProof_25 s (mvPolynomialInProof_114 c) = ∑ I, monomial (finProdFinEquivInProof I) (mvPolynomialInProof_106 s c I) := by
  have h1 : mvPolynomialInProof_25 s (mvPolynomialInProof_114 c) = ∑ J, mvPolynomialInProof_25 s (monomial (finProdFinEquivInProof J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [monomialEqPowerset, mvPolynomialInProof_106, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hpowImpl : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hpowImpl, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold phaseInProof
  split_ifs
  · rfl
  · simp

theorem valueEqAeval_2 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (mvPolynomialInProof_114 c) := by
  rw [valueImpl, mvPolynomialInProof_114, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prodIdentity_38, phaseInProof, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end ExpSymSubmoduleValuationSubringData

end Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
