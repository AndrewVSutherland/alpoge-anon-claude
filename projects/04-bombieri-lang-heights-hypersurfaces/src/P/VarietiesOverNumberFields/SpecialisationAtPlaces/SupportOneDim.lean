module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}

private theorem boundedDegree_8 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : Bounded g Q) : Bounded g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree_8 h hb, hz⟩

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (1 : K) := by
  classical
  have hNeInProof : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right hNeInProof.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair hNeInProof, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def pairInProof_4 (𝒜 : V.Atlas q s) (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  hIntermediateFieldEqTop := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.generates.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  aevalEqPolynomial := aevalEqPolynomial
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def dimInProof_9 (𝒜 : V.Atlas q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem pairIdentity_5 (𝒜 : V.Atlas q s) (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (pairInProof_4 𝒜 aevalEqPolynomial).x ∘ dimInProof_9 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem pairDim_2 {𝒜 : V.Atlas q s} {g g' : ℕ} (h : 𝒜.CardNatAbsCondition g) (hg : g + 1 ≤ g')
    (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : AlgebraicIndependentAlgOfSize g' (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => boundedDegreeMvPolynomial_2 g'⟩
  · change s + 1 ≤ g'
    omega
  · change AlgOfSize g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact algOfSize_5 _ (by omega)
    · exact algOfSize_4 (by omega) (ht 0 j)

theorem pairDim (𝒜 : V.Atlas q s) (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderImpl : ∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) : HeightBounds.ArithmeticEffectiveFormCondition (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) := by
  intro i j
  exact hderImpl i j

end Arithmetic.CompleteVarieties.LiftCondition_4
