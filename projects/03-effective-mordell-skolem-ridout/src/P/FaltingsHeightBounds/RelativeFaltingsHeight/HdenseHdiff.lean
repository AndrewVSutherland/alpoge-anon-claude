module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixDenseRangeCondition
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EqZeroOrPosIsEmpty

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12

open MvPolynomial

variable {g M : ℕ}

private theorem evalIdentity_275 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P z =
      eval₂ i (fun c => expInProof_2 M τ z c) P :=
  MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P

private theorem mvPolynomialIff_5 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔ ∀ z, eval₂ i (fun c => expInProof_2 M τ z c) P = 0 := by
  rw [idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  simp only [evalIdentity_275, Pi.zero_apply]

private theorem evalGt_5 {ι L E : Type} [Field L] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : L →+* ℂ) {r : ι → E → ℂ} (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private theorem mvPolynomialIdentity_27 {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem coeffNeAlgebraMap {ι L : Type} [Field L] [Algebra L ℂ] (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L), LinearIndependent L w ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (w k) * map (algebraMap L ℂ) (Q k) := by
  classical
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, mul_comm, hQ]

variable [Algebra AlgebraicClosureCarrier ℂ]

private theorem hMemIdeal {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelAlgebraMapCondition τ) (hM : 0 < M)
    (hθ : ∀ z, expInProof_2 M τ z ≠ 0) (hdenseImpl : DenseRange (mapsToIdentity τ))
    (hdiff : ∀ c, Differentiable ℂ fun z => expInProof_2 M τ z c)
    {H : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ} {d : ℕ} (hH : H.IsHomogeneous d)
    (hrel : H ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M) :
    H ∈ Ideal.map (MvPolynomial.map (algebraMap AlgebraicClosureCarrier ℂ)) (idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M) := by
  obtain ⟨m, w, Q, hw, hsupp, hHeq⟩ := coeffNeAlgebraMap (L := AlgebraicClosureCarrier) H
  have multinomialInProof_2 : ∀ k, (Q k).IsHomogeneous d := fun k _ hα => hH (hsupp k _ hα)
  have hvan : ∀ k (q : Fin g ⊕ Fin g → ℚ),
      eval₂ (algebraMap AlgebraicClosureCarrier ℂ) (fun c => expInProof_2 M τ (mapsToIdentity τ q) c) (Q k) = 0 := by
    intro k q
    obtain ⟨y, κ, hy⟩ := hτ.2 M q hM
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hθ (mapsToIdentity τ q) (by rw [hy, zero_smul])
    have hk : ∀ k, eval₂ (algebraMap AlgebraicClosureCarrier ℂ) (fun c => κ * algebraMap AlgebraicClosureCarrier ℂ (y c)) (Q k) =
        κ ^ d * algebraMap AlgebraicClosureCarrier ℂ (eval₂ (RingHom.id AlgebraicClosureCarrier) y (Q k)) := by
      intro k
      have h1 := mvPolynomialIdentity_27 (algebraMap AlgebraicClosureCarrier ℂ) (multinomialInProof_2 k) κ (algebraMap AlgebraicClosureCarrier ℂ ∘ y)
      have h2 := eval₂_comp_left (algebraMap AlgebraicClosureCarrier ℂ) (RingHom.id AlgebraicClosureCarrier) y (Q k)
      rw [RingHom.comp_id] at h2
      simp only [Function.comp_apply] at h1
      rw [h1, h2]
    have h0 := (mvPolynomialIff_5 (RingHom.id ℂ) τ H).1 hrel (mapsToIdentity τ q)
    rw [hy, hHeq, eval₂_sum] at h0
    simp only [eval₂_mul, eval₂_C, eval₂_map, RingHom.id_comp, RingHom.id_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, hk] at h0
    have h3 : κ ^ d * ∑ k, eval₂ (RingHom.id AlgebraicClosureCarrier) y (Q k) • w k =
        ∑ k, w k * (κ ^ d * algebraMap AlgebraicClosureCarrier ℂ (eval₂ (RingHom.id AlgebraicClosureCarrier) y (Q k))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def]
      ring
    rw [h0] at h3
    have hsum := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hκ)
    have hak := Fintype.linearIndependent_iff.1 hw _ hsum k
    rw [hy]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hk, hak, map_zero, mul_zero]
  have hAlgebraMapEqBy_57 : ∀ k, Q k ∈ idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M := by
    intro k
    rw [mvPolynomialIff_5]
    have hcont : Continuous fun z => eval₂ (algebraMap AlgebraicClosureCarrier ℂ) (fun c => expInProof_2 M τ z c) (Q k) :=
      (evalGt_5 _ hdiff (Q k)).continuous
    have heq := hdenseImpl.equalizer hcont continuous_const (by funext q; exact hvan k q)
    exact fun z => congrFun heq z
  rw [hHeq]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hAlgebraMapEqBy_57 k))

public theorem hdenseHdiff : MatrixDenseRangeCondition := by
  intro _ g M τ hg hM hτ hθ hdenseImpl hdiff P hP
  rw [← sum_homogeneousComponent P]
  exact Ideal.sum_mem _ fun d _ => hMemIdeal hτ hM hθ hdenseImpl hdiff
    (homogeneousComponent_isHomogeneous d P)
    (eqZeroOrPosIsEmpty g M hg ℂ (RingHom.id ℂ) τ hτ.1 P hP d)

end Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12
