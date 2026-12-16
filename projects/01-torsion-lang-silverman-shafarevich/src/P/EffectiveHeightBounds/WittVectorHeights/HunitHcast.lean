module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

section mulInverseCancel

private theorem aevalEqSupport_9 {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (mvPolynomialInProof_109 T n E) = f n ^ (E.support.sup (sumInProof_6 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (sumInProof_6 T)
  conv_rhs => rw [E.as_sum]
  simp only [mvPolynomialInProof_109, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumInProof_6 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have hprodImpl : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ sumInProof_6 T m := by
    simp only [Finsupp.prod, sumInProof_6, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [hprodImpl]
  have hD : f n ^ D = f n ^ (D - sumInProof_6 T m) * f n ^ sumInProof_6 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ sumInProof_6 T m * u ^ sumInProof_6 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - sumInProof_6 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def inverseDen {R : Type} [CommRing R] (f : depthInProof 𝒞 d₀ d' → R)
    (t : depthInProof 𝒞 d₀ d') : R :=
  if inlInr_7 true t then f t * Ring.inverse (f (den true))
  else if inlInr_7 false t then f t * Ring.inverse (f (den false))
  else if inrInl_4 t then f t * Ring.inverse (f inrInl_3) else f t

private theorem isUnitEqAeval_3 {R : Type} [CommRing R] (f : depthInProof 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f inrInl_3))
    (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (mvPolynomialInProof_59 E) = U * aeval (inverseDen f) E := by
  classical
  unfold mvPolynomialInProof_59
  rw [aevalEqSupport_9 _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aevalEqSupport_9 _ _ _ (Ring.inverse (f (den false))) (by
    simpa [inlInr_7, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aevalEqSupport_9 _ _ _ (Ring.inverse (f inrInl_3)) (by
    simpa [inlInr_7, inrInl_3] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [inlInr_7, den]
  have e₂ : ¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true inrInl_3 := by
    simp [inlInr_7, inrInl_3]
  have e₃ : ¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false inrInl_3 := by
    simp [inlInr_7, inrInl_3]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [inverseDen, inlInr_7, inrInl_4, den, inrInl_3]

end mulInverseCancel

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem monicNatDegree_3 (c : Bool) :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (inlInr_22 c k) : mvPolynomialInProof_47 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [polynomialMvPolynomial_9, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem aevalFrame {R : Type} [CommRing R] (ψ : mvPolynomialInProof_47 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem aevalFrame_4 {R : Type} [CommRing R] (ψ : mvPolynomialInProof_47 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (mvPolynomialInProof_132 c (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := monicNatDegree_3 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← aevalFrame, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ polynomialMvPolynomial_9 c
  have hr : ∀ n, d' ≤ n → r.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt _ hc.1).trans_le ?_
    rw [Polynomial.degree_eq_natDegree hc.1.ne_zero, hc.2]
    exact_mod_cast hn
  change (∀ k : Fin d', ψ (r.coeff k) = 0) ↔ r.map ψ = 0
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact h ⟨n, hn⟩
    · rw [hr n (not_lt.1 hn), map_zero]
  · intro h k
    simpa [Polynomial.coeff_map] using congrArg (fun q => q.coeff (k : ℕ)) h

private theorem aevalMembership_43 {R : Type} [CommRing R] (ψ : mvPolynomialInProof_47 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (mvPolynomialInProof_132 c (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (mvPolynomialInProof_132 c (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (mvPolynomialInProof_132 c (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (aevalFrame_4 ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (aevalFrame_4 ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem aevalInProof_69 {R : Type} [CommRing R] (f : depthInProof 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f inrInl_3))
    (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (submoduleSpanInProof_54 : Ideal.span (rangeEqTop : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (inlInlInr (d₀ := d₀) (d' := d') rangeEqTop g e a a' i) = 0 := by
  have hz : ∀ E : mvPolynomialInProof_47 𝒞 d₀ d',
      aeval f (mvPolynomialInProof_59 E) = 0 ↔ (aeval (inverseDen f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := isUnitEqAeval_3 f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.mvPolynomialInProof_167 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.mvPolynomialInProof_167, ∀ k, aeval f (mvPolynomialInProof_59
        (mvPolynomialInProof_132 c (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ rangeEqTop, ∀ k, aeval f (mvPolynomialInProof_59
        (mvPolynomialInProof_132 c (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact aevalMembership_43 _ c _ _ (hrel.trans submoduleSpanInProof_54.symm)
  constructor
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).1 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).2 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))

private theorem aevalEqEval_11 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem hunitHcast : ConeMvPolynomialCondition_3 := by
  intro 𝒞 d₀ d' g e a a' a₀ α rangeEqTop submoduleSpanInProof_54
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : mvPolynomialInProof_47 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [aevalEqEval_11, Int.cast_eq_zero]
    simp only [hcast]
    exact aevalInProof_69 _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      rangeEqTop submoduleSpanInProof_54 g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [mvPolynomialInProof_94, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact aevalInProof_69 x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      rangeEqTop submoduleSpanInProof_54 g e a a'

end Arithmetic.AbelianHeights
