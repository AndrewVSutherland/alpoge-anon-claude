module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem finsuppEqAdd_7 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic.Roth.wt]

private theorem isWeightedHomogeneous_9 {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (castRingHomInProof p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [castRingHomInProof, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem pderivGtSingle {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem isWeightedHomogeneous_29 {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {n : ℕ} (c : intermediateFieldAlgebraicClosure p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem mvPolynomialEqArithmetic {a b δ : ℕ} {f : intermediateFieldFrame p} (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ) :
    C (a : intermediateFieldAlgebraicClosure p) * (X 0 * pderiv 0 f) + C (b : intermediateFieldAlgebraicClosure p) * (X 1 * pderiv 1 f) = C (δ : intermediateFieldAlgebraicClosure p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem zModNeZero_8 {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : intermediateFieldAlgebraicClosure p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem fDivisibility_2 {c : intermediateFieldAlgebraicClosure p} (hc : c ≠ 0) {π f : intermediateFieldFrame p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem primeInProof_18 : Prime (X 0 : intermediateFieldFrame p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (intermediateFieldAlgebraicClosure p))
  rw [← finSuccEquiv_X_zero (R := intermediateFieldAlgebraicClosure p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (intermediateFieldAlgebraicClosure p) 1).toMulEquiv).mp h

private theorem isRelPrimeInProof_4 {x y : intermediateFieldFrame p}
    (h : ∀ π : intermediateFieldFrame p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases hd0Impl : d = 0
  · subst hd0Impl
    exact h _ primeInProof_18 (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, hPderivIdentity_3⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0Impl
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (hPderivIdentity_3.trans hdx) (hPderivIdentity_3.trans hdy)

private theorem pderivEqZero_21 {q : intermediateFieldFrame p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra hd0Impl
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    exact hd0Impl (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hd0Impl hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hd0Impl
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' hHmIdentity
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp hHmIdentity
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) hq0Impl hr0
  rw [← hr] at h1
  omega

private theorem notUnitMulDvdMulLeft {f π : intermediateFieldFrame p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (hallImpl : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have hValueNeZero := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply pderivEqZero_21 i
    have hi := hallImpl i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have hexpImpl : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have hdegImpl : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq hValueNeZero hg0
    have hDegreeOfIdentity_2 : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : intermediateFieldAlgebraicClosure p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (hexpImpl m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => hValueNeZero (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem fDivisibility_3 {ℓ f π : intermediateFieldFrame p} (hℓ : ℓ ≠ 0)
    (hdegImpl : ℓ.totalDegree ≤ 1) (hπ : Prime π) (hDvd_5 : π ∣ ℓ) (hFDivisibility_2 : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := hDvd_5
  obtain ⟨g, hg⟩ := hFDivisibility_2
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have coeffInProof_54 := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at coeffInProof_54
  have hPderivIdentity_3 : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]

private theorem gNeNatDegree_2 {f : intermediateFieldFrame p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) δ)
    (rEqZero : f ≠ 0) : ∃ g : Polynomial (intermediateFieldAlgebraicClosure p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 rEqZero
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm hNeInProof
      rw [if_neg, mul_zero]
      intro h1
      apply hNeInProof
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [finsuppEqAdd_7] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [finsuppEqAdd_7] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem posLtOfLtOfLe (dvdMulOfDvdRight : MvPolynomialDataCondition_2) : PrimeMvPolynomialCondition_19 := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hbig := hD.factorialBound
  have hiso : (castRingHomInProof p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := isWeightedHomogeneous_9 hD.iso
  have hsq : Squarefree (castRingHomInProof p Φ) := hG.1
  have hF0 : castRingHomInProof p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (castRingHomInProof p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [finsuppEqAdd_7] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : intermediateFieldAlgebraicClosure p) ≠ 0 := zModNeZero_8 (by omega) (by omega)
  have hE := mvPolynomialEqArithmetic (p := p) hiso
  have hM : ∀ π : intermediateFieldFrame p, Prime π → π ∣ pderiv 0 (castRingHomInProof p Φ) → π ∣ pderiv 1 (castRingHomInProof p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ castRingHomInProof p Φ := fDivisibility_2 hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact notUnitMulDvdMulLeft hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have ha1Impl : a = 1 := by
      have h := hD.isRelPrimeBind
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst ha1Impl
    subst hab
    have hE1 := hE
    simp only [Nat.cast_one, map_one, one_mul] at hE1
    have hw : ∀ l m : ZMod p, (ContainsSpecialLinearCardCondition_3 p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (castRingHomInProof p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) (δ - 1) :=
        pderivGtSingle hiso 0
      have h1 : (pderiv 1 (castRingHomInProof p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) (δ - 1) :=
        pderivGtSingle hiso 1
      unfold ContainsSpecialLinearCardCondition_3
      exact (isWeightedHomogeneous_29 _ h0).add (isWeightedHomogeneous_29 _ h1)
    have hgood : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t] (castRingHomInProof p Φ) ≠ 0 →
        ∀ π : intermediateFieldFrame p, Prime π → π ∣ ContainsSpecialLinearCardCondition_3 p 1 t Φ → π ∣ castRingHomInProof p Φ → False := by
      intro t logHeightLeFinrank π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t = s := ⟨_, rfl⟩
      rw [hs] at logHeightLeFinrank
      have hg' : ContainsSpecialLinearCardCondition_3 p 1 t Φ = pderiv 0 (castRingHomInProof p Φ) + C s * pderiv 1 (castRingHomInProof p Φ) := by
        simp only [ContainsSpecialLinearCardCondition_3, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (castRingHomInProof p Φ) =
          X 0 * (pderiv 0 (castRingHomInProof p Φ) + C s * pderiv 1 (castRingHomInProof p Φ)) - C (δ : intermediateFieldAlgebraicClosure p) * castRingHomInProof p Φ := by
        linear_combination (-1 : intermediateFieldFrame p) * hE1
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (castRingHomInProof p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have hValueNonneg_25 : (C s * X 0 - X 1 : intermediateFieldFrame p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have hHasDerivAtIdentity : (C s * X 0 - X 1 : intermediateFieldFrame p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := fDivisibility_3 hValueNonneg_25 hHasDerivAtIdentity hπ hl hF
        apply logHeightLeFinrank
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (castRingHomInProof p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, hNatDegreeMapOfLeadingCoeffNeZero, hElimIdentity_17⟩ := gNeNatDegree_2 hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : intermediateFieldFrame p, Prime π → π ∣ ContainsSpecialLinearCardCondition_3 p 1 t Φ → π ∣ castRingHomInProof p Φ → False
    have hUnivGtGood : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t] (castRingHomInProof p Φ) = 0 := by
          by_contra h
          exact ht' (hgood t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [hElimIdentity_17]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := hNatDegreeMapOfLeadingCoeffNeZero
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, hNeInProof⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, isRelPrimeInProof_4 (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, isRelPrimeInProof_4 (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      isRelPrimeInProof_4 fun π hπ h₁ h₂ => ?_⟩
    have mDifferentiableAt : ∀ t : ZMod p, ContainsSpecialLinearCardCondition_3 p 1 t Φ =
        pderiv 0 (castRingHomInProof p Φ) + C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t) * pderiv 1 (castRingHomInProof p Φ) := by
      intro t
      simp only [ContainsSpecialLinearCardCondition_3, map_one, one_mul]
    rw [mDifferentiableAt] at h₁ h₂
    have hd : algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t₁ - algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => hNeInProof ((algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective h)
    have h1 : π ∣ pderiv 1 (castRingHomInProof p Φ) := fDivisibility_2 hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (castRingHomInProof p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨hClosedBallMembership, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : intermediateFieldAlgebraicClosure p) ≠ 0 := zModNeZero_8 ha (by omega)
    have hValueEqZero_18 : (b : intermediateFieldAlgebraicClosure p) ≠ 0 := zModNeZero_8 hb (by omega)
    have hrel0 : IsRelPrime (pderiv 0 (castRingHomInProof p Φ)) (castRingHomInProof p Φ) := by
      refine isRelPrimeInProof_4 fun π hπ h0 hF => ?_
      have e : C (b : intermediateFieldAlgebraicClosure p) * (X 1 * pderiv 1 (castRingHomInProof p Φ)) =
          C (δ : intermediateFieldAlgebraicClosure p) * castRingHomInProof p Φ - C (a : intermediateFieldAlgebraicClosure p) * (X 0 * pderiv 0 (castRingHomInProof p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (castRingHomInProof p Φ) := fDivisibility_2 hValueEqZero_18 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (fDivisibility_3 (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have hRelEqRelBound : IsRelPrime (pderiv 1 (castRingHomInProof p Φ)) (castRingHomInProof p Φ) := by
      refine isRelPrimeInProof_4 fun π hπ h1 hF => ?_
      have e : C (a : intermediateFieldAlgebraicClosure p) * (X 0 * pderiv 0 (castRingHomInProof p Φ)) =
          C (δ : intermediateFieldAlgebraicClosure p) * castRingHomInProof p Φ - C (b : intermediateFieldAlgebraicClosure p) * (X 1 * pderiv 1 (castRingHomInProof p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (castRingHomInProof p Φ) := fDivisibility_2 haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hClosedBallMembership (fDivisibility_3 (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have hPderivIdentity_7 : ContainsSpecialLinearCardCondition_3 p 1 0 Φ = pderiv 0 (castRingHomInProof p Φ) := by
      simp only [ContainsSpecialLinearCardCondition_3, map_one, map_zero, one_mul, zero_mul, add_zero]
    have hPderivIdentity_10 : ContainsSpecialLinearCardCondition_3 p 0 1 Φ = pderiv 1 (castRingHomInProof p Φ) := by
      simp only [ContainsSpecialLinearCardCondition_3, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [hPderivIdentity_7]; exact hrel0
    · rw [hPderivIdentity_7]; exact pderivGtSingle hiso 0
    · rw [hPderivIdentity_10]; exact hRelEqRelBound
    · rw [hPderivIdentity_10]; exact pderivGtSingle hiso 1
    · rw [hPderivIdentity_7, hPderivIdentity_10]
      exact isRelPrimeInProof_4 hM

end Arithmetic.Roth.WittDerivationOperator
