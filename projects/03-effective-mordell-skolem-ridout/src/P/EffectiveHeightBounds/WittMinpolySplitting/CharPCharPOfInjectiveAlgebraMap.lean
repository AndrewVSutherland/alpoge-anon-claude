module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section verschiebungInProof_3

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem xEqWittVector_4 (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem wittVectorEqCoeff_34 (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [xEqWittVector_4 t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem powerSeriesIdentity (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem evalIdentity_78 (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [powerSeriesIdentity, powerSeriesIdentity, ht]

private theorem evalIdentity_226 [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := xEqWittVector_4 t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have hlinImpl : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, hlinImpl, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := evalIdentity_78 _ hu0
  rw [hsum, wittVectorEqCoeff_34, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end verschiebungInProof_3

section verschiebungInProof_4

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem eIdentity_15 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : mvPolynomialInProof_109 T n E = E := by
  have hVarsSubsetUniv : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, sumInProof_6 T m = 0 := by
    intro m hm
    unfold sumInProof_6 Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (hVarsSubsetUniv ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (sumInProof_6 T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold mvPolynomialInProof_109
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem mvPolynomialMemSupported_5 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : mvPolynomialInProof_109 T n E ∈ supported ℤ (insert n s) := by
  have hVarsSubsetUniv : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold mvPolynomialInProof_109
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact hVarsSubsetUniv ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem prodIdentity_125 {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ sumInProof_6 T m := by
  unfold sumInProof_6 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem aevalEqSupport_5 {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (mvPolynomialInProof_109 T n E) = x n ^ (E.support.sup (sumInProof_6 T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold mvPolynomialInProof_109
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumInProof_6 T m ≤ E.support.sup (sumInProof_6 T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    prodIdentity_125 T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end verschiebungInProof_4

section PowLtPowRightAddRightCommTheory

variable {𝒞 : Cone} {d₀ d' : ℕ}

open depthInProof

private theorem cIdentity_64 {c c' : Bool} {t : depthInProof 𝒞 d₀ d'} (h : inlInr_7 c t)
    (h' : inlInr_7 c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [inlInr_7]

private theorem notSimpAll {c : Bool} {t : depthInProof 𝒞 d₀ d'} (h : inlInr_7 c t) :
    ¬ inrInl_4 t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [inlInr_7, inrInl_4]

private theorem notDen (c c' : Bool) :
    ¬ inlInr_7 c (den c' : depthInProof 𝒞 d₀ d') := by
  simp [inlInr_7, den]

private theorem monicPolynomial (c : Bool) : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem degreePolynomial (c : Bool) :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aevalEqDen (c : Bool) {E : mvPolynomialInProof_47 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | inlInr_7 c t}) (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (mvPolynomialInProof_59 E) = x (den c) ^ N * mvPolynomialWittVector_5 x E := by
  have hVarsSubsetUniv : (E.vars : Set (depthInProof 𝒞 d₀ d')) ⊆ {t | inlInr_7 c t} :=
    mem_supported.mp hE
  have hPowIdentity_9 : mvPolynomialInProof_109 inrInl_4 inrInl_3 E = E :=
    eIdentity_15 _ hE fun i hi => notSimpAll hi
  have hvalImpl : aeval (fun i => if inlInr_7 c i then x i * Ring.inverse (x (den c)) else x i) E =
      mvPolynomialWittVector_5 x E := by
    rw [mvPolynomialWittVector_5, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : inlInr_7 c i :=
      hVarsSubsetUniv ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ inlInr_7 true i := fun h => absurd (cIdentity_64 hci h) (by decide)
      simp [wittVector_21, hci, hnt]
    · simp [wittVector_21, hci]
  unfold mvPolynomialInProof_59
  rw [hPowIdentity_9]
  cases c
  · have hmem := mvPolynomialMemSupported_5 (inlInr_7 false) (n := den false) hE
    rw [eIdentity_15 (inlInr_7 true) hmem, aevalEqSupport_5 _ x hu]
    · exact ⟨_, by rw [hvalImpl]⟩
    · rintro i (rfl | hi)
      · exact notDen _ _
      · exact fun h => absurd (cIdentity_64 hi h) (by decide)
  · rw [eIdentity_15 (inlInr_7 false) hE, aevalEqSupport_5 _ x hu]
    · exact ⟨_, by rw [hvalImpl]⟩
    · exact fun i hi h => absurd (cIdentity_64 hi h) (by decide)

private theorem mvPolynomialInProof_912 (g : ℕ) (c : Bool) (k : Fin d') :
    mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 c t} := by
  set B := supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 c t}
  have hX : ∀ t : depthInProof 𝒞 d₀ d', inlInr_7 c t → (X t : mvPolynomialInProof_47 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let matrixInProof_8 : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (minpolyInl c k), hX _ (by simp [inlInr_7, minpolyInl])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (inlInr_22 c k), hX _ (by simp [inlInr_7, inlInr_22])⟩ *
      Polynomial.X ^ (k : ℕ)
  let valuationLtOne_3 : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (inlInr_36 c k), hX _ (by simp [inlInr_7, inlInr_36])⟩ *
      Polynomial.X ^ (k : ℕ)
  have hmcImpl : matrixInProof_8.map (algebraMap B (mvPolynomialInProof_47 𝒞 d₀ d')) = polynomialMvPolynomial_18 c := by
    simp [matrixInProof_8, polynomialMvPolynomial_18, Polynomial.map_sum]
  have hmc' : mc'.map (algebraMap B (mvPolynomialInProof_47 𝒞 d₀ d')) = polynomialMvPolynomial_9 c := by
    simp [mc', polynomialMvPolynomial_9, Polynomial.map_sum]
  have hpe : valuationLtOne_3.map (algebraMap B (mvPolynomialInProof_47 𝒞 d₀ d')) = polynomialMvPolynomial_15 c := by
    simp [valuationLtOne_3, polynomialMvPolynomial_15, polynomialMvPolynomial_21, Polynomial.map_sum]
  have hmonImpl : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((matrixInProof_8.comp valuationLtOne_3) %ₘ mc').map (algebraMap B (mvPolynomialInProof_47 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ hmonImpl, Polynomial.map_comp, hmcImpl, hmc', hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end PowLtPowRightAddRightCommTheory

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open depthInProof Polynomial

private theorem isUnitDen_2 {g : ℕ} {c : Bool}
    {x : Pt p (depthInProof 𝒞 d₀ d') S}
    (hAevalIdentity_7 : ∀ i, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval ρ = 0) :
    ((polynomialMvPolynomial_18 c).map (mvPolynomialWittVector_5 x)).eval (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      mvPolynomialWittVector_5 x (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := aevalEqDen c (mvPolynomialInProof_912 g c k) x hu
    have h := hAevalIdentity_7 (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have hmonImpl := monicPolynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((polynomialMvPolynomial_18 c).comp (polynomialMvPolynomial_15 c) %ₘ polynomialMvPolynomial_9 c).map (mvPolynomialWittVector_5 x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hmonImpl)
        ((degreePolynomial c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ hmonImpl, modByMonic_eq_zero_iff_dvd (hmonImpl.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem evalIdentity_5 (y y' : Pt p ι S) (F : idealMvPowerSeries K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open depthInProof in
public theorem charPCharPOfInjectiveAlgebraMap_6 : ConePrimeCondition_16 := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' hAevalIdentity_7 hu hρ hLamBound_4 h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have hValueNonneg_62 : (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ).coeff 0 =
      (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ').coeff 0 := evalIdentity_78 _ h0
  have hD : (((Polynomial.derivative (polynomialMvPolynomial_18 c)).map (mvPolynomialWittVector_5 x)).eval
      (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (polynomialMvPolynomial_18 c)).map (mvPolynomialWittVector_5 x)).eval
        (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ')).coeff 0 := evalIdentity_78 _ hValueNonneg_62
  have hy0 : ∀ v, (frameEval c x ρ v).coeff 0 = (frameEval c x ρ' v).coeff 0 :=
    fun v => evalIdentity_78 _ h0
  have hB0 : ∀ f, (((polynomialMvPolynomial_20 c f).map (mvPolynomialWittVector_5 x)).eval ρ).coeff 0 =
      (((polynomialMvPolynomial_20 c f).map (mvPolynomialWittVector_5 x)).eval ρ').coeff 0 := fun f => evalIdentity_78 _ h0
  have hRangeFilter : (∀ f, ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (frameEval c x ρ) (P f) =
      ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (frameEval c x ρ') (P f)) →
      arithmeticAbelianHeights_14 g a b a₀ c P x ρ = arithmeticAbelianHeights_14 g a b a₀ c P x ρ' := by
    intro logHeightLeFinrank
    simp only [arithmeticAbelianHeights_14, hD, hB0, logHeightLeFinrank, hy0]
  by_cases hD0 : (((Polynomial.derivative (polynomialMvPolynomial_18 c)).map (mvPolynomialWittVector_5 x)).eval
      (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine hRangeFilter fun f => evalIdentity_5 _ _ _ fun m hm v hvImpl => ?_
      have hw : Finsupp.weight (fun v : PrimePowerModules.WittCoordinatePolynomials.elimInr 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have algebraMapInProof_147 : m v ≠ 0 := Finsupp.mem_support_iff.mp hvImpl
      have hlevel : v.1.2 = 0 := by
        have := hw v hvImpl
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left algebraMapInProof_147
      rw [hlevel]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [arithmeticAbelianHeights_14, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have hMulDistinct_15 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [arithmeticAbelianHeights_14, ← hD, hD0, zero_pow hMulDistinct_15, zero_mul]
  · have hC := isUnitDen_2 hAevalIdentity_7 hu' hρ
    have hC' := isUnitDen_2 hAevalIdentity_7 hu' hLamBound_4
    have e1 := evalIdentity_226 ((polynomialMvPolynomial_18 c).map (mvPolynomialWittVector_5 x))
      (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ)
    have e2 := evalIdentity_226 ((polynomialMvPolynomial_18 c).map (mvPolynomialWittVector_5 x))
      (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← hValueNonneg_62, ← hD] at e2
    have hEvalIdentity_11 : (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ).coeff 1 =
        (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have hlowImpl : ∀ (a' : 𝒞.θ) (r : WittVector p S), frameEval c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (mvPolynomialWittVector_5 x (X (inlInr_35 c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval r) := by
      intro a' r
      simp [frameEval, frameInProof_15, polynomialMvPolynomial_25, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine hRangeFilter fun f => evalIdentity_5 _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (frameEval c x ρ (Sum.inl a')).coeff 1 = (frameEval c x ρ' (Sum.inl a')).coeff 1
        rw [hlowImpl, hlowImpl]
        conv_lhs => rw [evalIdentity_226]
        conv_rhs => rw [evalIdentity_226]
        rw [← hValueNonneg_62, hEvalIdentity_11, evalIdentity_78 (Polynomial.derivative _) hValueNonneg_62]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end Arithmetic.AbelianHeights
