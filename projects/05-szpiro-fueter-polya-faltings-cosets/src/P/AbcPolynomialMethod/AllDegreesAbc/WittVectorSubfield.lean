import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem mvPolynomialIdentity_7 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem powIdentity_307 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem rangeIdentity_84 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeffEqZero_17 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem inrInl_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) := rfl

theorem inrInl_23 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n aevalIff_5 = 1 + wittVector_26 p K n := rfl

theorem inrInl_25 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    inrInl_8 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aevalEqSupportSup_2 {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : ArithmeticCarrier ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt aevalIff_5 ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (supportSup w U) * aeval pt (hom (s := s) w (supportSup w U) U) := by
  classical
  have h1 : pt aevalIff_5 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt aevalIff_5), hb]
  have hu : IsUnit (pt aevalIff_5) := ⟨⟨pt aevalIff_5, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ supportSup w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt aevalIff_5 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt aevalIff_5 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (supportSup w U) * pt aevalIff_5 ^ (supportSup w U - Finsupp.weight w a) * pt aevalIff_5 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (supportSup w U) * pt aevalIff_5 ^ (supportSup w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem aevalXIfPos (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    pNeTotalDegree (ι := ι) (φ := φ) (s := s) K n hn (X (tendstoAtTop n hn)) = 1 := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem aevalXIfNegEq (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : elimInr (fun _ : ArithmeticCarrier ι φ s => n))
    (hvImpl : v ≠ tendstoAtTop n hn) : pNeTotalDegree K n hn (X v) = X v := by
  rw [pNeTotalDegree]
  refine (aeval_X _ _).trans ?_
  exact if_neg hvImpl

theorem wittVector_58 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittVector_26]

theorem wittVectorTruncate_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (kkImpl : ℕ) :
    WittVector.truncate n (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n kkImpl) *
      WittVector.truncate n (1 + wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n) ^ kkImpl = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) (m + 1)) with hXIdentity_2
  have hN : N ^ (m + 1) = 0 := by
    rw [hXIdentity_2, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeffEqZero_17 _ (wittVector_58 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ kkImpl, WittVector.truncate (m + 1) (wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) kkImpl) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((kkImpl + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro kkImpl
    simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow, hXIdentity_2]
  rw [map_add, map_one, ← hXIdentity_2]
  induction kkImpl with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ kkImpl ih =>
    rw [hB] at ih ⊢
    have step := rangeIdentity_84 N m hN (fun i => (-1 : ℤ) ^ i * ((kkImpl + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((kkImpl + i - 1).choose i : ℤ)) (by simp) (fun i => powIdentity_307 kkImpl i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ kkImpl), ← mul_assoc, step, ih]

end

theorem wittVectorSubfield_8 : MvPolynomialPrimeCondition_6 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have htrImpl : ∀ x y : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply htrImpl
    have hfunImpl : ∀ l : ι, WittVector.truncate n (WittVector.map (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
        (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l)) =
        WittVector.truncate n (inrInl_8 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl l)) *
          WittVector.truncate n (wittVector_5 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l)) := by
      intro l
      rw [← map_mul, inrInl_22]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [aevalIdentity, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalIdentityInl_3, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
          (subfieldInProof_49 p n ρ i))
        = aeval (fun l => WittVector.truncate n (inrInl_8 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl l)) *
            WittVector.truncate n (wittVector_5 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l))) (ρ i) := by
          rw [show subfieldInProof_49 p n ρ i = aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i) from rfl,
            mvPolynomialIdentity_7, mvPolynomialIdentity_7]
          simp only [Function.comp_def, hfunImpl]
      _ = WittVector.truncate n (wittVector_5 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ inrInl_8 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n)
              (hom (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i)) :=
          aevalEqSupportSup_2 (zilberPinkHeightsIdentity n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n)
            (fun kkImpl => WittVector.truncate n (wittVector_5 p (ResidueGeometry.PrimeFieldClosure p) n kkImpl))
            (fun kkImpl => by
              simp only [Function.comp_apply, inrInl_23]
              exact wittVectorTruncate_2 p n hn kkImpl)
      _ = _ := by rw [map_mul, mvPolynomialIdentity_7]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι φ s => n))).coeff m = 0 ∨
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (wittVector_58 p _ n)
      · exact Or.inl (h1 m h)
    have hmapImpl : ∀ l : ArithmeticCarrier ι φ s, WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn).toRingHom
        (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) l) = inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [inrInl_22]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalIdentity, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : elimInr (fun _ : ArithmeticCarrier ι φ s => n) => v.1.1) h
            simp [aevalIff_5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + wittVector_26 p (ResidueGeometry.PrimeFieldClosure p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalIdentity, wittVector_26, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact aevalXIfPos _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact aevalXIfNegEq _ n hn _ (fun h => by
              have := congrArg (fun v : elimInr (fun _ : ArithmeticCarrier ι φ s => n) => v.1.2) h
              simp [tendstoAtTop] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [inrInl_25]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalIdentity, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : elimInr (fun _ : ArithmeticCarrier ι φ s => n) => v.1.1) h
            simp [aevalIff_5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
    have hr : subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inl i) = aeval (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p))
        (hom (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i)) := rfl
    have hc : pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn ((aeval (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p))
        (hom (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn).toRingHom (aeval (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p))
          (hom (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, mvPolynomialIdentity_7]
    simp only [Function.comp_def, hmapImpl]

end Arithmetic.E.ConstantHAbcStatementCondition
