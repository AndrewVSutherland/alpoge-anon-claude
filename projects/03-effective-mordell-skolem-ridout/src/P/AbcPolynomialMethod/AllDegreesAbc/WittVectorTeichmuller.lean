import P.AbcPolynomialMethod.AllDegreesAbc.RangeEqOne

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section general

theorem coeffTruncatedWittVectorGt {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : idealMvPowerSeries K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : elimInr (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem depIdentity_18 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (idealMvPowerSeries K naturalInProof_37)) (P : idealMvPowerSeries K dep) :
    ev K naturalInProof_37 z (ev K dep R P) = ev K dep (Pt.map (ev K naturalInProof_37 z).toRingHom R) P := by
  change (ev K naturalInProof_37 z).comp (aeval fun v : elimInr dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl

end general

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def wittVectorTeichmuller_7 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ArithmeticCarrier ι φ s) K) : Pt p (ArithmeticCarrier ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ inlInr_14 n k τ v) * x v

theorem coeffIdentity_272 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ArithmeticCarrier ι φ s) K) (v : ArithmeticCarrier ι φ s) (j : ℕ) :
    (wittVectorTeichmuller_7 n k τ c x v).coeff j = c⁻¹ ^ (inlInr_14 n k τ v * p ^ j) * (x v).coeff j := by
  rw [wittVectorTeichmuller_7, WittVectorDegrees.wittVectorEqCoeff, ← pow_mul]

theorem monomialIdentity_63 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ArithmeticCarrier ι φ s) K)
    (b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (r : K) :
    ev K (fun _ : ArithmeticCarrier ι φ s => n) (wittVectorTeichmuller_7 n k τ c x) (monomial b r) =
      c⁻¹ ^ depInProof_3 p n k τ b * ev K (fun _ : ArithmeticCarrier ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, coeffIdentity_272, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (inlInr_14 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ depInProof_3 p n k τ b := by
    simp only [depInProof_3, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem finsuppEqAdd_13 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (m : ℕ) :
    depInProof_3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) m) = depInProof_3 p n k τ a + m := by
  rw [depInProof_3, depInProof_3, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, inlInr_14, aevalIff_5]

theorem powIdentity_484 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : Pt p (ArithmeticCarrier ι φ s) K)
    (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) (hF : ∀ a ∈ F.support, depInProof_3 p n k τ a ≤ N) :
    ev K (fun _ : ArithmeticCarrier ι φ s => n) (wittVectorTeichmuller_7 n k τ c x) (supportMonomial p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : ArithmeticCarrier ι φ s => n) x (supportMonomial p K n k hn τ N F) := by
  simp only [supportMonomial, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [monomialIdentity_63, finsuppEqAdd_13, Nat.add_sub_cancel' (hF a ha)]

theorem convRhsAsSumGt {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : Pt p (ArithmeticCarrier ι φ s) K)
    (hx : (x aevalIff_5).coeff 0 = 1) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    ev K (fun _ : ArithmeticCarrier ι φ s => n) x (supportMonomial p K n k hn τ N F) = ev K (fun _ : ArithmeticCarrier ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [supportMonomial, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : ArithmeticCarrier ι φ s => n) x (monomial (Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x aevalIff_5).coeff 0) ^ (N - depInProof_3 p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem wittVectorGtToRingHom_2 [CharP K p] {n : ℕ} (x : Pt p (ArithmeticCarrier ι φ s) K) (hx : (x aevalIff_5).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x aevalIff_5) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x aevalIff_5).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [wittVector_26, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittVector_26, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [wittVector_26, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, wittVectorEqZero_3]

theorem wittVectorGtToRingHom [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : Pt p (ArithmeticCarrier ι φ s) K)
    (hx : (x aevalIff_5).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 (ι := ι) (φ := φ) (s := s) p K n (zilberPinkHeightsIdentity n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := wittVectorGtToRingHom_2 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((zilberPinkHeightsIdentity n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact rangeEqOne hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem powBoundInProof_502 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n))
    (h : asIdealEqP p (inlInr_3 n k τ) a ≤ E) : depInProof_3 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ArithmeticCarrier ι φ s, inlInr_3 n k τ t = (inlInr_14 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [inlInr_3, inlInr_14]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (depInProof_3 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * asIdealEqP p (inlInr_3 (m + 1) k τ) a := by
    simp only [depInProof_3, asIdealEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, natDegreeBound]
    field_simp
    ring
  have h' : (depInProof_3 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : depInProof_3 p (m + 1) k τ a ≤ p ^ m * E)


theorem hzeroZMOD : MvPolynomialPrimeCondition_12 := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep hzeroImpl
  have ht : (q : ℤ) ^ logMvPolynomial n k q J * z' aevalIff_5 ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep aevalIff_5
  have hl : ∀ l, (q : ℤ) ^ (logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : ResidueGeometry.PrimeFieldClosure p := ((z' aevalIff_5 : ℤ) : ResidueGeometry.PrimeFieldClosure p) with hCEqAdd
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' aevalIff_5 := (CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ logMvPolynomial n k q J * z' aevalIff_5 :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ logMvPolynomial n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : Pt p (ArithmeticCarrier ι φ s) (ResidueGeometry.PrimeFieldClosure p) := wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z' with hxdef
  have hx0 : (x aevalIff_5).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) (z' aevalIff_5)
    simp only [hxdef, wittVector_2, hCEqAdd]
    exact h
  set x' := wittVectorTeichmuller_7 n k τ c x with truncateInProof_7
  have hx' : (x' aevalIff_5).coeff 0 = 1 := by
    rw [truncateInProof_7, coeffIdentity_272, hx0]
    simp [inlInr_14, aevalIff_5, hc]
  have hF : ∀ a ∈ (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P).support, depInProof_3 p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => powBoundInProof_502 hn k τ E a (((Finsupp.mem_supported (ResidueGeometry.PrimeFieldClosure p) _).mp hP) ha)
  have hF0 : ev (ResidueGeometry.PrimeFieldClosure p) _ x' (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) = 0 := by
    rw [← convRhsAsSumGt hn k τ (p ^ (n - 1) * E) x' hx', truncateInProof_7, powIdentity_484 hn k τ _ c x _ hF]
    have h0 : ev (ResidueGeometry.PrimeFieldClosure p) _ x (supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * E)
        (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0 := hzeroImpl
    rw [h0, mul_zero]
  rw [show ev (ResidueGeometry.PrimeFieldClosure p) _ x' (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (Pt.map (ev (ResidueGeometry.PrimeFieldClosure p) _ x').toRingHom
        (fun l => aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl l) *
          wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l))) P from depIdentity_18 x' _ P] at hF0
  rw [coeffTruncatedWittVectorGt (w := wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtToRingHom k τ x' hx' l
  have hmodImpl : z' (Sum.inl l) ≡ z l * z' aevalIff_5 ^ zilberPinkHeightsIdentity n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' aevalIff_5 ^ zilberPinkHeightsIdentity n k τ l)
    have h2 := (ht.pow (zilberPinkHeightsIdentity n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l) * z' (Sum.inl l) * z' aevalIff_5 ^ zilberPinkHeightsIdentity n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ logMvPolynomial n k q J * z' aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) *
        WittVector.truncate n ((z' aevalIff_5 : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) ^ zilberPinkHeightsIdentity n k τ l := by
    rw [wittVectorIdentity_37 n hmodImpl]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) *
      WittVector.truncate n (x' aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ zilberPinkHeightsIdentity n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ zilberPinkHeightsIdentity n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) = _
      rw [map_pow]
    have e2 : x' aevalIff_5 = WittVector.teichmuller p c⁻¹ * ((z' aevalIff_5 : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' aevalIff_5 : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end Arithmetic.E.ConstantHAbcStatementCondition
