import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def IsLocalRingIdealCondition (Φ : ℤ → Submodule K S) (ω : (elimInr fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def ClosedImpl (Φ : ℤ → Submodule K S) (ω : (elimInr fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), IsLocalRingIdealCondition Φ ω γ a → IsLocalRingIdealCondition Φ ω γ b →
    IsLocalRingIdealCondition Φ ω γ (a + b) ∧ IsLocalRingIdealCondition Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), IsLocalRingIdealCondition Φ ω γ a → IsLocalRingIdealCondition Φ ω γ' b →
    IsLocalRingIdealCondition Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (elimInr fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}

private lemma wittVectorGtAdd_2 (γ : ℤ) : IsLocalRingIdealCondition (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma IsLocalRingIdealCondition.mono (hΦ : Monotone Φ) (ha : IsLocalRingIdealCondition Φ ω γ a) (h : γ' ≤ γ) :
    IsLocalRingIdealCondition Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma IsLocalRingIdealCondition.congr (ha : IsLocalRingIdealCondition Φ ω γ a) (h : γ = γ') : IsLocalRingIdealCondition Φ ω γ' a := h ▸ ha

private lemma IsLocalRingIdealCondition.pow (hC : ClosedImpl (p := p) Φ ω)
    (h1 : IsLocalRingIdealCondition Φ ω 0 (1 : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1))) (ha : IsLocalRingIdealCondition Φ ω γ a) :
    ∀ i : ℕ, IsLocalRingIdealCondition Φ ω ((i : ℤ) * γ) (a ^ i)
  | 0 => by
    rw [pow_zero]
    exact h1.congr (by simp)
  | i + 1 => by
    rw [pow_succ]
    exact (hC.2 _ _ _ _ (IsLocalRingIdealCondition.pow hC h1 ha i) ha).congr (by push_cast; ring)

omit [Fact p.Prime] in
private lemma aevalIdentityEqZero {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aevalIdentity p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : elimInr fun _ : κ => m + 1) := by
  simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma aevalIdentityGtAdd (honeImpl : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : IsLocalRingIdealCondition Φ ω γ (aevalIdentity p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [aevalIdentityEqZero hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : elimInr fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using honeImpl
  · exact zero_mem _

private lemma wittVectorGtAdd {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    IsLocalRingIdealCondition Φ ω γ (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma finsuppEqIndex {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : elimInr (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvImpl : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma valueNonneg_129 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

private def idealInProof_35 (p : ℕ) [Fact p.Prime] (m Γ n : ℕ) (κ S : Type) [CommRing S] :
    Ideal (idealMvPowerSeries S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, n ≤ index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)

end Weights

section Reduction
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private def polynomialIdentity (m : ℕ) (I₀ : Ideal A) :
    WittVector p A →+* TruncatedWittVector p (m + 1) (A ⧸ I₀) :=
  (WittVector.truncate (m + 1)).comp (WittVector.map (Ideal.Quotient.mk I₀))

private lemma polynomialIdentityIffCoeff (m : ℕ) (I₀ : Ideal A) {a b : WittVector p A} :
    polynomialIdentity m I₀ a = polynomialIdentity m I₀ b ↔ ∀ j < m + 1, a.coeff j - b.coeff j ∈ I₀ := by
  constructor
  · intro h j hj
    have := congrArg (fun y => y.coeff ⟨j, hj⟩) h
    simp only [polynomialIdentity, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact Ideal.Quotient.eq.1 this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    simp only [polynomialIdentity, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact Ideal.Quotient.eq.2 (h i i.2)

private lemma wittVectorEqToNat_2 {B : Type} [CommRing B] (f : WittVector p A →+* B)
    (h : WittVector p A) (e : ℤ) (n : ℕ) :
    f (wittVector_24 p h e n) =
      (1 + f h) ^ e.toNat * (∑ i ∈ Finset.range n, (-f h) ^ i) ^ (-e).toNat := by
  simp [wittVector_24, map_mul, map_pow, map_add, map_one, map_sum, map_neg]

private lemma wittVectorEqToNat (h : WittVector p A) (e : ℤ) (n : ℕ) :
    wittVector_24 p h e n * wittVector_24 p h (-e) n =
      (1 - (-h) ^ n) ^ (e.toNat + (-e).toNat) := by
  have hg : (1 + h) * ∑ i ∈ Finset.range n, (-h) ^ i = 1 - (-h) ^ n := by
    rw [← mul_neg_geom_sum, sub_neg_eq_add]
  rw [wittVector_24, wittVector_24, neg_neg, ← hg]
  generalize ∑ i ∈ Finset.range n, (-h) ^ i = g
  rw [mul_pow, pow_add, pow_add]
  ring

end Reduction

section Evaluation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]

private lemma subMembership_15 (I₀ : Ideal (idealMvPowerSeries S fun _ : κ => m + 1))
    (z z' : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)) (Q : MatrixCoeffCarrier K (m + 1) ι)
    (h : ∀ l, polynomialIdentity m I₀ (z l) = polynomialIdentity m I₀ (z' l)) : ev K _ z Q - ev K _ z' Q ∈ I₀ := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ y : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1), Ideal.Quotient.mk I₀ (ev K _ y Q) =
      aeval (fun v : elimInr (fun _ : ι => m + 1) =>
        Ideal.Quotient.mkₐ K I₀ ((y v.1.1).coeff v.1.2)) Q := by
    intro y
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact MvPolynomial.comp_aeval_apply (R := K)
      (f := fun v : elimInr (fun _ : ι => m + 1) => (y v.1.1).coeff v.1.2) (Ideal.Quotient.mkₐ K I₀) Q
  rw [key, key]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 ((polynomialIdentityIffCoeff m I₀).1 (h v.1.1) v.1.2 v.2)

private lemma subfieldIdentity (φ : (idealMvPowerSeries S fun _ : κ => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : κ => m + 1)
    (z : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)) (Q : MatrixCoeffCarrier K (m + 1) ι) :
    φ (ev K _ z Q) = ev K _ (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  change (φ.restrictScalars K) (aeval (fun v : elimInr (fun _ : ι => m + 1) =>
      (z v.1.1).coeff v.1.2) Q) = aeval (fun v : elimInr (fun _ : ι => m + 1) =>
      (WittVector.map φ.toRingHom (z v.1.1)).coeff v.1.2) Q
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [WittVector.map_coeff]
  rfl

end Evaluation

theorem aevalIdentityWittVector_2 : ArithmeticFixedDegreeCondition_47 := by
  intro hSub p _ m Γ δ n K S ι _ _ _ _ _ _ Q e x u₁ I hΓ hI
  classical
  have hn : 1 ≤ n := by omega
  let Y := aevalIdentity p (fun _ : Option ι => m + 1) S
  let h : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1) :=
    (δ : WittVector p _) * WittVector.map C u₁ * Y none
  let η := aevalIdentityWittVector p m u₁ e δ n
  let φ : (idealMvPowerSeries S fun _ : Option ι => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : Option ι => m + 1 :=
    aeval fun v => (η v.1.1).coeff v.1.2
  let A' : Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * (1 + Y (some l) + (e l : WittVector p _) * h)
  have hA : ∀ l, WittVector.map C (x l) + ∑ o, WittVector.map C (matrixWittVector_4 p x u₁ e δ l o) *
      aevalIdentity p (fun _ : Option ι => m + 1) S o = A' l := by
    intro l
    rw [Fintype.sum_option]
    have hs : ∀ l' : ι, WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Option ι => m + 1)
        (matrixWittVector_4 p x u₁ e δ l (some l')) * Y (some l') =
        if l = l' then WittVector.map C (x l) * Y (some l) else 0 := by
      intro l'
      by_cases hl : l = l'
      · subst hl
        simp [matrixWittVector_4]
      · simp [matrixWittVector_4, hl]
    simp only [Y] at hs
    rw [Finset.sum_congr rfl fun l' _ => hs l', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [A', h, Y, matrixWittVector_4, Option.elim, map_mul, map_natCast, map_intCast]
    ring
  have halImpl : filterInProof_3 p m x (matrixWittVector_4 p x u₁ e δ) Q = ev K _ A' Q :=
    congrArg (fun z : Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1) => ev K _ z Q) (funext hA)
  have h1 : ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ n).support,
      (arithmeticFixedDegree_2 p m Q x u₁ e δ n).coeff J *
        (ev K _ (aevalIdentityWittVector p m u₁ e δ n) (monomial J 1)).coeff I =
      (φ (arithmeticFixedDegree_2 p m Q x u₁ e δ n)).coeff I := by
    conv_rhs => rw [(arithmeticFixedDegree_2 p m Q x u₁ e δ n).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [φ, η, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
  have h2 : φ (arithmeticFixedDegree_2 p m Q x u₁ e δ n) = ev K _ (fun l =>
      WittVector.map φ.toRingHom (wittVectorWittVector p m x u₁ e δ n l)) Q := subfieldIdentity φ _ Q
  rw [h1, halImpl, h2]
  let idealInProof_75 := idealInProof_35 p m Γ n (Option ι) S
  let ψ := polynomialIdentity (p := p) m idealInProof_75
  let ψ' := ψ.comp (WittVector.map φ.toRingHom)
  have hWittVectorIdentity_10 : ∀ s : WittVector p S, WittVector.map φ.toRingHom (WittVector.map C s) =
      WittVector.map C s := by
    intro s
    ext j
    simp [WittVector.map_coeff, φ]
  have hWittVector_16 : ∀ o, ψ' (Y o) = ψ (η o) := by
    intro o
    refine (polynomialIdentityIffCoeff m idealInProof_75).2 fun j hj => ?_
    rw [WittVector.map_coeff, aevalIdentityEqZero hj]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [aeval_X]
    rw [sub_self]
    exact zero_mem _
  have hh : ψ' h = ψ h := by
    have e1 : ψ' h = ψ (δ : WittVector p _) * ψ (WittVector.map C u₁) * ψ' (Y none) := by
      simp only [ψ', h, RingHom.comp_apply, map_mul, map_natCast, hWittVectorIdentity_10]
    rw [e1, hWittVector_16]
    simp only [h, map_mul]
    rfl
  let M' : Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * wittVector_24 p h (e l) n * (1 + η (some l))
  have hP : ∀ l, ψ' (wittVectorWittVector p m x u₁ e δ n l) = ψ (M' l) := by
    intro l
    have hx : ψ' (WittVector.map C (x l)) = ψ (WittVector.map C (x l)) := by
      simp only [ψ', RingHom.comp_apply, hWittVectorIdentity_10]
    change ψ' (WittVector.map C (x l) * wittVector_24 p h (e l) n * (1 + Y (some l))) = _
    rw [map_mul, map_mul, map_add, map_one, hx, wittVectorEqToNat_2, hh, hWittVector_16]
    simp only [M', h, map_mul, map_add, map_one, wittVectorEqToNat_2, map_natCast]
  have hη : ∀ l, 1 + η (some l) =
      (1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p h (-e l) n := by
    intro l
    change 1 + ((1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p h (-e l) n - 1) = _
    ring
  let c : ι → WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1) := fun l =>
    (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * (-(-1) ^ n)
  have hM : ∀ l, M' l = A' l + A' l * (h ^ n * c l) := by
    intro l
    have hprodImpl := wittVectorEqToNat h (e l) n
    have hgeom := geom_sum_mul (1 - (-h) ^ n) ((e l).toNat + (-e l).toNat)
    have hneg : (-h) ^ n = (-1) ^ n * h ^ n := neg_pow h n
    simp only [M', A', c]
    rw [hη]
    have hB : ∃ B, B = WittVector.map C (x l) * (1 + Y (some l) +
        ((e l : ℤ) : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * h) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    rw [← hB]
    have hB' : WittVector.map C (x l) * wittVector_24 p h (e l) n * ((1 + Y (some l) +
        ((e l : ℤ) : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * h) *
          wittVector_24 p h (-e l) n) =
              B * (wittVector_24 p h (e l) n * wittVector_24 p h (-e l) n) := by
      rw [hB]; ring
    rw [hB']
    linear_combination B * hprodImpl - B * hgeom -
      B * (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * hneg
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have hCardEqBy_28 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have hAddEqBy_23 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  let ω : (elimInr fun _ : Option ι => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  obtain ⟨hWittVector_21, hWittVector_25, -⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ hCardEqBy_28 hAddEqBy_23
  have hC₁ : ClosedImpl (p := p) Φ₁ ω := ⟨hWittVector_21, hWittVector_25⟩
  have hconst : ∀ s : WittVector p S, IsLocalRingIdealCondition Φ₁ ω 0 (WittVector.map C s) := fun s =>
    wittVectorGtAdd fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have honeImpl : IsLocalRingIdealCondition Φ₁ ω 0 (1 : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) := by
    have := hconst 1
    rwa [map_one] at this
  let intermediateFieldFrame : Subring (WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) :=
    { carrier := {a | IsLocalRingIdealCondition Φ₁ ω 0 a}
      zero_mem' := wittVectorGtAdd_2 0
      one_mem' := honeImpl
      add_mem' := fun ha hb => (hC₁.1 0 _ _ ha hb).1
      neg_mem' := fun ha => (hC₁.1 0 _ _ ha ha).2
      mul_mem' := fun ha hb => (hC₁.2 0 0 _ _ ha hb).congr (add_zero 0) }
  have hValueNonneg_44 : (0 : ℤ) ≤ Γ := Int.natCast_nonneg Γ
  have hWittVector_12 : ∀ o, IsLocalRingIdealCondition Φ₁ ω Γ (Y o) := fun o => aevalIdentityGtAdd hCardEqBy_28 (fun _ => rfl) o
  have hY0Impl : ∀ o, Y o ∈ intermediateFieldFrame := fun o => (hWittVector_12 o).mono hΦ₁ hValueNonneg_44
  have hValueNonneg : (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) ∈ intermediateFieldFrame := by
    have := hconst (δ : WittVector p S)
    rwa [map_natCast] at this
  have hWittVector_15 : IsLocalRingIdealCondition Φ₁ ω Γ h :=
    (hC₁.2 _ _ _ _ (hC₁.2 _ _ _ _ hValueNonneg (hconst u₁)) (hWittVector_12 none)).congr (by ring)
  have listHeightLog : h ∈ intermediateFieldFrame := hWittVector_15.mono hΦ₁ hValueNonneg_44
  have hA0Impl : ∀ l, A' l ∈ intermediateFieldFrame := by
    intro l
    have he : ((e l : ℤ) : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) ∈ intermediateFieldFrame := by
      have := hconst ((e l : ℤ) : WittVector p S)
      rwa [map_intCast] at this
    exact intermediateFieldFrame.mul_mem (hconst _) (intermediateFieldFrame.add_mem (intermediateFieldFrame.add_mem intermediateFieldFrame.one_mem (hY0Impl _)) (intermediateFieldFrame.mul_mem he listHeightLog))
  have hc0 : ∀ l, c l ∈ intermediateFieldFrame := fun l =>
    intermediateFieldFrame.mul_mem (intermediateFieldFrame.sum_mem fun i _ => intermediateFieldFrame.pow_mem (intermediateFieldFrame.sub_mem intermediateFieldFrame.one_mem
      (intermediateFieldFrame.pow_mem (intermediateFieldFrame.neg_mem listHeightLog) n)) i) (intermediateFieldFrame.neg_mem (intermediateFieldFrame.pow_mem (intermediateFieldFrame.neg_mem intermediateFieldFrame.one_mem) n))
  have hE : ∀ l, ∀ j < m + 1, (A' l * (h ^ n * c l)).coeff j ∈ idealInProof_75 := by
    intro l j hj a ha
    have hg : IsLocalRingIdealCondition Φ₁ ω (0 + ((n : ℤ) * Γ + 0)) (A' l * (h ^ n * c l)) :=
      hC₁.2 _ _ _ _ (hA0Impl l) (hC₁.2 _ _ _ _ (IsLocalRingIdealCondition.pow hC₁ honeImpl hWittVector_15 n) (hc0 l))
    have hmem := hg j (by omega) a
    obtain ⟨hnn, -⟩ := valueNonneg_129 hmem (Finsupp.mem_support_iff.1 ha)
    have hidx := finsuppEqIndex (p := p) (κ := Option ι) (by omega : 2 * m ≤ Γ) a
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hjm : (j : ℤ) ≤ m := by omega
    have hAddEqBy_82 : (n : ℤ) * (2 * m + 2) ≤ n * Γ := by
      have := Nat.mul_le_mul_left n hΓ
      exact_mod_cast this
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hmn : (m : ℤ) ≤ m * n := by nlinarith
    have hX : (n : ℤ) ≤ n * Γ - 2 * j := by linarith
    have hUnderIdentity : (n : ℤ) * Γ - 2 * j ≤ (p : ℤ) ^ j * (n * Γ - 2 * j) := by
      nlinarith [mul_le_mul_of_nonneg_right hpj (by linarith : (0 : ℤ) ≤ n * Γ - 2 * j)]
    have hfin : (n : ℤ) ≤ index p m Γ a := by
      rw [hidx]
      have : Finsupp.weight ω a - (p : ℤ) ^ j * (0 + ((n : ℤ) * Γ + 0) - 2 * j) ≥ 0 := hnn
      simp only [zero_add, add_zero] at this
      linarith
    exact_mod_cast hfin
  have hred : ∀ l, ψ (A' l) = ψ' (wittVectorWittVector p m x u₁ e δ n l) := by
    intro l
    have h0 : ψ (A' l * (h ^ n * c l)) = ψ 0 :=
      (polynomialIdentityIffCoeff m idealInProof_75).2 fun j hj => by simpa [WittVector.zero_coeff] using hE l j hj
    rw [hP, hM, map_add, h0, map_zero, add_zero]
  have hd := subMembership_15 idealInProof_75 A' (fun l => WittVector.map φ.toRingHom
    (wittVectorWittVector p m x u₁ e δ n l)) Q hred
  by_contra hNeInProof
  have hs : I ∈ (ev K _ A' Q - ev K _ (fun l => WittVector.map φ.toRingHom
      (wittVectorWittVector p m x u₁ e δ n l)) Q).support := by
    rw [MvPolynomial.mem_support_iff, coeff_sub]
    exact sub_ne_zero.2 hNeInProof
  have := hd I hs
  omega

end Arithmetic.FixedDegree
