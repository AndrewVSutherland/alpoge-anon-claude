import P.AbcPolynomialMethod.WittTaylorShifts.Shift

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section HermiteCondition
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma HermiteCondition.mul {a b : ℕ} {P P' : idealMvPowerSeries S fun _ : κ => m + 1} (hP : HermiteCondition p m a P)
    (hP' : HermiteCondition p m b P') : HermiteCondition p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma HermiteCondition.pow {a : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1} (hP : HermiteCondition p m a P) (n : ℕ) :
    HermiteCondition p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end HermiteCondition

namespace PrimeCharPCondition_12

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def finsuppWeight_2 (p : ℕ) (m : ℕ) {κ : Type} (a : ProjectiveVarietiesCondition fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : elimInr fun _ : κ => m + 1 => depInProof_2 p m v.1.2) a

def idealInProof_9 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (idealMvPowerSeries S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < finsuppWeight_2 p m a})

lemma valuePos_35 (v : elimInr fun _ : κ => m + 1) : 0 < depInProof_2 p m v.1.2 := by
  have hvImpl := v.2
  unfold depInProof_2
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at hvImpl; omega)

lemma finsuppWeightPos {a : ProjectiveVarietiesCondition fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < finsuppWeight_2 p m a := by
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.mp ha
  unfold finsuppWeight_2
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • depInProof_2 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hvImpl))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hvImpl) (valuePos_35 v)

omit [Fact p.Prime] in
lemma idealIffSupport_2 {w : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1} :
    P ∈ idealInProof_9 p m κ S w ↔ ∀ a ∈ P.support, w < finsuppWeight_2 p m a := by
  unfold idealInProof_9
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold finsuppWeight_2
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeffEqZero_19 {w : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1}
    (hP : P ∈ idealInProof_9 p m κ S w) {I : ProjectiveVarietiesCondition fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (idealIffSupport_2.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma mvPolynomialMemSupportIff {P : idealMvPowerSeries S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    HermiteCondition p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact finsuppWeightPos this

lemma powMemIdeal_2 {P : idealMvPowerSeries S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ idealInProof_9 p m κ S w := by
  rw [idealIffSupport_2]
  intro a ha
  have := (mvPolynomialMemSupportIff (p := p) (m := m) hP).pow (w + 1) a ha
  unfold finsuppWeight_2
  omega

lemma coeffEqConstantCoeff_6 {w : ℕ} {F : idealMvPowerSeries S fun _ : κ => m + 1} (hF : HermiteCondition p m w F)
    (c : idealMvPowerSeries S fun _ : κ => m + 1) {I : ProjectiveVarietiesCondition fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab hNeInProof
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact hNeInProof (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := finsuppWeightPos (p := p) (m := m) hα
      have h3 : finsuppWeight_2 p m I = finsuppWeight_2 p m α + finsuppWeight_2 p m β := by
        rw [← hab]; unfold finsuppWeight_2; rw [map_add]
      unfold finsuppWeight_2 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma isUnitIdeal {w : ℕ} {b : idealMvPowerSeries Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (idealInProof_9 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealInProof_9 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealInProof_9 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact powMemIdeal_2 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma constantCoeffIdentity_4 {w : ℕ} {F G a b : idealMvPowerSeries Ω fun _ : κ => m + 1} (hF : HermiteCondition p m w F)
    (h : Ideal.Quotient.mk (idealInProof_9 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (idealInProof_9 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : ProjectiveVarietiesCondition fun _ : κ => m + 1} (hI : finsuppWeight_2 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (idealInProof_9 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, hvImpl⟩ := (isUnitIdeal (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, hvImpl]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeffEqZero_19 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeffEqZero_19 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [finsuppWeight_2])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeffEqConstantCoeff_6 hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma wittVectorIff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    SharpInequalityReduction.CoeffCondition_7 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma evalIdentity_5 {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : Pt p ι S} (h : ∀ l, SharpInequalityReduction.CoeffCondition_7 (m + 1) (x l) (x' l)) (Q : idealMvPowerSeries K
        fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma aevalIdentity_11 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def wittVector_9 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (idealMvPowerSeries S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * aevalIdentity p (fun _ : μ => m + 1) S k

def elimInrSuccPos (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    idealMvPowerSeries S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := elimInr fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma constantCoeffEqZero_2 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (elimInrSuccPos m c) = 0 := by
  unfold elimInrSuccPos
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def mvPolynomialInProof_174 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    idealMvPowerSeries S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i

lemma mvPolynomialIdentity_149 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (elimInrSuccPos m c) = elimInrSuccPos m (f ∘ c) := by
  simp only [elimInrSuccPos, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma mvPolynomialIdentity_146 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (mvPolynomialInProof_174 m w t c) = mvPolynomialInProof_174 m w (f t) (f ∘ c) := by
  unfold mvPolynomialInProof_174
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, mvPolynomialIdentity_149]

variable (p) in
def elimWittVector (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    Pt p (Option ι ⊕ ι) (idealMvPowerSeries S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (wittVector_9 m u (y none))
      fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (mvPolynomialInProof_174 m w (t l) (y (some l)))

lemma wittVectorEqAevalIdentity_2 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (aevalIdentity p dep S k) = aevalIdentity p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma wittVectorIdentity_77 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (wittVector_9 m a c) = wittVector_9 m (WittVector.map f a) (f ∘ c) := by
  unfold wittVector_9
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, wittVectorEqAevalIdentity_2, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma mvPolynomialEqWittVector (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    Pt.map (MvPolynomial.map f) (elimWittVector p m w u u' t y) =
      elimWittVector p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [Pt.map, elimWittVector, wittVectorIdentity_77]; rfl
  · simp [Pt.map, elimWittVector, wittVectorIdentity_77, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, mvPolynomialIdentity_146]
    rfl

lemma wittVector_73 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : SharpInequalityReduction.CoeffCondition_7 (m + 1) a a') (c : μ → S) : SharpInequalityReduction.CoeffCondition_7 (m + 1) (wittVector_9 m a c)
        (wittVector_9 m a' c) := by
  have hC : SharpInequalityReduction.CoeffCondition_7 (m + 1) (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [wittVectorIff] at hC ⊢
  unfold wittVector_9
  rw [map_add, map_add, hC]

lemma evalIdentityWittVectorEq {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : SharpInequalityReduction.CoeffCondition_7 (m + 1) u v)
    (hu' : ∀ l, SharpInequalityReduction.CoeffCondition_7 (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0)
        (t : ι → S)
    (y : Option ι → μ → S) (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (elimWittVector p m w u u' t y) R = ev K _ (elimWittVector p m w v v' t y) R := by
  apply evalIdentity_5
  rintro ((_ | l) | l)
  · exact wittVector_73 m hu _
  · simp only [elimWittVector, Sum.elim_inl, Option.elim, h0]
    exact wittVector_73 m (hu' l) _
  · exact fun _ _ => rfl

lemma wittVectorEqCoeff_5 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (wittVector_9 m a c).coeff 0 = C (a.coeff 0) + elimInrSuccPos m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : wittVector_9 m a c = wittVector_9 m a c)
  simp only [wittVector_9, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, aevalIdentity, elimInrSuccPos]

end Witt

end PrimeCharPCondition_12

end ExplicitBounds.NumberFieldAbc.GrowthSteps
