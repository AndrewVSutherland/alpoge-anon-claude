import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

namespace ConstantCoeffApplyTeichmullerTheory

section NumberFieldFiniteDimensional_2
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]

def idealInProof_21 (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (idealMvPowerSeries S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})

lemma idealIffSupport_3 {B : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1} :
    P ∈ idealInProof_21 p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold idealInProof_21
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

lemma coeffEqZero_8 {B : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1}
    (hP : P ∈ idealInProof_21 p m Γ κ S B) {I : ProjectiveVarietiesCondition fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (idealIffSupport_3.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)

lemma indexIdentity (a b : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]

lemma indexPos [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : ProjectiveVarietiesCondition fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hvImpl))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using hvImpl
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)

def SupportIndexCondition (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : idealMvPowerSeries S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a

lemma SupportIndexCondition.mul {a b : ℕ} {P P' : idealMvPowerSeries S fun _ : κ => m + 1}
    (hP : SupportIndexCondition p m Γ a P) (hP' : SupportIndexCondition p m Γ b P') :
        SupportIndexCondition p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [indexIdentity]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma SupportIndexCondition.pow {a : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1} (hP : SupportIndexCondition p m Γ a P)
    (n : ℕ) : SupportIndexCondition p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

lemma memSupportIffConstantCoeffEq_2 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : idealMvPowerSeries S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : SupportIndexCondition p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact indexPos hΓ this

lemma powMemIdeal_3 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : idealMvPowerSeries S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ idealInProof_21 p m Γ κ S B := by
  rw [idealIffSupport_3]
  intro a ha
  have := ((memSupportIffConstantCoeffEq_2 (p := p) hΓ hP).pow B) a ha
  simpa using this

private lemma isUnitIdeal [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : idealMvPowerSeries S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (idealInProof_21 p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (idealInProof_21 p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (idealInProof_21 p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact powMemIdeal_3 hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end NumberFieldFiniteDimensional_2

section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def submoduleInProof_406 (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥

lemma monotoneSubmodule_6 : Monotone (submoduleInProof_406 K S) := by
  intro a b hab
  unfold submoduleInProof_406
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl

lemma submoduleMembership_113 : (1 : S) ∈ submoduleInProof_406 K S 0 := by
  simp [submoduleInProof_406]

lemma submoduleBound_65 (a b : ℤ) : submoduleInProof_406 K S a * submoduleInProof_406 K S b ≤ submoduleInProof_406 K S (a + b) := by
  unfold submoduleInProof_406
  split_ifs with ha hb hab hab <;> simp_all
  omega

def wittVector_38 (p m Γ : ℕ) {κ : Type} (v : elimInr fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

lemma finsuppEqIndex_2 (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (wittVector_38 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, wittVector_38, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

lemma sEqZero_4 {z : ℤ} {s : S} (h : s ∈ submoduleInProof_406 K S z) (hz : z < 0) :
    s = 0 := by
  unfold submoduleInProof_406 at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing

section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def CardFilterCardCondition (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submoduleInProof_406 K S (Finsupp.weight (wittVector_38 p m Γ) I - p ^ j * (γ - 2 * j))

lemma wittVectorMapCoeff (a : WittVector p S) :
    CardFilterCardCondition p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold submoduleInProof_406
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma aevalIdentityEqZero (v : elimInr fun _ : κ => m + 1) :
    (aevalIdentity p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos v.2]
  rfl

lemma aevalIdentityElimInr (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    CardFilterCardCondition p m Γ K (κ := κ) Γ (aevalIdentity p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, hvImpl⟩ : ∃ v : elimInr fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [hvImpl]
  have hOneBound_32 : j = v.1.2 := by rw [hvImpl]
  rw [ho, hOneBound_32, aevalIdentityEqZero v, coeff_X']
  split_ifs with h
  · subst h
    unfold submoduleInProof_406
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, wittVector_38]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _

lemma CardFilterCardCondition.coeffEqZero_2 {γ : ℤ} {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (h : CardFilterCardCondition p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : ProjectiveVarietiesCondition fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine sEqZero_4 (h j hj I) ?_
  rw [finsuppEqIndex_2]
  omega

include K in
lemma wittVectorMemIdeal (hSub : PhaseSurjectiveSurjectivePhaseData) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) b * aevalIdentity p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ idealInProof_21 p m Γ κ S B := by
  obtain ⟨haddImpl, hmul, -⟩ := hSub p m K S κ (submoduleInProof_406 K S) (wittVector_38 p m Γ) monotoneSubmodule_6
    submoduleMembership_113 submoduleBound_65
  have hh : CardFilterCardCondition p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) b * aevalIdentity p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (wittVectorMapCoeff (K := K) (Γ := Γ) b) (aevalIdentityElimInr (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (haddImpl _ _ _ this this).2
  have hpowImpl : ∀ r : ℕ, CardFilterCardCondition p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) b * aevalIdentity p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := wittVectorMapCoeff (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [idealIffSupport_3]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((hpowImpl n).coeffEqZero_2 hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have hn0Impl : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error

section EtaleCoordinates
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]

private lemma wittVectorIff {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    rowInProof n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

lemma wittVectorEqZero_6 {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp

lemma algebraMapIdentity_37 {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring

lemma wittVectorAevalIdentity_8 (x u' : Pt p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * C' u₁ *
      aevalIdentity p (fun _ : Option ι => m + 1) S none
    wittVectorWittVector p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * aevalIdentity p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * aevalIdentity p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + aevalIdentity p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * aevalIdentity p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * aevalIdentity p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact algebraMapIdentity_37 _ _ _ _ _ _ _ _ _ hx hg
end EtaleCoordinates

section FinalStage
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

def wittVector_83 (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (idealMvPowerSeries S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff

lemma wittVectorEqCoeff_26 {κ : Type} (a : WittVector p S) :
    wittVector_83 p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [wittVector_83, WittVector.constantCoeff_apply, WittVector.map_coeff]

lemma wittVectorEqZero_7 {κ : Type} (o : κ) :
    wittVector_83 p m S κ (aevalIdentity p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, hvImpl⟩ : ∃ v : elimInr fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [hvImpl]
  have h0 : (0 : ℕ) = v.1.2 := by rw [hvImpl]
  simp only [wittVector_83, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, aevalIdentityEqZero v, constantCoeff_X]

lemma rangeEqOne_2 {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

lemma wittVectorEqCoeff_28 (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    wittVector_83 p m S (Option ι) (wittVectorWittVector p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [wittVectorWittVector, wittVector_24, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, wittVectorEqCoeff_26, wittVectorEqZero_7, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, rangeEqOne_2 hn]
end FinalStage

section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]

def wittVector_64 (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) *
    aevalIdentity p (fun _ : Option ι => m + 1) S none

def wittVectorAevalIdentity_6 (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : Pt p ι S) :
    Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + aevalIdentity p (fun _ : Option ι => m + 1) S (some l))

def coeffRange (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : Pt p ι S) :
    ι → idealMvPowerSeries S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(aevalIdentity p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i

omit [CharP K p] [Fintype ι] in
lemma depIdentity_36 {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : Pt p ι T) (Q : idealMvPowerSeries K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

lemma idealIdentity_24 (hSub : PhaseSurjectiveSurjectivePhaseData) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : MatrixCoeffCarrier K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, rowInProof (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : Pt p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (idealInProof_21 p m Γ (Option ι) S B)
        ((wittVector_64 p m ι u δ).coeff 0 ^ (N * p ^ m) * arithmeticFixedDegree_2 p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (idealInProof_21 p m Γ (Option ι) S B)
        ((∏ l, (wittVectorWittVector p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (wittVector_64 p m ι u δ) (wittVectorAevalIdentity_6 p m u'))
            fun l => WittVector.teichmuller p (coeffRange p m n t l)) R) := by
  set J := idealInProof_21 p m Γ (Option ι) S B with hJImpl
  set mk := Ideal.Quotient.mk J with hmkImpl
  have hn0Impl : 0 < n := by omega
  have hzeroImpl : ∀ w : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = wittVector_83 p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((Pt.map mk (wittVectorWittVector p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [Pt.map, WittVector.map_coeff]
    exact isUnitIdeal hΓ (by
        rw [hzeroImpl, wittVectorEqCoeff_28 _ _ _ _ _ hn0Impl]; exact hx l)
  have hAddGt : IsUnit ((WittVector.map mk (wittVector_64 p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine isUnitIdeal hΓ ?_
    rw [hzeroImpl]
    simp only [wittVector_64, map_add, map_mul, map_natCast, wittVectorEqCoeff_26, wittVectorEqZero_7, mul_zero,
        add_zero]
    exact hu0
  have hAevalIdentityIdentity_17 : ∀ l, ((-(aevalIdentity p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(aevalIdentity p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, hzeroImpl, wittVectorEqZero_7, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (powMemIdeal_3 hΓ hc B)
  have htU : ∀ l, mk (coeffRange p m n t l) * (Pt.map mk (wittVectorAevalIdentity_6 p m u') l).coeff 0 =
      (WittVector.map mk (wittVector_64 p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : coeffRange p m n t l * (wittVectorAevalIdentity_6 p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(aevalIdentity p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [coeffRange, wittVectorAevalIdentity_6, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(aevalIdentity p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (hAevalIdentityIdentity_17 l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [wittVector_64, h, WittVector.map_coeff]
  have hRow : ∀ l, rowInProof (m + 1) (Pt.map mk (wittVectorWittVector p m x u₁ e δ n) l *
      WittVector.map mk (wittVector_64 p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (wittVector_64 p m ι u δ) ^ (e l).toNat * Pt.map mk (wittVectorAevalIdentity_6 p m u') l) :=
      fun l => by
    have hrel := wittVectorAevalIdentity_8 (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        aevalIdentity p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * aevalIdentity p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have hEvalIdentity_2 : wittVectorWittVector p m x u₁ e δ n l * wittVector_64 p m ι u δ ^ (-e l).toNat =
        wittVector_64 p m ι u δ ^ (e l).toNat * wittVectorAevalIdentity_6 p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            aevalIdentity p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          aevalIdentity p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply wittVectorEqZero_6
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact wittVectorMemIdeal (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [wittVectorIff]
    simp only [Pt.map]
    rw [← map_pow, ← map_mul, hEvalIdentity_2, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((idealMvPowerSeries S fun _ : Option ι => m + 1) ⧸ J) (Pt.map mk (wittVectorWittVector p m x u₁ e δ n))
    (Pt.map mk (wittVectorAevalIdentity_6 p m u')) (WittVector.map mk (wittVector_64 p m ι u δ))
    (fun l => mk (coeffRange p m n t l)) hxU hAddGt htU hRow
  have hIdealEqRingHom : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (Pt.map mk (wittVectorWittVector p m x u₁ e δ n)) Q =
      mk (arithmeticFixedDegree_2 p m Q x u₁ e δ n) := by
    rw [arithmeticFixedDegree_2, ← hIdealEqRingHom, ← depIdentity_36]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (wittVector_64 p m ι u δ))
      (Pt.map mk (wittVectorAevalIdentity_6 p m u'))) fun l => WittVector.teichmuller p (mk (coeffRange p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (wittVector_64 p m ι u δ) (wittVectorAevalIdentity_6 p m u'))
        fun l => WittVector.teichmuller p (coeffRange p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (depIdentity_36 (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [hIdealEqRingHom]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
end Identity

end ConstantCoeffApplyTeichmullerTheory

end Arithmetic.FixedDegree
